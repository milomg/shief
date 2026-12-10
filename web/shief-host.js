const SVG_NS = "http://www.w3.org/2000/svg";
const EMPTY_PATH = [];
// `OP_CALL` mode of a query (its result goes back through ingress)
const QUERY = 0xFFFFFFFF;
const SKIP = Symbol("shief.skip");

export async function mountShief(wasmSource, rootEl, manifest, options = {}) {
  const base = (options.document ?? globalThis.document)?.baseURI ?? import.meta.url;
  const isUrl = (x) => typeof x === "string" || x instanceof URL;
  const manifestUrl = isUrl(manifest) ? new URL(manifest, base).href : null;
  const handle = await mountModule(
    wasmSource, rootEl, manifestUrl === null ? manifest : await import(manifestUrl), options);

  const registry = globalThis.__shiefApps;
  if (registry !== undefined && isUrl(wasmSource)) {
    const wasmUrl = new URL(wasmSource, base).href;
    const bust = (url) => {
      const u = new URL(url);
      u.searchParams.set("v", String(Date.now()));
      return u.href;
    };
    registry.add({
      wasmUrl,
      manifestUrl,
      // A manifest module can't be re-imported, so the client reloads the page instead
      remount: manifestUrl === null ? null : async () => {
        const mod = await import(bust(manifestUrl));
        handle.destroy();
        rootEl.replaceChildren();
        Object.assign(handle, await mountModule(bust(wasmUrl), rootEl, mod, options));
      },
    });
  }
  return handle;
}

async function mountModule(wasmSource, rootEl, manifest, options) {
  const doc = options.document ?? globalThis.document;
  const { TEMPLATES, MOUNT_BATCH, PATCH, EVENTS, CALLS } = manifest;
  const styles = manifest.STYLES ?? [];
  const svgTemplates = new Set(manifest.SVG_TEMPLATES ?? []);
  let styleEl = null;
  if (styles.length > 0 && typeof doc.createElement === "function") {
    const host = doc.head ?? doc.body ?? rootEl.parentNode ?? rootEl;
    if (host && typeof host.appendChild === "function") {
      styleEl = doc.createElement("style");
      if (typeof styleEl.setAttribute === "function") styleEl.setAttribute("data-shief", "true");
      styleEl.textContent = styles.join("\n");
      host.appendChild(styleEl);
    }
  }
  const raf = options.requestAnimationFrame ??
    (typeof requestAnimationFrame === "function" ? requestAnimationFrame : null);
  const decoder = new TextDecoder("utf-8", { fatal: false });
  const encoder = new TextEncoder();
  const nodes = [rootEl];

  // Re-entrancy guard: while Lean runs, dispatches wait in `pendingEvents`
  let busy = false;
  const pendingEvents = [];

  const stats = {
    flushes: 0,
    opCount: 0,
    lastFlushOps: 0,
    batchTextDecodes: 0,
    singleTextDecodes: 0,
    shortAsciiDecodes: 0,
  };

  const tmplCache = new Array(TEMPLATES.length);
  const getTmpl = (id) => {
    let t = tmplCache[id];
    if (t === undefined) {
      const el = doc.createElement("template");
      el.innerHTML = TEMPLATES[id];
      t = el.content.firstChild;
      // SVG-rooted templates are parsed inside an <svg> wrapper so the parser creates SVG elements
      if (svgTemplates.has(id)) t = t.firstChild;
      tmplCache[id] = t;
    }
    return t;
  };

  const chunkCache = new Array(TEMPLATES.length);
  const getChunkTmpl = (id, size) => {
    let map = chunkCache[id];
    if (map === undefined) {
      map = chunkCache[id] = Object.create(null);
    }
    let frag = map[size];
    if (frag !== undefined) return frag;

    frag = doc.createDocumentFragment();
    if (size === 64) {
      const c16 = getChunkTmpl(id, 16);
      for (let i = 0; i < 4; i++) frag.appendChild(c16.cloneNode(true));
    } else if (size === 16) {
      const c8 = getChunkTmpl(id, 8);
      frag.appendChild(c8.cloneNode(true));
      frag.appendChild(c8.cloneNode(true));
    } else if (size === 8) {
      const base = getTmpl(id);
      for (let i = 0; i < 8; i++) frag.appendChild(base.cloneNode(true));
    } else if (size === 1) {
      frag.appendChild(getTmpl(id).cloneNode(true));
    } else {
      const base = getTmpl(id);
      for (let i = 0; i < size; i++) frag.appendChild(base.cloneNode(true));
    }
    map[size] = frag;
    return frag;
  };

  let memory, wasm, cachedBuf, u32, f64, u8, dv;
  let routeOff = 0; // u32 index of the route buffer
  const syncViews = () => {
    if (memory.buffer !== cachedBuf) {
      cachedBuf = memory.buffer;
      u32 = new Uint32Array(cachedBuf);
      f64 = new Float64Array(cachedBuf);
      u8 = new Uint8Array(cachedBuf);
      dv = new DataView(cachedBuf);
    }
  };

  // Lean reads ingress values back in the same order (Shief/Runtime/Host.lean)
  let inPtr = 0, inCap = 0, wp = 0;
  const grow = (n) => {
    inPtr = wasm.shief_ingress_ensure(wp + n) >>> 0;
    inCap = wasm.shief_ingress_cap() >>> 0;
    syncViews();
  };
  const w = {
    u32(v) { if (wp + 4 > inCap) grow(4); dv.setUint32(inPtr + wp, v >>> 0, true); wp += 4; },
    f64(v) { if (wp + 8 > inCap) grow(8); dv.setFloat64(inPtr + wp, v, true); wp += 8; },
    str(s) {
      const max = s.length * 3;
      if (wp + 4 + max > inCap) grow(4 + max);
      const at = inPtr + wp;
      const n = encoder.encodeInto(s, u8.subarray(at + 4, at + 4 + max)).written;
      dv.setUint32(at, n, true);
      wp += 4 + n;
    },
  };

  // Slot content belongs to the parent, so its route continues at the child's placeholder
  const up = (cur) => {
    const u = cur.__up;
    return u !== undefined ? u : cur.parentNode;
  };

  // Enclosing <For> instances, outermost first, as (list tag __l, slot __i); handler tags inside an instance are relative to it
  const instancePath = (el) => {
    let path = EMPTY_PATH;
    for (let cur = el; cur != null && cur !== rootEl; cur = up(cur)) {
      const i = cur.__i;
      if (i !== undefined) {
        if (path === EMPTY_PATH) path = [];
        path.push(i, cur.__l);
      }
    }
    if (path !== EMPTY_PATH) path.reverse();
    return path;
  };

  let crashed = false;
  const failApp = (err) => {
    crashed = true;
    pending = null;
    pendingEvents.length = 0;
    if (options.onError) options.onError(err);
    else if (options.onPanic) options.onPanic(String(err?.message ?? err));
    else console.error("Shief runtime error:", err);
  };
  const fire = (tag, path, enc, v) => {
    if (crashed || destroyed) return;
    syncViews();
    const n = path.length < 256 ? path.length : 256;
    u32[routeOff] = n >>> 1;
    for (let i = 0; i < n; i++) u32[routeOff + 1 + i] = path[i];
    wp = 0;
    if (enc !== null) enc(w, v);
    busy = true;
    try {
      wasm.shief_dispatch_event(tag);
    } catch (err) {
      failApp(err);
    } finally {
      busy = false;
    }
  };
  const drain = () => {
    while (pendingEvents.length > 0 && !busy && !destroyed && !crashed) {
      const [t, p, e, v] = pendingEvents.shift();
      fire(t, p, e, v);
    }
  };
  const dispatch = (tag, path, enc, v) => {
    if (crashed || destroyed) return;
    if (busy) { pendingEvents.push([tag, path, enc, v]); return; }
    fire(tag, path, enc, v);
    drain();
  };

  let destroyed = false;
  const resources = new Map();
  const owned = new Map();
  let curRes = null;
  const endResource = (res) => {
    res.alive = false;
    resources.delete(res.id);
    const set = owned.get(res.owner);
    if (set !== undefined) {
      set.delete(res);
      if (set.size === 0) owned.delete(res.owner);
    }
  };
  const stopResource = (res) => {
    endResource(res);
    if (res.cleanup !== null) {
      try { res.cleanup(); } catch (err) { reportError(err); }
    }
  };
  const reportError = (err) => {
    if (options.onError) options.onError(err); else console.error("Shief host function:", err);
  };

  const deliverCallback = (owner, el, tag, enc, v) => {
    if (destroyed || nodes[owner] !== el || el === undefined || !el.isConnected) return;
    dispatch(tag, instancePath(el), enc, v);
  };

  const rt = {
    doc,
    nodes,
    options,
    stats,
    SKIP,
    cb(owner, tag, enc) {
      const el = nodes[owner], res = curRes;
      const emit = (v) => {
        if (res === null || res.alive) deliverCallback(owner, el, tag, enc, v);
      };
      emit.end = (v) => {
        if (res !== null) {
          if (!res.alive) return;
          endResource(res);
        }
        deliverCallback(owner, el, tag, enc, v);
      };
      return emit;
    },
    // Slot of the outermost <For> instance between `el` and `target`
    instanceAt(target, el) {
      let hit;
      for (let cur = target; cur != null && cur !== el && cur !== rootEl; cur = up(cur)) {
        if (cur.__i !== undefined) hit = cur.__i;
      }
      return hit;
    },
  };

  const call = (ctx, fn, mode, owner) => {
    const c = CALLS.get(fn);
    if (c === undefined) throw new Error(`Shief host: unknown host function #${fn}`);
    const res = mode !== 0 && mode !== QUERY ? { id: mode, owner, cleanup: null, alive: true } : null;
    let r;
    curRes = res;
    try {
      r = c.call(ctx, rt);
    } catch (err) {
      reportError(err);
    } finally {
      curRes = null;
    }
    if (mode === QUERY) {
      wp = 0;
      if (c.enc !== null && r !== undefined) c.enc(w, r);
    } else if (res !== null && res.alive) {
      if (typeof r === "function") res.cleanup = r;
      resources.set(res.id, res);
      let set = owned.get(owner);
      if (set === undefined) owned.set(owner, (set = new Set()));
      set.add(res);
    }
  };

  const decodeShortAscii = (base, len) => {
    let s = "";
    for (let i = 0; i < len; i++) s += String.fromCharCode(u8[base + i]);
    return s;
  };



  const shief_flush = (
    opPtr, opWordLen, u32Ptr, u32Len, f64Ptr, f64Len, strPtr, strByteLen, strFlags
  ) => {
    let flushOps = 0;
    const sPtr = strPtr >>> 0;
    const sLen = strByteLen >>> 0;
    const allAscii = (strFlags & 1) !== 0;

    {
      syncViews();
      let opIdx = opPtr >>> 2;
      const opEnd = opIdx + (opWordLen >>> 0);
      let ap = u32Ptr >>> 2;
      let fp = f64Ptr >>> 3;

      let batchStr = null;
      if (allAscii && sLen >= 128) {
        batchStr = decoder.decode(u8.subarray(sPtr, sPtr + sLen));
        stats.batchTextDecodes++;
      }

      const readAscii = (off, len) => {
        if (batchStr !== null) return batchStr.slice(off, off + len);
        if (len <= 24) {
          stats.shortAsciiDecodes++;
          return decodeShortAscii(sPtr + off, len);
        }
        stats.singleTextDecodes++;
        return decoder.decode(u8.subarray(sPtr + off, sPtr + off + len));
      };

      const readUtf8 = (off, len) => {
        stats.singleTextDecodes++;
        return decoder.decode(u8.subarray(sPtr + off, sPtr + off + len));
      };

      // Bit 31 flags ASCII: test the mask, never `< 0` (Uint32Array is unsigned)
      const readTaggedStr = (off, lenAndAscii) => {
        const len = lenAndAscii & 0x7FFFFFFF;
        return (lenAndAscii & 0x80000000) !== 0 ? readAscii(off, len) : readUtf8(off, len);
      };

      const ctx = {
        doc,
        nodes,
        getTmpl,
        getChunkTmpl,
        readTaggedStr,
        u32,
        f64,
        ap,
        fp,
      };

      // 4 u8 opcodes per u32 word
      while (opIdx < opEnd) {
        const word = u32[opIdx++];
        for (let shift = 0; shift < 32; shift += 8) {
          const op = (word >>> shift) & 0xFF;
          if (op === 0x00) continue; // OP_NOP
          flushOps++;
          switch (op) {
            case 0x03: { // OP_MOUNT
              const t = u32[ap++], p = u32[ap++], anc = u32[ap++];
              const count = u32[ap++], flagsStride = u32[ap++], base = u32[ap++], hBase = u32[ap++];
              ctx.ap = ap;
              ctx.fp = fp;
              MOUNT_BATCH[t](
                ctx,
                nodes[p],
                anc === 0xFFFFFFFF ? null : nodes[anc],
                count,
                flagsStride,
                base,
                hBase
              );
              ap = ctx.ap;
              fp = ctx.fp;
              break;
            }
            case 0x19: { // OP_PATCH
              const id = u32[ap++], el = nodes[u32[ap++]];
              ctx.ap = ap;
              ctx.fp = fp;
              PATCH[id](ctx, el);
              ap = ctx.ap;
              fp = ctx.fp;
              break;
            }
            case 0x14: { // OP_INSERT_BEFORE
              const p = u32[ap++], n = u32[ap++], anc = u32[ap++];
              nodes[p].insertBefore(nodes[n], anc === 0xFFFFFFFF ? null : nodes[anc]);
              break;
            }
            case 0x15: nodes[u32[ap++]].remove(); break;
            case 0x16: { // OP_FREE_NODES (base is the instance root, which owns its resources)
              const base = u32[ap++], k = u32[ap++];
              if (owned.size !== 0) {
                const set = owned.get(base);
                if (set !== undefined) for (const res of [...set]) stopResource(res);
              }
              for (let i = 0; i < k; i++) nodes[base + i] = null;
              break;
            }
            case 0x17: { // OP_CLEAR_CHILDREN
              const p = u32[ap++], base = u32[ap++], k = u32[ap++];
              if (owned.size !== 0 && k !== 0) {
                for (const [o, set] of [...owned]) {
                  if (o >= base && o < base + k) for (const res of [...set]) stopResource(res);
                }
              }
              nodes[p].textContent = "";
              for (let i = 0; i < k; i++) nodes[base + i] = null;
              break;
            }
            case 0x1A: { // OP_CALL
              const fn = u32[ap++], mode = u32[ap++], owner = u32[ap++];
              ctx.ap = ap;
              ctx.fp = fp;
              call(ctx, fn, mode, owner);
              ap = ctx.ap;
              fp = ctx.fp;
              break;
            }
            case 0x1E: { // OP_CANCEL
              const res = resources.get(u32[ap++]);
              if (res !== undefined) stopResource(res);
              break;
            }
            default:
              throw new Error(`Shief host: unknown opcode 0x${op.toString(16)}`);
          }
        }
      }

      stats.flushes++;
      stats.opCount += flushOps;
      stats.lastFlushOps = flushOps;
    }

    if (options.onFlush) {
      options.onFlush({
        opCount: flushOps,
        u32Len: u32Len >>> 0,
        f64Len: f64Len >>> 0,
        strByteLen: sLen,
        allAscii,
      });
    }
  };

  const imports = {
    env: {
      shief_flush,
      shief_panic: (ptr, len) => {
        syncViews();
        const p = ptr >>> 0;
        const msg = decoder.decode(u8.subarray(p, p + (len >>> 0)));
        if (options.onPanic) {
          options.onPanic(msg);
        } else {
          console.error("Shief panic:", msg);
        }
      },
      ...(options.extraImports || {}),
    },
  };

  let instance;
  if (wasmSource instanceof WebAssembly.Module) {
    instance = await WebAssembly.instantiate(wasmSource, imports);
  } else if (wasmSource instanceof ArrayBuffer || ArrayBuffer.isView(wasmSource)) {
    const res = await WebAssembly.instantiate(wasmSource, imports);
    instance = res.instance;
  } else if (typeof wasmSource === "string" || wasmSource instanceof URL) {
    if (typeof WebAssembly.instantiateStreaming === "function") {
      try {
        const res = await WebAssembly.instantiateStreaming(fetch(wasmSource), imports);
        instance = res.instance;
      } catch {
        const resp = await fetch(wasmSource);
        if (!resp.ok) {
          throw new Error(`Failed to fetch WASM (${resp.status}): ${wasmSource}`);
        }
        const bytes = await resp.arrayBuffer();
        const res = await WebAssembly.instantiate(bytes, imports);
        instance = res.instance;
      }
    } else {
      const resp = await fetch(wasmSource);
      if (!resp.ok) {
        throw new Error(`Failed to fetch WASM (${resp.status}): ${wasmSource}`);
      }
      const bytes = await resp.arrayBuffer();
      const res = await WebAssembly.instantiate(bytes, imports);
      instance = res.instance;
    }
  } else {
    throw new TypeError("mountShief: unsupported wasmSource");
  }

  wasm = instance.exports;
  memory = wasm.memory;
  syncViews();

  routeOff = (wasm.shief_route_ptr() >>> 0) >>> 2;
  inPtr = wasm.shief_ingress_ptr() >>> 0;
  inCap = wasm.shief_ingress_cap() >>> 0;

  let pending = null;
  let rafQueued = false;
  const flushPending = () => {
    if (pending === null) return;
    const p = pending;
    pending = null;
    dispatch(p.tag, p.path, p.spec.enc, p.v);
  };
  const onFrame = () => { rafQueued = false; flushPending(); };

  const deliver = (spec, el, tag, e) => {
    let v;
    if (spec.decode !== null) {
      v = spec.decode(rt, e, el);
      if (v === SKIP) return;
    }
    if (spec.coalesce !== null && raf !== null) {
      if (pending !== null) {
        if (pending.tag === tag && pending.el === el) v = spec.coalesce(pending.v, v);
        else flushPending();
      }
      if (pending === null) pending = { tag, el, path: instancePath(el), spec, v };
      else pending.v = v;
      if (!rafQueued) { rafQueued = true; raf(onFrame); }
      return;
    }
    flushPending(); // keep order: a pending move lands before the down/up/click that follows it
    dispatch(tag, instancePath(el), spec.enc, v);
  };

  const listeners = [];
  for (let i = 0; i < EVENTS.length; i++) {
    const spec = EVENTS[i];
    const hKey = "__h" + i;
    const mKey = "__m" + i;
    const applyMods = (el, e) => {
      const m = el[mKey] ?? 0;
      if ((m & 1) !== 0 && typeof e.preventDefault === "function") e.preventDefault();
      if ((m & 2) !== 0 && typeof e.stopPropagation === "function") e.stopPropagation();
      return m;
    };
    const handler = spec.bubbles
      ? (e) => {
          for (let el = e.target; el != null && el !== rootEl; el = el.parentNode) {
            const tag = el[hKey];
            if (tag !== undefined) {
              const m = applyMods(el, e);
              if (el.isConnected) deliver(spec, el, tag, e);
              if ((m & 2) !== 0 || e.cancelBubble) return;
            }
          }
        }
      : (e) => {
          const el = e.target;
          const tag = el != null ? el[hKey] : undefined;
          if (tag !== undefined && el.isConnected) {
            applyMods(el, e);
            deliver(spec, el, tag, e);
          }
        };
    // Events that don't bubble still pass the root in the capture phase
    const opts = { capture: !spec.bubbles, passive: spec.passive };
    for (const type of spec.dom) {
      rootEl.addEventListener(type, handler, opts);
      listeners.push([rootEl, type, handler, opts]);
    }
  }

  const destroy = () => {
    destroyed = true;
    pending = null;
    pendingEvents.length = 0;
    for (const res of [...resources.values()]) stopResource(res);
    for (const [target, evtName, handler, opts] of listeners) {
      if (typeof target.removeEventListener === "function") {
        target.removeEventListener(evtName, handler, opts);
      }
    }
    listeners.length = 0;
    if (styleEl !== null && typeof styleEl.remove === "function") {
      styleEl.remove();
      styleEl = null;
    }
  };

  busy = true;
  try {
    wasm.shief_init(0);
  } catch (err) {
    failApp(err);
  } finally {
    busy = false;
  }
  drain();
  const flushInput = () => flushPending();
  const isCrashed = () => crashed;
  return { wasm, memory, nodes, stats, getTmpl, getChunkTmpl, destroy, flushInput, isCrashed };
}
