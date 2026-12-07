// shief-host.js — Sledgehammer-class monomorphic binary DOM runtime for Shief (ABI v2)
// Supports browser globals and injectable mock DOM (`options.document`) for Node.js testing.
//
// Besides patching the DOM, the host knows two generic things, both described by the
// manifest: `EVENTS` (what to listen for and how to decode it) and `CALLS` (host functions
// Lean can call). Everything else (pointer data, fetch, timers, window keys …) is library
// code in those tables; see Shief/Std.lean and Shief/Std.js.

const SVG_NS = "http://www.w3.org/2000/svg";
const EMPTY_PATH = [];
// `OP_CALL` mode of a query (its result goes back through ingress)
const QUERY = 0xFFFFFFFF;
// An event decoder returns this to drop the event
const SKIP = Symbol("shief.skip");

// Mounts a Shief app. `manifest` is the manifest module, or its URL (resolved against the
// page, like a wasm URL). When the dev server's client is loaded (`globalThis.__shiefApps`)
// and both sources are URLs, the app registers itself so the client can remount it after a
// rebuild; the returned handle is updated in place, so references to it stay valid.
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
      // Null when the manifest was passed as a module: it can't be re-imported, so the
      // client reloads the page instead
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
  const { TEMPLATES, STRINGS, HYDRATE, MOUNT_BATCH, EVENTS, CALLS } = manifest;
  const svgTemplates = new Set(manifest.SVG_TEMPLATES ?? []);
  const raf = options.requestAnimationFrame ??
    (typeof requestAnimationFrame === "function" ? requestAnimationFrame : null);
  const decoder = new TextDecoder("utf-8", { fatal: false });
  const encoder = new TextEncoder();
  const nodes = [rootEl]; // Monomorphic PACKED_ELEMENTS slab; nodes[0] = root

  // Re-entrancy guard: while Lean runs (`busy`), dispatches (DOM events fired by the ops it
  // flushes, callbacks host functions call synchronously) wait in `pendingEvents`
  let busy = false;
  const pendingEvents = [];

  // Lightweight runtime telemetry
  const stats = {
    flushes: 0,
    opCount: 0,
    lastFlushOps: 0,
    batchTextDecodes: 0,
    singleTextDecodes: 0,
    shortAsciiDecodes: 0,
  };

  // Lazy-parsed single-item <template> cache (innerHTML once, C++ cloneNode(true) thereafter)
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

  // Power-of-2 Chunk Template Factory (64 / 16 / 8 / 1-row DocumentFragment caches)
  // Clones 10,000 rows in ~157 cloneNode + ~157 appendChild calls instead of 20,000!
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

  // Writer for dispatch payloads and query results. The manifest's encoders fill the ingress
  // buffer through it; Lean reads the values back in the same order (Shief/Runtime/Host.lean).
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

  // List slots of the enclosing <For> component instances, outermost first: how a dispatch
  // finds the instance it belongs to
  const instancePath = (el) => {
    let path = EMPTY_PATH;
    for (let cur = el; cur !== null && cur !== rootEl; cur = cur.parentNode) {
      const i = cur.__i;
      if (i !== undefined) {
        if (path === EMPTY_PATH) path = [];
        path.push(i);
      }
    }
    if (path.length > 1) path.reverse();
    return path;
  };

  // One dispatch: the route, the payload (`enc(w, v)`), then Lean
  const fire = (tag, slot, path, enc, v) => {
    syncViews();
    const n = path.length < 64 ? path.length : 64;
    u32[routeOff] = n;
    for (let i = 0; i < n; i++) u32[routeOff + 1 + i] = path[i];
    wp = 0;
    if (enc !== null) enc(w, v);
    busy = true;
    try {
      wasm.shief_dispatch_event(tag, slot);
    } finally {
      busy = false;
    }
  };
  const drain = () => {
    while (pendingEvents.length > 0 && !busy && !destroyed) {
      const [t, s, p, e, v] = pendingEvents.shift();
      fire(t, s, p, e, v);
    }
  };
  const dispatch = (tag, slot, path, enc, v) => {
    if (busy) { pendingEvents.push([tag, slot, path, enc, v]); return; }
    fire(tag, slot, path, enc, v);
    drain();
  };

  // ---- Resources: host function calls that return a Handle ----
  // A resource belongs to the instance that started it (the handle of its root element) and
  // stops when that instance is freed, when Lean cancels it, or when it ends itself.
  let destroyed = false;
  const resources = new Map(); // id -> { id, owner, cleanup, alive }
  const owned = new Map();     // owner handle -> Set of resources
  let curRes = null;           // the resource whose host function is running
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

  // A Callback as JS sees it: emit(value) dispatches it on its owner; emit.end(value) also
  // ends the resource it belongs to. Dropped once the owner is gone.
  const deliverCallback = (owner, el, tag, enc, v) => {
    if (destroyed || nodes[owner] !== el || el === undefined || !el.isConnected) return;
    dispatch(tag, 0, instancePath(el), enc, v);
  };

  // What host functions and event decoders get as their first argument
  const rt = {
    doc,
    nodes,
    options,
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
    // The slot of the outermost <For> component instance between `el` and `target`
    instanceAt(target, el) {
      let hit;
      for (let cur = target; cur != null && cur !== el && cur !== rootEl; cur = cur.parentNode) {
        if (cur.__i !== undefined) hit = cur.__i;
      }
      return hit;
    },
  };

  // OP_CALL: decode the arguments and run the host function (see CALLS in the manifest)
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

  // Format strings for OP_SET_FMT, split once
  const fmtCache = new Map();
  const fmtChunks = (id) => {
    let c = fmtCache.get(id);
    if (c === undefined) { c = STRINGS[id].split("\u0000"); fmtCache.set(id, c); }
    return c;
  };

  // Layer 2: Short-ASCII fast path (avoids TextDecoder setup floor on tiny edits)
  const decodeShortAscii = (base, len) => {
    let s = "";
    for (let i = 0; i < len; i++) s += String.fromCharCode(u8[base + i]);
    return s;
  };

  // Swap two sibling nodes cleanly (handles both adjacent and non-adjacent siblings)
  const swapNodes = (parent, a, b) => {
    if (a === b) return;
    const aNext = a.nextSibling;
    const bNext = b.nextSibling;
    if (aNext === b) {
      parent.insertBefore(b, a);
    } else if (bNext === a) {
      parent.insertBefore(a, b);
    } else {
      parent.insertBefore(b, aNext);
      parent.insertBefore(a, bNext);
    }
  };

  // Single-flush binary command interpreter (env.shief_flush)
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

      // Layer 3: Single bulk TextDecoder.decode() for entire ASCII batch (>= 128 B)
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

      // Unsigned bit-31 ASCII check (never `< 0` on Uint32Array!)
      const readTaggedStr = (off, lenAndAscii) => {
        const len = lenAndAscii & 0x7FFFFFFF;
        return (lenAndAscii & 0x80000000) !== 0 ? readAscii(off, len) : readUtf8(off, len);
      };

      // Shared mutable cursor ctx passed to HYDRATE / MOUNT_BATCH (zero return-object alloc)
      const ctx = {
        doc,
        nodes,
        STRINGS,
        getTmpl,
        getChunkTmpl,
        readAscii,
        readUtf8,
        readTaggedStr,
        u32,
        f64,
        ap,
        fp,
      };

      // Packed u8 opcode decoder loop (4 opcodes per u32 word)
      while (opIdx < opEnd) {
        const word = u32[opIdx++];
        for (let shift = 0; shift < 32; shift += 8) {
          const op = (word >>> shift) & 0xFF;
          if (op === 0x00) continue; // OP_NOP
          flushOps++;
          switch (op) {
            case 0x01: { // OP_CLONE_TMPL (append to parent, or insert before anchor)
              const t = u32[ap++], p = u32[ap++], anc = u32[ap++], base = u32[ap++], hBase = u32[ap++];
              HYDRATE[t](ctx, base, nodes[p], anc === 0xFFFFFFFF ? null : nodes[anc], hBase);
              break;
            }
            case 0x03: { // OP_MOUNT_LIST_BATCH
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
            case 0x04: nodes[u32[ap++]].data = STRINGS[u32[ap++]]; break;
            case 0x05: nodes[u32[ap++]].data = "" + u32[ap++]; break;
            case 0x06: nodes[u32[ap++]].data = "" + (u32[ap++] | 0); break;
            case 0x07: nodes[u32[ap++]].data = "" + f64[fp++]; break;
            case 0x08: { // OP_SET_TEXT_ASCII
              const n = u32[ap++], off = u32[ap++], len = u32[ap++];
              nodes[n].data = readAscii(off, len);
              break;
            }
            case 0x09: { // OP_SET_TEXT_UTF8
              const n = u32[ap++], off = u32[ap++], len = u32[ap++];
              nodes[n].data = readUtf8(off, len);
              break;
            }
            case 0x0C: { // OP_SET_ATTR_STATIC
              const n = u32[ap++], a = u32[ap++], v = u32[ap++];
              nodes[n].setAttribute(STRINGS[a], STRINGS[v]);
              break;
            }
            case 0x0D: { // OP_SET_ATTR_DYN
              const n = u32[ap++], a = u32[ap++], o = u32[ap++], la = u32[ap++];
              nodes[n].setAttribute(STRINGS[a], readTaggedStr(o, la));
              break;
            }
            case 0x0E: nodes[u32[ap++]].removeAttribute(STRINGS[u32[ap++]]); break;
            case 0x0B: { // OP_SET_FMT
              const n = u32[ap++], name = STRINGS[u32[ap++]], target = u32[ap++];
              const chunks = fmtChunks(u32[ap++]), holes = u32[ap++];
              let v = chunks[0];
              for (let i = 0; i < holes; i++) {
                v += u32[ap++] === 0 ? "" + f64[fp++] : readTaggedStr(u32[ap++], u32[ap++]);
                v += chunks[i + 1];
              }
              if (target === 0) nodes[n].setAttribute(name, v);
              else nodes[n].style.setProperty(name, v);
              break;
            }
            case 0x0F: { // OP_SET_CLASS_STATIC
              const el = nodes[u32[ap++]], cls = STRINGS[u32[ap++]];
              if (el.namespaceURI === SVG_NS) el.setAttribute("class", cls); else el.className = cls;
              break;
            }
            case 0x10: { // OP_TOGGLE_CLASS
              const n = u32[ap++], c = u32[ap++], on = u32[ap++];
              const cls = STRINGS[c];
              if (cls) nodes[n].classList.toggle(cls, on !== 0);
              break;
            }
            case 0x11: { // OP_SET_STYLE_PROP
              const n = u32[ap++], p = u32[ap++], o = u32[ap++], la = u32[ap++];
              const prop = STRINGS[p];
              const val = readTaggedStr(o, la);
              if (val === "") {
                nodes[n].style.removeProperty(prop);
              } else {
                nodes[n].style.setProperty(prop, val);
              }
              break;
            }
            case 0x12: { // OP_SET_PROP_BOOL
              const n = u32[ap++], p = u32[ap++], v = u32[ap++];
              nodes[n][STRINGS[p]] = v !== 0;
              break;
            }
            case 0x13: { // OP_SET_INPUT_VALUE
              const n = u32[ap++], o = u32[ap++], la = u32[ap++];
              const el = nodes[n];
              const val = readTaggedStr(o, la);
              if (el.value !== val) el.value = val;
              break;
            }
            case 0x14: { // OP_INSERT_BEFORE
              const p = u32[ap++], n = u32[ap++], anc = u32[ap++];
              nodes[p].insertBefore(nodes[n], anc === 0xFFFFFFFF ? null : nodes[anc]);
              break;
            }
            case 0x15: nodes[u32[ap++]].remove(); break;
            case 0x16: { // OP_FREE_NODES (an instance's block starts with its root, which owns its resources)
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
              nodes[p].textContent = "";
              for (let i = 0; i < k; i++) nodes[base + i] = null;
              break;
            }
            case 0x18: { // OP_SWAP_NODES
              const p = u32[ap++], a = u32[ap++], b = u32[ap++];
              swapNodes(nodes[p], nodes[a], nodes[b]);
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
            case 0x1B: nodes[u32[ap++]].__i = u32[ap++]; break; // OP_SET_INSTANCE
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

  // ---- DOM events (EVENTS in the manifest) ----
  // One listener on the root per DOM event; the handler is the nearest element carrying
  // `__h<i>` (only the target itself for events that don't bubble). The event's decoder
  // turns the DOM event into its payload, which the event's encoder writes for Lean.

  // Events with a `coalesce` function dispatch once per animation frame
  let pending = null; // { tag, slot, path, spec, v }
  let rafQueued = false;
  const flushPending = () => {
    if (pending === null) return;
    const p = pending;
    pending = null;
    dispatch(p.tag, p.slot, p.path, p.spec.enc, p.v);
  };
  const onFrame = () => { rafQueued = false; flushPending(); };

  const deliver = (spec, el, tag, e) => {
    let v;
    if (spec.decode !== null) {
      v = spec.decode(rt, e, el);
      if (v === SKIP) return;
    }
    const slot = el.__s | 0;
    if (spec.coalesce !== null && raf !== null) {
      if (pending !== null) {
        if (pending.tag === tag && pending.slot === slot) v = spec.coalesce(pending.v, v);
        else flushPending();
      }
      if (pending === null) pending = { tag, slot, path: instancePath(el), spec, v };
      else pending.v = v;
      if (!rafQueued) { rafQueued = true; raf(onFrame); }
      return;
    }
    flushPending(); // keep order: a pending move lands before the down/up/click that follows it
    dispatch(tag, slot, instancePath(el), spec.enc, v);
  };

  const listeners = [];
  for (let i = 0; i < EVENTS.length; i++) {
    const spec = EVENTS[i];
    const hKey = "__h" + i;
    const handler = spec.bubbles
      ? (e) => {
          for (let el = e.target; el != null && el !== rootEl; el = el.parentNode) {
            const tag = el[hKey];
            if (tag !== undefined) {
              if (el.isConnected) deliver(spec, el, tag, e); // skip stale detached nodes
              return;
            }
          }
        }
      : (e) => {
          const el = e.target;
          const tag = el != null ? el[hKey] : undefined;
          if (tag !== undefined && el.isConnected) deliver(spec, el, tag, e);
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
  };

  // Mount the root component into nodes[0]
  busy = true;
  try {
    wasm.shief_init(0);
  } finally {
    busy = false;
  }
  drain();
  // Dispatches a coalesced event now instead of at the next frame
  const flushInput = () => flushPending();
  return { wasm, memory, nodes, stats, getTmpl, getChunkTmpl, destroy, flushInput };
}
