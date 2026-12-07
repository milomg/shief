// shief-host.js — Sledgehammer-class monomorphic binary DOM runtime for Shief (ABI v1.1)
// Supports browser globals and injectable mock DOM (`options.document`) for Node.js testing.

const H_KEYS = ["__h0", "__h1", "__h2", "__h3", "__h4", "__h5", "__h6"];
const EVENT_KIND_MAP = {
  click: 0,
  input: 1,
  change: 2,
  keydown: 3,
  submit: 4,
  focus: 5,
  blur: 6,
};

export async function mountShief(wasmSource, rootEl, manifest, options = {}) {
  const doc = options.document ?? globalThis.document;
  const { TEMPLATES, STRINGS, HYDRATE, MOUNT_BATCH, DELEGATED_EVENTS } = manifest;
  const decoder = new TextDecoder("utf-8", { fatal: false });
  const encoder = new TextEncoder();
  const nodes = [rootEl]; // Monomorphic PACKED_ELEMENTS slab; nodes[0] = root

  // Re-entrancy guard: queues synchronous DOM events (e.g. focus/blur from OP_FOCUS) until flush finishes
  let inFlush = false;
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
      t = tmplCache[id] = el.content.firstChild;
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

  let memory, wasm, cachedBuf, u32, f64, u8;
  const syncViews = () => {
    if (memory.buffer !== cachedBuf) {
      cachedBuf = memory.buffer;
      u32 = new Uint32Array(cachedBuf);
      f64 = new Float64Array(cachedBuf);
      u8 = new Uint8Array(cachedBuf);
    }
  };

  const dispatchOrQueue = (handlerTag, rowSlotId, payload) => {
    if (inFlush) {
      pendingEvents.push(handlerTag, rowSlotId, payload);
    } else {
      wasm.shief_dispatch_event(handlerTag, rowSlotId, payload);
    }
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

    inFlush = true;
    try {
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

      // Tight 4-opcode packed u32 decoder loop (0x00 NOP .. 0x1A FOCUS)
      while (opIdx < opEnd) {
        const word = u32[opIdx++];
        for (let shift = 0; shift < 32; shift += 8) {
          const op = (word >>> shift) & 0xFF;
          if (op === 0x00) continue; // OP_NOP
          flushOps++;
          switch (op) {
            case 0x01: { // OP_CLONE_TMPL
              const t = u32[ap++], p = u32[ap++], base = u32[ap++];
              HYDRATE[t](ctx, base, nodes[p], null);
              break;
            }
            case 0x02: { // OP_CLONE_TMPL_BEFORE
              const t = u32[ap++], p = u32[ap++], anc = u32[ap++], base = u32[ap++];
              HYDRATE[t](ctx, base, nodes[p], anc === 0xFFFFFFFF ? null : nodes[anc]);
              break;
            }
            case 0x03: { // OP_MOUNT_LIST_BATCH
              const t = u32[ap++], p = u32[ap++], anc = u32[ap++];
              const count = u32[ap++], flagsStride = u32[ap++], base = u32[ap++];
              ctx.ap = ap;
              ctx.fp = fp;
              MOUNT_BATCH[t](
                ctx,
                nodes[p],
                anc === 0xFFFFFFFF ? null : nodes[anc],
                count,
                flagsStride,
                base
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
            case 0x0A: nodes[u32[ap++]].appendData(STRINGS[u32[ap++]]); break;
            case 0x0B: { // OP_SET_TEXT_PARTS
              const n = u32[ap++], k = u32[ap++];
              let out = "";
              for (let i = 0; i < k; i++) {
                const tag = u32[ap++];
                if (tag === 0) out += STRINGS[u32[ap++]];
                else if (tag === 1) out += u32[ap++];
                else if (tag === 2) {
                  const o = u32[ap++], l = u32[ap++];
                  out += readAscii(o, l);
                } else {
                  const o = u32[ap++], l = u32[ap++];
                  out += readUtf8(o, l);
                }
              }
              nodes[n].data = out;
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
            case 0x0F: nodes[u32[ap++]].className = STRINGS[u32[ap++]]; break;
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
            case 0x16: { // OP_FREE_NODES
              const base = u32[ap++], k = u32[ap++];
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
            case 0x19: { // OP_BIND_EVENT
              const el = nodes[u32[ap++]];
              const packed = u32[ap++];
              el[H_KEYS[packed >>> 16]] = packed & 0xFFFF;
              el.__s = u32[ap++];
              break;
            }
            case 0x1A: nodes[u32[ap++]].focus(); break;
            default:
              throw new Error(`Shief host: unknown opcode 0x${op.toString(16)}`);
          }
        }
      }

      stats.flushes++;
      stats.opCount += flushOps;
      stats.lastFlushOps = flushOps;
    } finally {
      inFlush = false;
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

    // Drain any synchronous DOM events (e.g. focus/blur fired by OP_FOCUS) in FIFO order
    while (pendingEvents.length > 0) {
      const h = pendingEvents.shift();
      const s = pendingEvents.shift();
      const p = pendingEvents.shift();
      wasm.shief_dispatch_event(h, s, p);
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

  // Root-level single-listener Event Delegation (0 per-row addEventListener calls)
  const listeners = [];
  for (const evtName of DELEGATED_EVENTS) {
    const kind = EVENT_KIND_MAP[evtName];
    if (kind === undefined) continue;
    const hKey = H_KEYS[kind];
    const isNonBubbling = kind === 5 || kind === 6; // focus / blur: e.target only
    const handler = (e) => {
      let el = e.target;
      while (el && el !== rootEl) {
        const handlerTag = el[hKey];
        if (handlerTag) {
          if (!el.isConnected) return; // guard against stale detached-node dispatch
          const rowSlotId = el.__s | 0;
          let payload = 0;
          if (kind === 1 || kind === 2) {
            if (el.type === "checkbox" || el.type === "radio") {
              payload = el.checked ? 1 : 0;
            } else {
              const val = el.value ?? "";
              const maxBytes = val.length * 3;
              const cap = wasm.shief_ingress_cap() >>> 0;
              const ptr = (
                maxBytes > cap ? wasm.shief_ingress_ensure(maxBytes) : wasm.shief_ingress_ptr()
              ) >>> 0;
              syncViews(); // refresh u8 if shief_ingress_ensure triggered memory.grow
              const newCap = wasm.shief_ingress_cap() >>> 0;
              const { written } = encoder.encodeInto(val, u8.subarray(ptr, ptr + newCap));
              payload = written;
            }
          } else if (kind === 3) {
            payload = e.keyCode | 0;
          } else if (kind === 4) {
            if (typeof e.preventDefault === "function") e.preventDefault();
          }
          dispatchOrQueue(handlerTag, rowSlotId, payload);
          return;
        }
        if (isNonBubbling) return;
        el = el.parentNode;
      }
    };
    rootEl.addEventListener(evtName, handler, isNonBubbling);
    listeners.push([evtName, handler, isNonBubbling]);
  }

  const destroy = () => {
    for (const [evtName, handler, capture] of listeners) {
      if (typeof rootEl.removeEventListener === "function") {
        rootEl.removeEventListener(evtName, handler, capture);
      }
    }
    listeners.length = 0;
  };

  wasm.shief_init(0); // Mount root component into nodes[0]
  return { wasm, memory, nodes, stats, getTmpl, getChunkTmpl, destroy };
}
