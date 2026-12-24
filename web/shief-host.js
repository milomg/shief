import * as std from "./shief-std.js";

const REPLY = 0x80000000;
const EMPTY = Object.freeze([]);
const noop = () => {};
const SPEC_TOKS = {
  1: '<button type="button" class="', 2: '<div class="', 3: '<span class="', 4: ' class="',
  5: '</div>', 6: '</span>', 7: '</button>', 8: '<!---->',
  11: 'aria-label="', 12: 'aria-', 14: 'keydown.', 15: 'click.stop',
  16: 'click', 17: 'disabled', 18: 'type="text"', 19: 'placeholder="',
  20: 'style="', 21: 'data-', 22: 'role="', 23: 'tabindex="', 24: 'title="', 25: 'prevent',
  26: '<span>', 27: ',2,className', 28: 'keydown', 29: '<input ',
};
const expandSpec = (s) => s.replace(/[\x01-\x08\x0b\x0c\x0e-\x1d]/g, (c) => SPEC_TOKS[c.charCodeAt(0)]);

export async function mount(wasmSource, rootEl, options = {}) {
  const doc = options.document ?? globalThis.document;
  const dec = new TextDecoder();
  const enc = new TextEncoder();
  const nodes = [rootEl];
  const tpls = [];
  const refs = [undefined];
  const freeRefs = [];
  const boxRef = (x) => {
    const id = freeRefs.length > 0 ? freeRefs.pop() : refs.length;
    refs[id] = x;
    return id;
  };
  const dropRef = (id) => {
    if (id > 0 && id < refs.length && refs[id] !== undefined) {
      refs[id] = undefined;
      freeRefs.push(id);
    }
  };
  const listening = new Map();
  const { uses: stdUses, reads: stdReads, ...stdFns } = std;
  const fns = { ...stdFns, ...options.fns };
  const uses = { ...stdUses, ...options.uses };
  const reads = { ...stdReads, ...options.reads };
  const calls = new Map();
  const using = new Set();
  let dead = false;
  let style = null;
  const stats = { flushes: 0, opCount: 0 };
  const ctx = Object.assign(Object.create(options), { root: rootEl, document: doc, stats });
  function CallCtx(node) { this.node = node; }
  CallCtx.prototype = ctx;
  let wasm, memory, buf, u32, u8, f64, dv;
  const sync = () => {
    if (memory.buffer !== buf) {
      buf = memory.buffer;
      u32 = new Uint32Array(buf);
      u8 = new Uint8Array(buf);
      f64 = new Float64Array(buf);
      dv = new DataView(buf);
    }
  };

  let ap = 0, fp = 0, sPtr = 0;
  const rd = () => u32[ap++];
  const rs = () => {
    const off = u32[ap++], tagged = u32[ap++], len = tagged & 0x7FFFFFFF;
    if (len === 0) return "";
    const p = sPtr + off;
    if ((tagged & 0x80000000) !== 0 && len <= 64) {
      let s = "", i = p;
      for (const end = p + len - 8; i <= end; i += 8)
        s += String.fromCharCode(u8[i], u8[i + 1], u8[i + 2], u8[i + 3], u8[i + 4], u8[i + 5], u8[i + 6], u8[i + 7]);
      for (const end = p + len; i < end; i++) s += String.fromCharCode(u8[i]);
      return s;
    }
    return dec.decode(u8.subarray(p, p + len));
  };
  const val = () => {
    switch (rd()) {
      case 0: return rs();
      case 1: return rd();
      case 2: return false;
      case 3: return true;
      case 5: return f64[fp++];
      case 6: { const n = rd(); if (n === 0) return EMPTY; const a = new Array(n); for (let i = 0; i < n; i++) a[i] = val(); return a; }
      case 7: { const id = rd(); return id === 0 ? null : refs[id]; }
      default: return null;
    }
  };

  const stop = (h) => { if (typeof h === "function") h(); else h?.destroy?.(); };
  const use = (n, name, v) => {
    const hs = n.__uses ??= new Map(), h = hs.get(name);
    if (h !== undefined && typeof h?.update === "function") { h.update(v); return; }
    if (h !== undefined) stop(h);
    const f = uses[name];
    if (f === undefined) throw new Error(`shief: no directive ${name}`);
    hs.set(name, f(n, v, ctx) ?? null);
    using.add(n);
  };
  const unuse = (n) => {
    if (n.__uses === undefined) return;
    for (const h of n.__uses.values()) stop(h);
    n.__uses = undefined;
    using.delete(n);
  };

  const apply = (n, kind, name, v) => {
    switch (kind) {
      case 0: n.data = typeof v === "string" ? v : String(v); break;
      case 1:
        if (v === null || v === false) n.removeAttribute(name);
        else n.setAttribute(name, v === true ? "" : typeof v === "string" ? v : String(v));
        if (typeof v === "boolean" && typeof n[name] === "boolean") n[name] = v;
        break;
      case 2: n[name] = v; break;
      case 3: if (v === null || v === "") n.style.removeProperty(name); else n.style.setProperty(name, typeof v === "string" ? v : String(v)); break;
      case 5: use(n, name, v); break;
      case 6: { const s = typeof v === "string" ? v : String(v); if (n.firstChild === null) n.textContent = s; else n.firstChild.data = s; break; }
      default: n.classList.toggle(name, v === true);
    }
  };

  const PARENT = 0x20000000, LINK = 0x10000000, SIB = 0x08000000, LINKS = LINK | SIB;
  const place = (n, at) => {
    if (at & PARENT) nodes[at & ~PARENT].appendChild(n);
    else { const a = nodes[at]; a.parentNode.insertBefore(n, a); }
  };
  const move = (n, at) => {
    const e = n.__e;
    if (e === undefined) { place(n, at); return; }
    for (let x = n; ; ) { const nx = x.nextSibling; place(x, at); if (x === e) break; x = nx; }
  };
  const detach = (n) => {
    const e = n.__e;
    if (e === undefined) { n.remove(); return; }
    for (let x = n; ; ) { const nx = x.nextSibling; x.remove(); if (x === e) break; x = nx; }
  };

  const plan = (root, need) => {
    const size = (n) => { let s = 1; for (let c = n.firstChild; c !== null; c = c.nextSibling) s += size(c); return s; };
    const steps = [];
    for (let n = root, i = 0, k = need[0] === 0 ? 1 : 0; k < need.length; ) {
      let move = 2;
      if (n.firstChild !== null && need[k] < i + size(n)) { n = n.firstChild; i++; }
      else {
        i += size(n);
        for (move = 0; n.nextSibling === null; move += 4) n = n.parentNode;
        n = n.nextSibling;
      }
      if (i === need[k]) { k++; move |= 1; }
      steps.push(move);
    }
    return steps;
  };
  const collect = (root, t, base) => {
    let n = root;
    if (t.root) nodes[base++] = n;
    const steps = t.steps;
    for (let i = 0, len = steps.length; i < len; i++) {
      const step = steps[i];
      if (step & 2) n = n.firstChild;
      else {
        for (let up = step >> 2; up > 0; up--) n = n.parentNode;
        n = n.nextSibling;
      }
      if (step & 1) nodes[base++] = n;
    }
  };

  const flush = (opPtr, opWords, u32Ptr, u32Len, f64Ptr, strPtr) => {
    sync();
    sPtr = strPtr >>> 0;
    ap = u32Ptr >>> 2;
    fp = f64Ptr >>> 3;
    let oi = opPtr >>> 2;
    const end = oi + (opWords >>> 0);
    let count = 0;
    while (oi < end) {
      const word = u32[oi++];
      for (let sh = 0; sh < 32; sh += 8) {
        const op = (word >>> sh) & 0xFF;
        if (op === 0) continue;
        count++;
        switch (op) {
          case 1: { // DEFINE id spec ("svg\x1fneed\x1fevents\x1fbinds\x1fhtml")
            const id = rd(), spec = expandSpec(rs());
            let p = 0;
            const part = () => { const q = spec.indexOf("\x1f", p); const s = spec.slice(p, q); p = q + 1; return s; };
            const svg = part() === "1";
            const needStr = part(), need = needStr === "" ? [] : needStr.split(",").map(Number);
            const evStr = part(), evs = [];
            if (evStr !== "") {
              let h = 0;
              for (const entry of evStr.split("\x1e")) {
                const c1 = entry.indexOf(",");
                const slot = Number(entry.slice(0, c1)), [type, ...mods] = entry.slice(c1 + 1).split(".");
                const keyName = mods.find((m) => m !== "stop" && m !== "prevent");
                const hf = (h++) | (mods.includes("stop") ? 1 << 30 : 0) | (mods.includes("prevent") ? 1 << 29 : 0);
                const item = keyName === undefined ? hf : { h: hf, key: keyName.toLowerCase() };
                const key = "$" + type;
                let at = 0;
                while (at < evs.length && (evs[at] !== slot || evs[at + 1] !== key)) at += 3;
                if (at === evs.length) evs.push(slot, key, item);
                else evs[at + 2] = [evs[at + 2], item].flat();
                listen(type);
              }
            }
            const bindStr = part(), binds = [], uses = [];
            if (bindStr !== "") for (const entry of bindStr.split("\x1e")) {
              const c1 = entry.indexOf(","), c2 = entry.indexOf(",", c1 + 1);
              const slot = Number(entry.slice(0, c1)), kind = Number(entry.slice(c1 + 1, c2)), name = entry.slice(c2 + 1);
              binds.push(slot, kind, name);
              if (kind === 5 && uses[uses.length - 1] !== slot) uses.push(slot);
            }
            const t = doc.createElement("template"), html = spec.slice(p);
            t.innerHTML = svg ? `<svg>${html}</svg>` : html;
            const top = svg ? t.content.firstChild : t.content, multi = top.firstChild.nextSibling !== null;
            let proto = top.firstChild;
            if (multi) {
              proto = top;
              if (svg) { proto = doc.createDocumentFragment(); while (top.firstChild !== null) proto.appendChild(top.firstChild); }
            }
            tpls[id] = { proto, multi, root: need[0] === 0, steps: plan(multi ? proto.firstChild : proto, need), evs, binds, uses };
            break;
          }
          case 2: { // MOUNT tpl base place slot tag, then the template's bound values
            const t = tpls[rd()], base = rd();
            let at = rd(), up;
            const slot = rd(), tag = rd();
            if ((at & LINKS) !== 0) { const a = nodes[at & ~LINKS]; up = (at & LINK) !== 0 ? a : a.__up; at &= ~LINKS; }
            const el = t.proto.cloneNode(true), { evs, binds } = t, first = t.multi ? el.firstChild : el;
            collect(first, t, base);
            for (let i = 0; i < evs.length; i += 3) nodes[base + evs[i]][evs[i + 1]] = evs[i + 2];
            let later = null;
            if (t.uses.length === 0) {
              for (let i = 0; i < binds.length; i += 3) apply(nodes[base + binds[i]], binds[i + 1], binds[i + 2], val());
            } else {
              for (let i = 0; i < binds.length; i += 3) {
                const n = nodes[base + binds[i]], kind = binds[i + 1];
                if (kind === 5) (later ??= []).push(n, binds[i + 2], val());
                else apply(n, kind, binds[i + 2], val());
              }
            }
            if (t.multi) {
              for (let c = first; c !== null; c = c.nextSibling) { c.__i = slot; c.__l = tag; if (up !== undefined) c.__up = up; }
              first.__e = el.lastChild;
            } else { el.__i = slot; el.__l = tag; if (up !== undefined) el.__up = up; }
            place(el, at);
            if (later !== null) for (let i = 0; i < later.length; i += 3) use(later[i], later[i + 1], later[i + 2]);
            break;
          }
          case 3: detach(nodes[rd()]); break; // DETACH instance (by its first node)
          case 8: { // CLEAR from node up to a place (an anchor stays)
            const first = nodes[rd()], at = rd() & ~LINKS;
            if (at & PARENT) {
              const p = nodes[at & ~PARENT];
              if (p.firstChild === first) p.textContent = "";
              else for (let x = first; x !== null; ) { const nx = x.nextSibling; x.remove(); x = nx; }
            } else {
              const anchor = nodes[at], p = anchor.parentNode;
              if (p.firstChild === first && p.lastChild === anchor) { p.textContent = ""; p.appendChild(anchor); }
              else for (let x = first; x !== anchor; ) { const nx = x.nextSibling; x.remove(); x = nx; }
            }
            break;
          }
          case 4: move(nodes[rd()], rd() & ~LINKS); break; // INSERT instance (by its first node) at a place
          case 5: { // SET tpl base bindIdx val
            const b = tpls[rd()].binds, base = rd(), i = rd() * 3;
            apply(nodes[base + b[i]], b[i + 1], b[i + 2], val());
            break;
          }
          case 9: { // CALL id node flags fn args: a host function, called for the instance rooted at node
            const id = rd(), node = nodes[rd()], flags = rd(), name = rs(), fn = fns[name], args = val();
            if (fn === undefined) throw new Error(`shief: no host function ${name}`);
            if (flags === 1) { fn(args, noop, new CallCtx(node)); break; }
            let live = true, stored = false;
            const done = (v, e) => {
              if (stored ? !calls.has(id) : !live) return;
              if (flags & 1) { live = false; if (stored) calls.delete(id); }
              if (flags & 2) dispatch((id | REPLY) >>> 0, node, e, v);
            };
            const r = fn(args, done, new CallCtx(node));
            if (typeof r === "function") { if (live) { stored = true; calls.set(id, r); } }
            else if (r !== undefined) done(r);
            else if (live) { stored = true; calls.set(id, null); }
            break;
          }
          case 10: { const id = rd(); calls.get(id)?.(); calls.delete(id); break; } // CANCEL id
          case 13: { // UNUSE tpl base: stops all directives of an instance
            const t = tpls[rd()], base = rd();
            for (let i = 0; i < t.uses.length; i++) unuse(nodes[base + t.uses[i]]);
            break;
          }
          case 12: { // STYLE css: the app's stylesheet
            style = doc.createElement("style");
            style.textContent = rs();
            (doc.head ?? doc.body ?? rootEl.parentNode ?? rootEl).appendChild(style);
            break;
          }
          default: throw new Error(`shief host: unknown op ${op}`);
        }
      }
    }
    for (const end = (u32Ptr >>> 2) + (u32Len >>> 0); ap < end; ) {
      for (let i = rd(), last = i + rd(); i < last; i++) nodes[i] = null;
    }
    stats.flushes++;
    stats.opCount += count;
  };

  let busy = false, qHead = 0;
  const queue = [];
  let routeOff = 0, inPtr = 0, inCap = 0, wp = 0;
  const ensure = (n) => {
    if (wp + n > inCap) {
      inPtr = wasm.shief_ingress_ensure(wp + n) >>> 0;
      inCap = wasm.shief_ingress_cap() >>> 0;
      sync();
    }
  };
  const wStr = (s) => {
    const len = s.length, max = len * 3;
    ensure(4 + max);
    const at = inPtr + wp + 4;
    let i = 0;
    for (; i < len; i++) { const c = s.charCodeAt(i); if (c >= 0x80) break; u8[at + i] = c; }
    const n = i === len ? len : i + enc.encodeInto(s.slice(i), u8.subarray(at + i, at + max)).written;
    dv.setUint32(at - 4, i === len ? (n | 0x80000000) >>> 0 : n, true);
    wp += 4 + n;
  };
  const wU32 = (v) => { ensure(4); dv.setUint32(inPtr + wp, v >>> 0, true); wp += 4; };
  const wF64 = (v) => { ensure(8); dv.setFloat64(inPtr + wp, v, true); wp += 8; };
  const wVal = (x) => {
    if (typeof x === "string") { wU32(0); wStr(x); }
    else if (typeof x === "number" || typeof x === "boolean") { wU32(5); wF64(Number(x)); }
    else wU32(4);
  };
  const routeTmp = [];
  const writeRoute = (el, fallbackEmpty) => {
    let n = 0;
    for (let c = el; c !== rootEl; ) {
      if (c == null) {
        if (!fallbackEmpty) return false;
        sync();
        u32[routeOff] = 0;
        return true;
      }
      const p = c.parentNode;
      if (c.__i !== undefined) {
        routeTmp[n++] = c.__i;
        routeTmp[n++] = c.__l;
        if (c.__up !== undefined && p !== null) { c = c.__up; continue; }
      }
      c = p;
    }
    sync();
    u32[routeOff] = n >>> 1;
    for (let i = 0; i < n; i++) u32[routeOff + 1 + i] = routeTmp[n - 1 - i];
    return true;
  };
  const NONE = Object.freeze({});
  let curE = NONE, curEl = null, curDetail;
  const fire = (h, el, e, detail, more) => {
    if (!writeRoute(el, (h & REPLY) !== 0)) return;
    curE = e ?? NONE; curEl = el; curDetail = detail;
    busy = true;
    try { wasm.shief_dispatch_event(h, more ? 1 : 0); } finally { busy = false; curE = NONE; curEl = null; curDetail = undefined; }
  };
  const read = (ptr, len) => {
    sync();
    let name = "";
    for (let p = ptr >>> 0, end = p + (len >>> 0); p < end; p++) name += String.fromCharCode(u8[p]);
    const f = reads[name];
    if (f === undefined) throw new Error(`shief: no reader ${name}`);
    const v = f(curE, curEl, ctx, curDetail);
    wp = 0;
    if (v === undefined || v === null) return 0;
    if (!Array.isArray(v)) { wVal(v); return 1; }
    for (let i = 0; i < v.length; i++) wVal(v[i]);
    return v.length;
  };
  const drain = () => {
    while (qHead < queue.length && !busy) {
      const h = queue[qHead], el = queue[qHead + 1], e = queue[qHead + 2], detail = queue[qHead + 3];
      qHead += 4;
      fire(h, el, e, detail, (h & REPLY) !== 0 && qHead < queue.length && (queue[qHead] & REPLY) !== 0);
    }
    if (qHead >= queue.length) { queue.length = 0; qHead = 0; }
  };
  const dispatch = (h, el, e, detail) => {
    if (dead) return;
    if (busy) { queue.push(h, el, e, detail); return; }
    fire(h, el, e, detail, false);
    drain();
  };
  const hear = (h, el, e) => {
    if (typeof h === "object") {
      if (String(e.key ?? "").toLowerCase() !== h.key) return false;
      h = h.h;
    }
    if (h & (1 << 29)) e.preventDefault?.();
    dispatch(h & 0x1FFFFFFF, el, e, e.detail);
    if ((h & (1 << 30)) === 0) return false;
    e.stopPropagation?.();
    return true;
  };
  const deliver = (key) => (e) => {
    for (let el = e.target; el != null && el !== rootEl; el = el.parentNode) {
      const entry = el[key];
      if (entry === undefined) continue;
      let stopped = false;
      if (Array.isArray(entry)) for (let i = 0; i < entry.length; i++) stopped = hear(entry[i], el, e) || stopped;
      else stopped = hear(entry, el, e);
      if (stopped) return;
    }
  };
  const listen = (type) => {
    if (listening.has(type)) return;
    const fn = deliver("$" + type);
    listening.set(type, fn);
    rootEl.addEventListener(type, fn, true);
  };
  ctx.emit = (el, type, detail) => listening.get(type)?.({ type, target: el, detail });

  let rp = 0;
  const rU32 = () => { const v = dv.getUint32(inPtr + rp, true); rp += 4; return v; };
  const rF64 = () => { const v = dv.getFloat64(inPtr + rp, true); rp += 8; return v; };
  const rStr = () => { const n = rU32(); const s = dec.decode(u8.subarray(inPtr + rp, inPtr + rp + n)); rp += n; return s; };
  const rJsVal = () => {
    switch (rU32()) {
      case 0: return rStr();
      case 2: return false;
      case 3: return true;
      case 4: return null;
      case 5: return rF64();
      case 7: { const id = rU32(); return id === 0 ? null : refs[id]; }
      default: return undefined;
    }
  };
  const wJsVal = (x) => {
    if (x === null) wU32(4);
    else if (x === undefined) wU32(8);
    else if (typeof x === "boolean") wU32(x ? 3 : 2);
    else if (typeof x === "number") { wU32(5); wF64(x); }
    else if (typeof x === "string") { wU32(0); wStr(x); }
    else { wU32(7); wU32(boxRef(x)); }
  };
  const jsOp = (op, target, argc, ptr, cap) => {
    sync();
    inPtr = ptr >>> 0;
    inCap = cap >>> 0;
    rp = 0;
    const args = new Array(argc >>> 0);
    for (let i = 0; i < args.length; i++) args[i] = rJsVal();
    let res;
    try {
      const obj = target === 0 ? undefined : refs[target >>> 0];
      switch (op >>> 0) {
        case 0:
          switch (target >>> 0) {
            case 0: res = globalThis; break;
            case 1: res = doc; break;
            case 2: res = rootEl; break;
            case 3: res = curE === NONE ? null : curE; break;
            case 4: res = curEl; break;
            case 5: res = {}; break;
            case 6: res = args; break;
            default: res = undefined;
          }
          break;
        case 1: res = obj[args[0]]; break;
        case 2: obj[args[0]] = args[1]; res = undefined; break;
        case 3: res = args[0] == null ? obj(...args.slice(1)) : obj[args[0]](...args.slice(1)); break;
        case 4: res = new obj(...args); break;
        case 5: res = delete obj[args[0]]; break;
        case 6: res = args[0] in obj; break;
        case 7: res = obj instanceof args[0]; break;
        case 8: res = typeof obj; break;
        case 9: res = obj === args[0]; break;
        default: throw new Error(`unknown js op ${op}`);
      }
    } catch (err) {
      inPtr = wasm.shief_ingress_ptr() >>> 0;
      inCap = wasm.shief_ingress_cap() >>> 0;
      sync();
      wp = 0;
      wStr(String(err?.message ?? err));
      return 1;
    }
    inPtr = wasm.shief_ingress_ptr() >>> 0;
    inCap = wasm.shief_ingress_cap() >>> 0;
    sync();
    wp = 0;
    wJsVal(res);
    return 0;
  };

  const imports = {
    env: {
      shief_flush: flush,
      shief_read: read,
      shief_js_op: jsOp,
      shief_js_drop: dropRef,
      shief_panic: (ptr, len) => {
        sync();
        const msg = dec.decode(u8.subarray(ptr >>> 0, (ptr >>> 0) + (len >>> 0)));
        if (options.onPanic) options.onPanic(msg); else console.error("Shief panic:", msg);
      },
    },
  };
  if (options.instantiate) wasm = await options.instantiate(imports);
  else {
    const src = typeof wasmSource === "string" || wasmSource instanceof URL
      ? await (await fetch(wasmSource)).arrayBuffer() : wasmSource;
    ({ instance: { exports: wasm } } = await WebAssembly.instantiate(src, imports));
  }
  memory = wasm.memory;
  sync();
  routeOff = (wasm.shief_route_ptr() >>> 0) >>> 2;
  inPtr = wasm.shief_ingress_ptr() >>> 0;
  inCap = wasm.shief_ingress_cap() >>> 0;
  busy = true;
  try { wasm.shief_init(0); } finally { busy = false; }
  drain();
  const entry = typeof wasmSource === "string" ? { wasmUrl: wasmSource } : null;
  if (entry !== null) (globalThis.__shiefApps ??= new Set()).add(entry);
  const destroy = () => {
    dead = true;
    globalThis.__shiefApps?.delete(entry);
    for (const c of calls.values()) c?.();
    calls.clear();
    refs.length = 1;
    freeRefs.length = 0;
    for (const n of [...using]) unuse(n);
    for (const [type, fn] of listening) rootEl.removeEventListener(type, fn, true);
    listening.clear();
    style?.remove();
    rootEl.textContent = "";
  };
  return { wasm, memory, nodes, refs, stats, destroy };
}

