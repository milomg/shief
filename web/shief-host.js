// Host for Shief apps (Shief/App.lean): a fixed set of DOM ops.
// Templates arrive in the op stream; events are delegated from the root. Host functions (`fns`, with
// `shief-std.js` built in) are called as fn(args, done, ctx); ctx has the options, root, document, stats
// and emit. done(value, event) reports back as an event on the instance that made the call: `value` (one
// value or an array) is its `ev.detail`, and a DOM event, if given, is what the other readers read. Directives (`uses`, for `use:name={v}`) are called as use(el, v, ctx) once the element is in
// the page and return nothing, a stop function or { update(v), destroy() }; without update, a new value
// restarts them. ctx.emit(el, type, detail) sends the element an event that the app's `on:type` gets,
// `detail` as `ev.detail`. Nothing about an event is sent to Lean until a handler asks: `ev.read "name"` (and
// every accessor, `ev.value`, `ev.x`, `ev.detail`, …) calls reader `name` of `reads` (`shief-std.js`'s and
// the app's own) as read(event, el, ctx, detail) while the event is being handled: the DOM event (an empty
// object for a reply without one), the element with the handler (a reply's: its instance's root), and the
// pushed detail. It returns a string, number, boolean, or an array of them.

import * as std from "./shief-std.js";

// A reply's tag: the call's id with this bit
const REPLY = 0x80000000;

export async function mount(wasmSource, rootEl, options = {}) {
  const doc = options.document ?? globalThis.document;
  const dec = new TextDecoder();
  const enc = new TextEncoder();
  const nodes = [rootEl];
  const tpls = [];
  const listening = new Map();
  const { uses: stdUses, reads: stdReads, ...stdFns } = std;
  const fns = { ...stdFns, ...options.fns };
  const uses = { ...stdUses, ...options.uses };
  const reads = { ...stdReads, ...options.reads };
  // Calls that wait to report back or run until cancelled, by id: each one's cancel function, or null
  const calls = new Map();
  // Elements with running directives, for destroy
  const using = new Set();
  let dead = false;
  let style = null;
  const stats = { flushes: 0, opCount: 0 };
  // What host functions get: the options, and the app's root, document and stats
  const ctx = Object.assign(Object.create(options), { root: rootEl, document: doc, stats });
  // What one call gets: ctx, and the node of the instance that made it (one shape for every call)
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

  // Op arguments: u32 words, and strings as (offset, length | ascii << 31) into the string buffer
  let ap = 0, fp = 0, sPtr = 0;
  const rd = () => u32[ap++];
  const rs = () => {
    const off = u32[ap++], tagged = u32[ap++], len = tagged & 0x7FFFFFFF, p = sPtr + off;
    if ((tagged & 0x80000000) !== 0 && len <= 24) {
      let s = "";
      for (let i = 0; i < len; i++) s += String.fromCharCode(u8[p + i]);
      return s;
    }
    return dec.decode(u8.subarray(p, p + len));
  };
  // Value: 0 string, 1 u32, 2 false, 3 true, 4 none, 5 f64, 6 array (a count, then each value)
  const val = () => {
    switch (rd()) {
      case 0: return rs();
      case 1: return rd();
      case 2: return false;
      case 3: return true;
      case 5: return f64[fp++];
      case 6: { const a = new Array(rd()); for (let i = 0; i < a.length; i++) a[i] = val(); return a; }
      default: return null;
    }
  };

  // Directives: each element keeps its running ones by name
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

  // A bound value: 0 a text node's text, 1 attribute, 2 property, 3 style property, 4 class toggle, 5 directive,
  // 6 all the text of an element (which has no text node until it has text). All but text come with a name.
  const nameOf = (kind) => (kind === 0 || kind === 6 ? "" : rs());
  const apply = (n, kind, name, v) => {
    switch (kind) {
      case 0: n.data = String(v); break;
      case 1:
        if (v === null || v === false) n.removeAttribute(name);
        else n.setAttribute(name, v === true ? "" : String(v));
        if (typeof v === "boolean" && typeof n[name] === "boolean") n[name] = v;
        break;
      case 2: n[name] = v; break;
      case 3: if (v === null || v === "") n.style.removeProperty(name); else n.style.setProperty(name, String(v)); break;
      case 5: use(n, name, v); break;
      case 6: if (n.firstChild === null) n.textContent = String(v); else n.firstChild.data = String(v); break;
      default: n.classList.toggle(name, v === true);
    }
  };

  // A place: before an anchor node, or (top bit) at the end of an element. In MOUNT, LINK says the anchor is at
  // the top level of a fragment, so the instance is the fragment's sibling: its route links up to the anchor
  // (`__up`), which carries the fragment's (slot, tag). SIB says the node is a sibling instance in such a
  // region: the new one links where that one does. Other ops ignore both.
  const PARENT = 0x80000000, LINK = 0x40000000, SIB = 0x20000000, LINKS = LINK | SIB;
  const place = (n, at) => {
    if (at & PARENT) nodes[at & ~PARENT].appendChild(n);
    else { const a = nodes[at]; a.parentNode.insertBefore(n, a); }
  };
  // An instance of a template of several nodes ("fragment") is the run of siblings from its first node to the
  // one its `__e` names; anything else is one node. Moved or removed by its first node.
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

  // The way from a template's first node through the nodes it needs (`need`: their places in document order), worked
  // out once: each step goes down to a first child (2) or up some levels (the count, from bit 2) and across to
  // the next sibling, and keeps the node it reaches if it is needed (1). Parts with nothing needed are passed over.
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
  // The nodes a mounted template needs, numbered from `base`
  const collect = (root, t, base) => {
    let n = root;
    if (t.root) nodes[base++] = n;
    for (const step of t.steps) {
      if (step & 2) n = n.firstChild;
      else {
        for (let up = step >> 2; up > 0; up--) n = n.parentNode;
        n = n.nextSibling;
      }
      if (step & 1) nodes[base++] = n;
    }
  };

  // After the ops' arguments come the node ids the flush frees, (base, count) pairs: the host drops them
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
          case 1: { // DEFINE id html needs events binds
            const id = rd(), t = doc.createElement("template"), html = rs(), svg = rd() !== 0;
            t.innerHTML = svg ? `<svg>${html}</svg>` : html;
            const need = new Array(rd());
            for (let i = 0; i < need.length; i++) need[i] = rd();
            // (slot, key, handler)*: an element's handlers for one type together, an array if several
            const evs = [];
            for (let n = rd(); n > 0; n--) {
              // `keydown.enter.prevent`: the type, then modifiers: stop, prevent, or the one key that fires it
              const slot = rd(), [type, ...mods] = rs().split("."), h = rd();
              const keyName = mods.find((m) => m !== "stop" && m !== "prevent");
              const hf = h | (mods.includes("stop") ? 1 << 30 : 0) | (mods.includes("prevent") ? 1 << 29 : 0);
              const entry = keyName === undefined ? hf : { h: hf, key: keyName.toLowerCase() };
              const key = "$" + type;
              let at = 0;
              while (at < evs.length && (evs[at] !== slot || evs[at + 1] !== key)) at += 3;
              if (at === evs.length) evs.push(slot, key, entry);
              else evs[at + 2] = [evs[at + 2], entry].flat();
              listen(type);
            }
            // (slot, kind, name)*
            const binds = [];
            for (let n = rd(); n > 0; n--) { const slot = rd(), kind = rd(); binds.push(slot, kind, nameOf(kind)); }
            // One node is cloned as it is; several are a fragment, cloned whole
            const top = svg ? t.content.firstChild : t.content, multi = top.firstChild.nextSibling !== null;
            let proto = top.firstChild;
            if (multi) {
              proto = top;
              if (svg) { proto = doc.createDocumentFragment(); while (top.firstChild !== null) proto.appendChild(top.firstChild); }
            }
            tpls[id] = { proto, multi, root: need[0] === 0, steps: plan(multi ? proto.firstChild : proto, need), evs, binds };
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
            // Directives start once the element is in the page
            let later = null;
            for (let i = 0; i < binds.length; i += 3) {
              const n = nodes[base + binds[i]], kind = binds[i + 1];
              if (kind === 5) (later ??= []).push(n, binds[i + 2], val());
              else apply(n, kind, binds[i + 2], val());
            }
            // Each top-level node names the instance, for routing events (and a reply to its first node)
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
          case 5: { const n = nodes[rd()], kind = rd(); apply(n, kind, nameOf(kind), val()); break; } // SET
          case 9: { // CALL id node flags fn args: a host function, called for the instance rooted at node
            // flags: 1 it reports back at most once, 2 the app reads what it reports. A call that reports
            // back or runs until cancelled is kept (with its cancel function, once it has one) while it waits.
            const id = rd(), node = nodes[rd()], flags = rd(), name = rs(), fn = fns[name], args = val();
            if (fn === undefined) throw new Error(`shief: no host function ${name}`);
            if (flags !== 1) calls.set(id, null);
            const done = (v, e) => {
              if (!calls.has(id)) return;
              if (flags & 1) calls.delete(id);
              if (flags & 2) dispatch((id | REPLY) >>> 0, node, e, v);
            };
            const r = fn(args, done, new CallCtx(node));
            if (typeof r === "function") { if (calls.has(id)) calls.set(id, r); }
            else if (r !== undefined) done(r);
            break;
          }
          case 10: { const id = rd(); calls.get(id)?.(); calls.delete(id); break; } // CANCEL id
          case 13: unuse(nodes[rd()]); break; // UNUSE node: stops its directives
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

  // Events: the nearest element with a handler for the type; route = (list tag, slot) of each
  // enclosing list row, outermost first
  let busy = false;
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
    const max = s.length * 3;
    ensure(4 + max);
    const at = inPtr + wp, n = enc.encodeInto(s, u8.subarray(at + 4, at + 4 + max)).written;
    dv.setUint32(at, n, true);
    wp += 4 + n;
  };
  const wU32 = (v) => { ensure(4); dv.setUint32(inPtr + wp, v >>> 0, true); wp += 4; };
  const wF64 = (v) => { ensure(8); dv.setFloat64(inPtr + wp, v, true); wp += 8; };
  // Tagged as `val` reads: a string (0), a number or boolean (5, as f64) or anything else (4)
  const wVal = (x) => {
    if (typeof x === "string") { wU32(0); wStr(x); }
    else if (typeof x === "number" || typeof x === "boolean") { wU32(5); wF64(Number(x)); }
    else wU32(4);
  };
  // The route to the instance holding `el`: (list tag, slot) of each instance from the app's down to it, read off
  // their top-level nodes; an instance linked up (`__up`) goes on from there. Null if `el` has left the page.
  const routeTo = (el) => {
    const path = [];
    for (let c = el; c !== rootEl; ) {
      if (c == null) return null;
      const p = c.parentNode;
      if (c.__i !== undefined) {
        path.push(c.__i, c.__l);
        if (c.__up !== undefined && p !== null) { c = c.__up; continue; }
      }
      c = p;
    }
    return path.reverse();
  };
  const setRoute = (path) => {
    sync();
    u32[routeOff] = path.length >>> 1;
    for (let i = 0; i < path.length; i++) u32[routeOff + 1 + i] = path[i];
  };
  // The event being dispatched, for the readers: the DOM event, the element with the handler, the detail
  const NONE = Object.freeze({});
  let curE = NONE, curEl = null, curDetail;
  // Handler h (or a reply, h with REPLY) on the instance holding `el`; `more` replies follow at once, so Lean
  // holds the flush. An event is dropped if `el` has left the page; a reply goes to the app, which made no
  // such call.
  const fire = (h, el, e, detail, more) => {
    const path = routeTo(el) ?? ((h & REPLY) !== 0 ? [] : null);
    if (path === null) return;
    setRoute(path);
    curE = e ?? NONE; curEl = el; curDetail = detail;
    busy = true;
    try { wasm.shief_dispatch_event(h, more ? 1 : 0); } finally { busy = false; curE = NONE; curEl = null; curDetail = undefined; }
  };
  // Reader `name` (ASCII, from Lean) on the event being dispatched: its values written for Lean, and their count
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
  // Replies one after another are heard with one flush
  const drain = () => {
    while (queue.length > 0 && !busy) {
      const [h, el, e, detail] = queue.shift();
      fire(h, el, e, detail, (h & REPLY) !== 0 && queue.length > 0 && (queue[0][0] & REPLY) !== 0);
    }
  };
  // An event or a reply, queued while Lean runs
  const dispatch = (h, el, e, detail) => {
    if (dead) return;
    if (busy) { queue.push([h, el, e, detail]); return; }
    fire(h, el, e, detail, false);
    drain();
  };
  // Handler `h` of `el` hears `e` (a key handler, only its key): true if it stops the event there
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
  // Each element from the target up with a handler for the type gets the event, until one stops it. One
  // listener per type, so the handler lookup sees one property name. An element that has left the page has no
  // route (`fire`), so its events go nowhere.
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
  // No listener for the type means no handler for it
  ctx.emit = (el, type, detail) => listening.get(type)?.({ type, target: el, detail });

  const imports = {
    env: {
      shief_flush: flush,
      shief_read: read,
      shief_panic: (ptr, len) => {
        sync();
        const msg = dec.decode(u8.subarray(ptr >>> 0, (ptr >>> 0) + (len >>> 0)));
        if (options.onPanic) options.onPanic(msg); else console.error("Shief panic:", msg);
      },
    },
  };
  const src = typeof wasmSource === "string" || wasmSource instanceof URL
    ? await (await fetch(wasmSource)).arrayBuffer() : wasmSource;
  ({ instance: { exports: wasm } } = await WebAssembly.instantiate(src, imports));
  memory = wasm.memory;
  sync();
  routeOff = (wasm.shief_route_ptr() >>> 0) >>> 2;
  inPtr = wasm.shief_ingress_ptr() >>> 0;
  inCap = wasm.shief_ingress_cap() >>> 0;
  busy = true;
  try { wasm.shief_init(0); } finally { busy = false; }
  drain();
  // The dev server's client reloads the page when this app's wasm is rebuilt
  const entry = typeof wasmSource === "string" ? { wasmUrl: wasmSource } : null;
  if (entry !== null) (globalThis.__shiefApps ??= new Set()).add(entry);
  const destroy = () => {
    dead = true;
    globalThis.__shiefApps?.delete(entry);
    for (const c of calls.values()) c?.();
    calls.clear();
    for (const n of [...using]) unuse(n);
    for (const [type, fn] of listening) rootEl.removeEventListener(type, fn, true);
    listening.clear();
    style?.remove();
    rootEl.textContent = "";
  };
  return { wasm, memory, nodes, stats, destroy };
}
