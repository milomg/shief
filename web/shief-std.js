// Host functions for Shief/Std.lean. Each takes the call's arguments (an array of strings and numbers), `done`
// (reports back a value or an array of strings and numbers, and optionally the DOM event it came from; a
// call kept running may call it again) and the host's context (its options, root, document and stats); it returns a cancel function, or a value to
// report back at once. Elements are found by a CSS selector within the app's root.

export const fetch = ([url, method, body, contentType, ...hs], done, o) => {
  const f = o.fetch ?? ((url, init) => globalThis.fetch(url, init));
  const ctrl = typeof AbortController === "function" ? new AbortController() : null;
  const init = { method, signal: ctrl?.signal };
  if (method !== "GET" && method !== "HEAD") init.body = body;
  const headers = {};
  if (contentType !== "") headers["Content-Type"] = contentType;
  for (let i = 0; i + 1 < hs.length; i += 2) headers[hs[i]] = hs[i + 1];
  if (Object.keys(headers).length > 0) init.headers = headers;
  // status, body, header count, then each header's name and value
  const reply = (status, text, h) => {
    const out = [status, text, 0];
    if (typeof h?.forEach === "function") h.forEach((value, name) => out.push(String(name), String(value)));
    else for (const [name, value] of Object.entries(h ?? {})) out.push(name, String(value));
    out[2] = (out.length - 3) / 2;
    return out;
  };
  Promise.resolve()
    .then(() => f(url, init))
    .then(async (r) => done(reply(r.status, await r.text(), r.headers)))
    .catch((err) => { if (err?.name !== "AbortError") done(reply(0, String(err?.message ?? err))); });
  return () => ctrl?.abort();
};

const store = (o) => o.storage ?? globalThis.localStorage;
export const storageGet = ([key], done, o) => store(o).getItem(key);
export const storageSet = ([key, value], done, o) => { store(o).setItem(key, value); };

const loc = (o) => o.location ?? globalThis.location;
const here = (o) => { const l = loc(o); return [l.pathname, l.search, l.hash]; };
export const getLocation = (_, done, o) => here(o);
export const pushState = ([url], done, o) => { (o.history ?? globalThis.history).pushState(null, "", url); };
export const onPopState = (_, done, o) => {
  const target = o.globalTarget ?? globalThis;
  const fn = () => done(here(o));
  target.addEventListener("popstate", fn);
  return () => target.removeEventListener("popstate", fn);
};

/** Reports back at once: the app hears it as soon as the event at hand is done with. */
export const send = () => null;

const timer = (set, clear) => ([ms], done, o) => {
  const h = (o[set] ?? globalThis[set])(() => done(null), ms);
  return () => (o[clear] ?? globalThis[clear])(h);
};
export const after = timer("setTimeout", "clearTimeout");
export const every = timer("setInterval", "clearInterval");

/** Every frame with its time, or (`nextFrame`) the next one with the time it ran. */
const frames = (every) => (_, done, o) => {
  const raf = o.requestAnimationFrame ?? globalThis.requestAnimationFrame;
  if (typeof raf !== "function") return () => {};
  let h;
  const run = (t) => { if (every) { h = raf(run); done(t); } else done(performance.now()); };
  h = raf(run);
  return () => (o.cancelAnimationFrame ?? globalThis.cancelAnimationFrame)?.(h);
};
export const onFrame = frames(true);
export const nextFrame = frames(false);

// The first element matching `sel` in the instance that made the call (its nodes, from its first to its `__e`
// if it has several) or else in the app
const el = (sel, o) => {
  const n = o.node ?? o.root;
  for (let x = n; x != null; x = x.nextSibling) {
    const hit = x.matches?.(sel) ? x : x.querySelector?.(sel);
    if (hit != null) return hit;
    if (x === (n.__e ?? n)) break;
  }
  return null;
};
export const focus = ([sel], done, o) => { el(sel, o)?.focus?.(); };
export const measure = ([sel], done, o) => {
  const r = el(sel, o)?.getBoundingClientRect?.();
  return [r?.width ?? 0, r?.height ?? 0];
};
export const capturePointer = ([sel, id], done, o) => {
  try { el(sel, o)?.setPointerCapture?.(id); } catch { /* the pointer is already gone */ }
};

const typing = (t) => t != null && (t.tagName === "INPUT" || t.tagName === "TEXTAREA" || t.isContentEditable === true);
/** Keys pressed anywhere on the page, except while typing in a field. */
export const onKeyDown = (_, done, o) => {
  const target = o.globalTarget ?? o.document;
  const fn = (e) => { if (!typing(e.target)) done(null, e); };
  target.addEventListener("keydown", fn, false);
  return () => target.removeEventListener("keydown", fn, false);
};

/** Every click, input and change in the app, once the app has handled it: when it started and ended,
 * and the flushes and ops it cost. The app listens on its root while capturing, so this starts the clock
 * on the document (capturing, so before it) and stops it on the root as the event bubbles (after it). */
export const onInteraction = (_, done, o) => {
  const root = o.root, stats = o.stats;
  const doc = typeof o.document?.addEventListener === "function" ? o.document : root;
  let s = null;
  const begin = (e) => { s = { e, start: performance.now(), flushes: stats.flushes, ops: stats.opCount }; };
  const end = (e) => {
    if (s === null || s.e !== e) return;
    const { start, flushes, ops } = s;
    s = null;
    const t = e.target?.closest?.("button, a, input, select, textarea");
    const target = t?.id || t?.textContent?.trim().slice(0, 18) || "";
    done([e.type, target, start, performance.now(), stats.flushes - flushes, stats.opCount - ops]);
  };
  const types = ["click", "input", "change"];
  for (const type of types) { doc.addEventListener(type, begin, true); root.addEventListener(type, end, false); }
  return () => { for (const type of types) { doc.removeEventListener(type, begin, true); root.removeEventListener(type, end, false); } };
};

/** Directives, for `use:name={v}` (see shief-host.js). */
export const uses = {
  /** Focuses the element when it appears with `true` and whenever its value turns `true`. */
  focus: (el, on) => {
    if (on) el.focus?.();
    return { update: (v) => { if (v) el.focus?.(); } };
  },
  /** Sends the element a `size` event with its width and height (`ev.size`): now, and whenever it
   * changes where there is a ResizeObserver. */
  measure: (el, _, o) => {
    const send = () => { const r = el.getBoundingClientRect?.(); o.emit(el, "size", [r?.width ?? 0, r?.height ?? 0]); };
    const RO = o.ResizeObserver ?? globalThis.ResizeObserver;
    if (typeof RO !== "function") { send(); return { update() {} }; }
    const ro = new RO(send);
    ro.observe(el);
    return { update() {}, destroy: () => ro.disconnect() };
  },
};

// Files `reads.files` handed to Lean, by handle, until `readText` reads them (keyed on root so per-call ctx shares them)
const files = (o) => (o.root.__shiefFiles ??= { next: 1, held: new Map() });

// The element's box, once per event and element: the position readers of one event share it
let boxE = null, boxEl = null, box = null;
const rect = (e, el) => {
  if (e !== boxE || el !== boxEl) { boxE = e; boxEl = el; box = el?.getBoundingClientRect?.() ?? null; }
  return box;
};
const wheel = (e) => (e.deltaMode === 1 ? 16 : e.deltaMode === 2 ? 800 : 1);

/** Readers: what `ev.read "name"` and the accessors built on it (`ev.value`, `ev.x`, `ev.files`, …) read, called
 * as read(event, el, ctx, detail) while the event is handled (see shief-host.js). */
export const reads = {
  /** The target's value and checked. */
  value: (e) => String(e.target?.value ?? ""),
  checked: (e) => e.target?.checked === true,
  key: (e) => String(e.key ?? ""),
  /** A pointer's or the wheel's position, relative to the element with the handler. */
  x: (e, el) => (e.clientX === undefined ? 0 : e.clientX - (rect(e, el)?.left ?? 0)),
  y: (e, el) => (e.clientY === undefined ? 0 : e.clientY - (rect(e, el)?.top ?? 0)),
  /** The wheel's movement, in pixels. */
  dx: (e) => (e.deltaX ?? 0) * wheel(e),
  dy: (e) => (e.deltaY ?? 0) * wheel(e),
  buttons: (e) => e.buttons ?? 0,
  /** Shift 1, Ctrl 2, Alt 4, Meta 8. */
  mods: (e) => (e.shiftKey ? 1 : 0) | (e.ctrlKey ? 2 : 0) | (e.altKey ? 4 : 0) | (e.metaKey ? 8 : 0),
  pointer: (e) => e.pointerId ?? 0,
  /** The `data-id` of the nearest element from the target up to the one with the handler. */
  dataId: (e, el) => {
    for (let c = e.target; c != null; c = c.parentNode) {
      const v = c.getAttribute?.("data-id");
      if (v != null) return v;
      if (c === el) break;
    }
    return "";
  },
  /** What a host call reported, what a directive or custom element sent, or a click's count. */
  detail: (e, el, o, d) => d,
  /** A drop's or a file input's files: handle, name, type and size of each (`ev.files`). */
  files: (e, _, o) => {
    const fs = files(o), out = [];
    for (const f of e.dataTransfer?.files ?? e.target?.files ?? []) {
      const h = fs.next++;
      fs.held.set(h, f);
      out.push(h, String(f.name ?? ""), String(f.type ?? ""), Number(f.size ?? 0));
    }
    return out;
  },
  /** A paste's or a drop's plain text (`ev.text`). */
  text: (e) => String((e.clipboardData ?? e.dataTransfer)?.getData?.("text/plain") ?? ""),
  /** The element's scroll position and sizes (`ev.scroll`). */
  scroll: (_, el) => [el.scrollTop ?? 0, el.scrollLeft ?? 0, el.scrollWidth ?? 0, el.scrollHeight ?? 0,
    el.clientWidth ?? 0, el.clientHeight ?? 0],
  /** The target field's selection: start and end (`ev.selection`). */
  selection: (e) => [e.target?.selectionStart ?? 0, e.target?.selectionEnd ?? 0],
};

/** The text of a file that `reads.files` handed out; the handle is spent. */
export const readText = ([h], done, o) => {
  const fs = files(o), f = fs.held.get(h);
  fs.held.delete(h);
  if (f === undefined) return "";
  Promise.resolve().then(() => f.text()).then((t) => done(String(t)), () => done(""));
};
