export const fetch = ([url, method, body, contentType, ...hs], done, o) => {
  const f = o.fetch ?? ((url, init) => globalThis.fetch(url, init));
  const ctrl = typeof AbortController === "function" ? new AbortController() : null;
  const init = { method, signal: ctrl?.signal };
  if (method !== "GET" && method !== "HEAD") init.body = body;
  const headers = {};
  if (contentType !== "") headers["Content-Type"] = contentType;
  for (let i = 0; i + 1 < hs.length; i += 2) headers[hs[i]] = hs[i + 1];
  if (Object.keys(headers).length > 0) init.headers = headers;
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

export const send = () => null;

const timer = (set, clear) => ([ms], done, o) => {
  const h = (o[set] ?? globalThis[set])(() => done(null), ms);
  return () => (o[clear] ?? globalThis[clear])(h);
};
export const after = timer("setTimeout", "clearTimeout");
export const every = timer("setInterval", "clearInterval");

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
export const onKeyDown = (_, done, o) => {
  const target = o.globalTarget ?? o.document;
  const fn = (e) => { if (!typing(e.target)) done(null, e); };
  target.addEventListener("keydown", fn, false);
  return () => target.removeEventListener("keydown", fn, false);
};

export const uses = {
  focus: (el, on) => {
    if (on) el.focus?.();
    return { update: (v) => { if (v) el.focus?.(); } };
  },
  measure: (el, _, o) => {
    const send = () => { const r = el.getBoundingClientRect?.(); o.emit(el, "size", [r?.width ?? 0, r?.height ?? 0]); };
    const RO = o.ResizeObserver ?? globalThis.ResizeObserver;
    if (typeof RO !== "function") { send(); return { update() {} }; }
    const ro = new RO(send);
    ro.observe(el);
    return { update() {}, destroy: () => ro.disconnect() };
  },
};

const files = (o) => (o.root.__shiefFiles ??= { next: 1, held: new Map() });

let boxE = null, boxEl = null, box = null;
const rect = (e, el) => {
  if (e !== boxE || el !== boxEl) { boxE = e; boxEl = el; box = el?.getBoundingClientRect?.() ?? null; }
  return box;
};
const wheel = (e) => (e.deltaMode === 1 ? 16 : e.deltaMode === 2 ? 800 : 1);

export const reads = {
  value: (e) => String(e.target?.value ?? ""),
  checked: (e) => e.target?.checked === true,
  key: (e) => String(e.key ?? ""),
  x: (e, el) => (e.clientX === undefined ? 0 : e.clientX - (rect(e, el)?.left ?? 0)),
  y: (e, el) => (e.clientY === undefined ? 0 : e.clientY - (rect(e, el)?.top ?? 0)),
  dx: (e) => (e.deltaX ?? 0) * wheel(e),
  dy: (e) => (e.deltaY ?? 0) * wheel(e),
  buttons: (e) => e.buttons ?? 0,
  mods: (e) => (e.shiftKey ? 1 : 0) | (e.ctrlKey ? 2 : 0) | (e.altKey ? 4 : 0) | (e.metaKey ? 8 : 0),
  pointer: (e) => e.pointerId ?? 0,
  dataId: (e, el) => {
    for (let c = e.target; c != null; c = c.parentNode) {
      const v = c.getAttribute?.("data-id");
      if (v != null) return v;
      if (c === el) break;
    }
    return "";
  },
  detail: (e, el, o, d) => d,
  files: (e, _, o) => {
    const fs = files(o), out = [];
    for (const f of e.dataTransfer?.files ?? e.target?.files ?? []) {
      const h = fs.next++;
      fs.held.set(h, f);
      out.push(h, String(f.name ?? ""), String(f.type ?? ""), Number(f.size ?? 0));
    }
    return out;
  },
  text: (e) => String((e.clipboardData ?? e.dataTransfer)?.getData?.("text/plain") ?? ""),
  scroll: (_, el) => [el.scrollTop ?? 0, el.scrollLeft ?? 0, el.scrollWidth ?? 0, el.scrollHeight ?? 0,
    el.clientWidth ?? 0, el.clientHeight ?? 0],
  selection: (e) => [e.target?.selectionStart ?? 0, e.target?.selectionEnd ?? 0],
};

export const readText = ([h], done, o) => {
  const fs = files(o), f = fs.held.get(h);
  fs.held.delete(h);
  if (f === undefined) return "";
  Promise.resolve().then(() => f.text()).then((t) => done(String(t)), () => done(""));
};

