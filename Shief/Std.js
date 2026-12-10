const modsOf = (e) =>
  (e.shiftKey ? 1 : 0) | (e.ctrlKey ? 2 : 0) | (e.altKey ? 4 : 0) | (e.metaKey ? 8 : 0);

const rectOf = (el) =>
  typeof el.getBoundingClientRect === "function" ? el.getBoundingClientRect() : null;

export function pointer(rt, e, el) {
  const cx = e.clientX ?? 0, cy = e.clientY ?? 0;
  const r = rectOf(el);
  return {
    x: r === null ? cx : cx - r.left, y: r === null ? cy : cy - r.top,
    clientX: cx, clientY: cy,
    buttons: e.buttons ?? 0, mods: modsOf(e), id: e.pointerId ?? 0,
  };
}

export function wheel(rt, e, el) {
  if (typeof e.preventDefault === "function") e.preventDefault();
  const cx = e.clientX ?? 0, cy = e.clientY ?? 0;
  const r = rectOf(el);
  const scale = e.deltaMode === 1 ? 16 : e.deltaMode === 2 ? 800 : 1;
  return {
    x: r === null ? cx : cx - r.left, y: r === null ? cy : cy - r.top,
    dx: (e.deltaX ?? 0) * scale, dy: (e.deltaY ?? 0) * scale, mods: modsOf(e),
  };
}

export const key = (rt, e) => ({ key: e.key ?? "", mods: modsOf(e) });
export const value = (rt, e, el) => el.value ?? "";
export const checked = (rt, e, el) => el.checked === true;
export const preventDefault = (rt, e) => {
  if (typeof e.preventDefault === "function") e.preventDefault();
};

export const latest = (prev, next) => next;
export const sumWheel = (prev, next) => {
  next.dx += prev.dx;
  next.dy += prev.dy;
  return next;
};

export function fetch(rt, req, done) {
  const f = rt.options.fetch ?? ((url, init) => globalThis.fetch(url, init));
  const ctrl = typeof AbortController === "function" ? new AbortController() : null;
  const init = { method: req.method, signal: ctrl?.signal };
  if (req.method !== "GET" && req.method !== "HEAD") init.body = req.body;
  const headers = {};
  let hasHeaders = false;
  if (req.contentType !== "") { headers["Content-Type"] = req.contentType; hasHeaders = true; }
  if (Array.isArray(req.headers)) {
    for (const h of req.headers) { headers[h.name] = h.value; hasHeaders = true; }
  }
  if (hasHeaders) init.headers = headers;
  const extractHeaders = (h) => {
    const out = [];
    if (!h) return out;
    if (typeof h.forEach === "function") h.forEach((value, name) => out.push({ name: String(name), value: String(value) }));
    else if (typeof h === "object") {
      for (const [name, value] of Object.entries(h)) out.push({ name: String(name), value: String(value) });
    }
    return out;
  };
  Promise.resolve()
    .then(() => f(req.url, init))
    .then(async (r) => done.end({ status: r.status, body: await r.text(), headers: extractHeaders(r.headers) }))
    .catch((err) => {
      if (err?.name === "AbortError") return;
      done.end({ status: 0, body: String(err?.message ?? err), headers: [] });
    });
  return () => ctrl?.abort();
}

const timers = (rt) => ({
  set: rt.options.setTimeout ?? ((fn, ms) => setTimeout(fn, ms)),
  clear: rt.options.clearTimeout ?? ((h) => clearTimeout(h)),
});

export function after(rt, ms, done) {
  const t = timers(rt);
  const h = t.set(() => done.end(), ms);
  return () => t.clear(h);
}

export function every(rt, ms, tick) {
  const set = rt.options.setInterval ?? ((fn, ms) => setInterval(fn, ms));
  const clear = rt.options.clearInterval ?? ((h) => clearInterval(h));
  const h = set(() => tick(), ms);
  return () => clear(h);
}

const frames = (rt) => ({
  raf: rt.options.requestAnimationFrame ?? globalThis.requestAnimationFrame,
  caf: rt.options.cancelAnimationFrame ?? globalThis.cancelAnimationFrame,
});

export function onFrame(rt, tick) {
  const { raf, caf } = frames(rt);
  if (typeof raf !== "function") return;
  let h;
  const loop = (t) => { h = raf(loop); tick(t); };
  h = raf(loop);
  return () => caf?.(h);
}

export function nextFrame(rt, done) {
  const { raf, caf } = frames(rt);
  if (typeof raf !== "function") return;
  const h = raf(() => done.end(performance.now()));
  return () => caf?.(h);
}

const typing = (t) =>
  t != null && (t.tagName === "INPUT" || t.tagName === "TEXTAREA" || t.isContentEditable === true);

function onWindowKey(rt, type, cb) {
  const target = rt.options.globalTarget ?? rt.doc;
  const listener = (e) => { if (!typing(e.target)) cb(key(rt, e)); };
  target.addEventListener(type, listener, false);
  return () => target.removeEventListener(type, listener, false);
}

export const onKeyDown = (rt, cb) => onWindowKey(rt, "keydown", cb);
export const onKeyUp = (rt, cb) => onWindowKey(rt, "keyup", cb);

export function focus(rt, el) {
  if (el != null && typeof el.focus === "function") el.focus();
}

export function capturePointer(rt, el, id) {
  if (el == null || typeof el.setPointerCapture !== "function") return;
  try { el.setPointerCapture(id); } catch { /* the pointer is already gone */ }
}

const locObj = (rt) => rt.options.location ?? globalThis.location ?? { pathname: "/", search: "", hash: "" };
const histObj = (rt) => rt.options.history ?? globalThis.history ?? null;
const readLoc = (rt) => {
  const l = locObj(rt);
  return { pathname: String(l.pathname ?? "/"), search: String(l.search ?? ""), hash: String(l.hash ?? "") };
};

export const getLocation = (rt) => readLoc(rt);

export function pushState(rt, url) {
  const h = histObj(rt);
  if (h && typeof h.pushState === "function") h.pushState(null, "", url);
  else if (rt.options.location) {
    const u = new URL(url, "http://shief.local");
    rt.options.location.pathname = u.pathname;
    rt.options.location.search = u.search;
    rt.options.location.hash = u.hash;
  }
}

export function replaceState(rt, url) {
  const h = histObj(rt);
  if (h && typeof h.replaceState === "function") h.replaceState(null, "", url);
  else if (rt.options.location) {
    const u = new URL(url, "http://shief.local");
    rt.options.location.pathname = u.pathname;
    rt.options.location.search = u.search;
    rt.options.location.hash = u.hash;
  }
}

export function onPopState(rt, cb) {
  const target = rt.options.globalTarget ?? globalThis.window ?? rt.doc;
  if (!target || typeof target.addEventListener !== "function") return () => {};
  const listener = () => cb(readLoc(rt));
  target.addEventListener("popstate", listener, false);
  target.addEventListener("hashchange", listener, false);
  return () => {
    target.removeEventListener("popstate", listener, false);
    target.removeEventListener("hashchange", listener, false);
  };
}

const storageObj = (rt) => rt.options.storage ?? globalThis.localStorage ?? null;

export function storageGet(rt, key) {
  const s = storageObj(rt);
  if (!s) return undefined;
  const v = s.getItem(key);
  return v == null ? undefined : String(v);
}

export function storageSet(rt, key, val) {
  const s = storageObj(rt);
  if (s) s.setItem(key, val);
}

export function storageRemove(rt, key) {
  const s = storageObj(rt);
  if (s) s.removeItem(key);
}
