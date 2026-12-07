// The JS side of Shief/Std.lean: decoders for the standard events and the standard host
// functions. Decoders are called as (rt, event, element) and return the payload; host
// functions as (rt, ...args). See web/shief-host.js for `rt`.

const modsOf = (e) =>
  (e.shiftKey ? 1 : 0) | (e.ctrlKey ? 2 : 0) | (e.altKey ? 4 : 0) | (e.metaKey ? 8 : 0);

const rectOf = (el) =>
  typeof el.getBoundingClientRect === "function" ? el.getBoundingClientRect() : null;

// ---- Event decoders ---------------------------------------------------------------------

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
  // Line and page deltas in pixels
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

// Coalescing (several events in one frame dispatch once)
export const latest = (prev, next) => next;
export const sumWheel = (prev, next) => {
  next.dx += prev.dx;
  next.dy += prev.dy;
  return next;
};

// ---- Host functions ---------------------------------------------------------------------

export function fetch(rt, req, done) {
  const f = rt.options.fetch ?? ((url, init) => globalThis.fetch(url, init));
  const ctrl = typeof AbortController === "function" ? new AbortController() : null;
  const init = { method: req.method, signal: ctrl?.signal };
  if (req.method !== "GET" && req.method !== "HEAD") init.body = req.body;
  if (req.contentType !== "") init.headers = { "Content-Type": req.contentType };
  Promise.resolve()
    .then(() => f(req.url, init))
    .then(async (r) => done.end({ status: r.status, body: await r.text() }))
    .catch((err) => {
      if (err?.name === "AbortError") return;
      done.end({ status: 0, body: String(err?.message ?? err) });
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
