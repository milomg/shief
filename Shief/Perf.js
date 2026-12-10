// The one thing Lean can't observe: when the app's own listeners are done with an event. The
// capture listener on the root runs before the app's delegated listeners and the bubble listener
// after them (it was added later, at mount). A microtask would run too early: the browser drains
// microtasks between listeners.
export function onInteraction(rt, cb) {
  const root = rt.nodes[0];
  let s = null;
  const begin = (e) => {
    s = { e, start: performance.now(), flushes: rt.stats.flushes, ops: rt.stats.opCount };
  };
  const end = (e) => {
    if (s === null || s.e !== e) return;
    const { start, flushes, ops } = s;
    s = null;
    const done = performance.now();
    const t = e.target?.closest?.("button, a, input, select, textarea");
    const target = t?.id || t?.textContent?.trim().slice(0, 18) || "";
    cb({ type: e.type, target, start, done, flushes: rt.stats.flushes - flushes, ops: rt.stats.opCount - ops });
  };
  const types = ["click", "input", "change"];
  for (const type of types) {
    root.addEventListener(type, begin, true);
    root.addEventListener(type, end, false);
  }
  return () => {
    for (const type of types) {
      root.removeEventListener(type, begin, true);
      root.removeEventListener(type, end, false);
    }
  };
}
