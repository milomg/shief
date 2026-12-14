// The benchmark's five workloads, for any environment of harness.mjs: bench.mjs runs them in Node on the mock DOM,
// bench.html in a browser. A scenario mounts its apps and returns { app (or an array of them), steps, detail? };
// a step is timed (T) or set-up (U), an action, and a check of the DOM after it (run outside the timer, so a
// broken build fails instead of posting a fast time). Every run of a scenario's steps does the same work.
// Apps are mounted by the environment (env.mount): the Shief bundles, or in bench.html?fw=solid1 the Solid
// versions of them; a scenario whose app has no version there returns null, and one of whose two apps has
// none leaves out the steps on it.

import { child, count } from "./harness.mjs";

const T = (name, act, check = () => {}) => ({ name, act, check, timed: true });
const U = (act, check = () => {}) => ({ name: "", act, check, timed: false });
export const expect = (cond, msg) => { if (!cond) throw new Error(msg); };
const num = (el) => Number(el.textContent);

export function scenarios(env) {
  const click = (el) => env.fire(el, "click");

  async function load(wasm, opts = {}) {
    const dom = env.dom();
    const app = await env.mount(wasm, dom.rootEl, {
      document: dom.document, globalTarget: dom.docRoot, ...opts, onPanic: (msg) => expect(false, `WASM panic: ${msg}`),
    });
    if (app === null) return null;
    env.track(app);
    const $ = (id) => dom.document.getElementById(id) ?? expect(false, `no #${id}`);
    return { app, $, all: (sel, el = dom.rootEl) => [...el.querySelectorAll(sel)], press: (id) => click($(id)), ...dom };
  }

  async function table() {
    const t = await load("shief_bench.wasm");
    if (t === null) return null;
    const { app, $, press } = t;
    const tbody = $("tbody"), row = (i) => child(tbody, i), id = (i) => num(row(i).firstChild);
    const link = (i, td) => child(row(i), td).firstChild;
    const rows = (n) => expect(count(tbody) === n && (n === 0 || id(n - 1) - id(0) === n - 1), `${count(tbody)} rows, expected ${n}`);
    let a = 0, b = 0, c = 0;
    return { app, detail: true, steps: [
      U(() => press("clear"), () => rows(0)),
      T("create 1k", () => press("run"), () => { rows(1000); a = id(0); }),
      T("replace 1k", () => press("run"), () => { rows(1000); expect(id(0) === a + 1000, "rows not replaced"); }),
      T("update every 10th", () => press("update"), () =>
        expect(link(10, 1).textContent.endsWith(" !!!") && !link(11, 1).textContent.endsWith(" !!!"), "labels")),
      T("select row", () => click(link(1, 1)), () => { expect(row(1).className === "danger" && row(2).className === "", "selection");
        a = id(1); b = id(998); }),
      T("swap rows", () => press("swaprows"), () => { expect(id(1) === b && id(998) === a, "rows not swapped"); c = id(4); }),
      T("remove row", () => click(link(3, 2)), () => expect(count(tbody) === 999 && id(3) === c, "row not removed")),
      U(() => press("run"), () => rows(1000)),
      T("append 1k", () => press("add"), () => rows(2000)),
      U(() => press("run"), () => rows(1000)),
      T("clear 1k", () => press("clear"), () => rows(0)),
      T("create 10k", () => press("runlots"), () => rows(10000)),
      U(() => press("clear"), () => rows(0)),
    ] };
  }

  async function grid() {
    const s = await load("shief_stress.wasm");
    if (s === null) return null;
    const { app, $, all, press } = s, g = $("g"), ids = () => all("tr", g).map((tr) => num(tr.querySelector("th")));
    // Every cell of every row: its value, whether its <Show> is on, its <Match> arm
    const cells = (rows, width, v, on, arm) => {
      const trs = all("tr", g), tds = all("td", g);
      expect(trs.length === rows && tds.length === rows * width, `${trs.length} rows, ${tds.length} cells, expected ${rows}x${width}`);
      for (const tr of rows === 0 ? [] : [trs[0], trs[rows - 1]]) {
        const td = tr.querySelectorAll("td"), last = td[width - 1], want = num(tr.querySelector("th")) * 100 + width - 1 + v;
        expect(td.length === width && Number(last.getAttribute("data-v")) === want, `cells: ${last.getAttribute("data-v")}, expected ${want}`);
        expect((last.querySelector("b") !== null) === on && num(last.querySelector(arm)) === want, "<Show> or <Match>");
      }
    };
    let before = [];
    return { app, steps: [
      T("create 100x20", () => press("g-create"), () => { cells(100, 20, 0, false, "i"); before = ids(); }),
      T("update all", () => press("g-update"), () => cells(100, 20, 1, false, "i")),
      T("show, next arm", () => press("g-flip"), () => cells(100, 20, 1, true, "u")),
      T("sort by rank", () => press("g-sort"), () => { const rk = all("tr", g).map((tr) => Number(tr.getAttribute("data-rank")));
        expect(rk.every((r, i) => i === 0 || rk[i - 1] <= r) && ids().join() !== before.join(), "not sorted"); }),
      T("insert 10 mid", () => press("g-insert"), () => { before = ids(); expect(before.length === 110 && before[50] === 101 && before[59] === 110, "inserted"); }),
      T("remove every other", () => press("g-remove-odd"), () =>
        expect(ids().join() === before.filter((_, i) => i % 2 === 0).join(), "wrong rows kept")),
      T("narrow to half", () => press("g-narrow"), () => cells(55, 10, 1, true, "u")),
      T("widen back", () => press("g-widen"), () => cells(55, 20, 0, false, "i")),
      T("clear", () => press("g-clear"), () => cells(0, 20, 0)),
    ] };
  }

  async function tree() {
    const s = await load("shief_stress.wasm");
    if (s === null) return null;
    const { app, $, all, press } = s, t = $("t"), nodes = () => all(".tn", t);
    const sel = (id) => { const s = all(".sel", t); expect(s.length === 1 && Number(s[0].getAttribute("data-id")) === id, `selected ${id}`); };
    let first = null;
    const built = () => { const ns = nodes(); expect(ns.length === 1365 && ns[1364].getAttribute("data-depth") === "5", `${ns.length} nodes`); return ns; };
    return { app, steps: [
      T("create 1365", () => press("t-create"), () => { first = built()[0]; }),
      // The root, then each last child down to the last leaf (ids in preorder)
      ...[1, 1025, 1281, 1345, 1361, 1365].map((id) => T(`select ${id}`, () => press("t-select"), () => sel(id))),
      T("rename a leaf", () => press("t-leaf"), () => expect(/^leaf 1365 v\d+$/.test(nodes()[1364].firstChild.textContent), "leaf")),
      T("remount", () => press("t-remount"), () => { const ns = built(); expect(ns[0] !== first, "not remounted"); sel(1365); }),
      T("clear", () => press("t-clear"), () => expect(nodes().length === 0, "not cleared")),
    ] };
  }

  async function interaction() {
    const s = await load("shief_stress.wasm");
    if (s === null) return null;
    const d = s.$("d"), groups = () => s.all(".rg", d), w = await load("shief_whiteboard.wasm"), shapes = () => w.all(".shape");
    const pointer = (el, type, x) => env.fire(el, type, { clientX: x, clientY: x, buttons: type === "pointerup" ? 0 : 1, pointerId: 1 });
    let links = [], gen = 0, at = "";
    return { app: [s.app, w?.app].filter(Boolean), steps: [
      U(() => { s.press("d-clear"); s.press("d-create"); links = s.all(".hit", d); gen = num(groups()[0].querySelector(".gen")); },
        () => expect(groups().length === 20 && links.length === 2000 && groups().every((g) => num(g.querySelector(".hits")) === 0), "groups")),
      // A click on each of the 2000 rows, out of order; every 100th, the parent gives every group something new
      T("2000 row clicks", () => { for (let i = 0; i < 2000; i++) { click(links[(i * 997) % 2000]); if (i % 100 === 99) s.press("d-give"); } },
        () => expect(groups().every((g) => num(g.querySelector(".hits")) === 100 && num(g.querySelector(".gen")) === gen + 20), "clicks not counted")),
      U(() => s.press("d-clear"), () => expect(groups().length === 0, "groups not cleared")),
      // (the whiteboard has no Solid version)
      ...(w === null ? [] : [
        U(() => { w.press("clear"); w.press("add1k"); env.fire(w.body, "keydown", { key: "a", ctrlKey: true });
          at = shapes()[999].getAttribute("transform"); }, () => expect(shapes().length === 1000 && num(w.$("selcount")) === 1000, "shapes")),
        // The whiteboard: grab the selection of 1k shapes, drag it 10 steps, let go
        T("drag 1k shapes", () => { pointer(w.all(".body")[0], "pointerdown", 0);
          for (let x = 10; x <= 100; x += 10) pointer(w.$("canvas"), "pointermove", x);
          pointer(w.$("canvas"), "pointerup", 100); }, () => expect(shapes()[999].getAttribute("transform") !== at && num(w.$("selcount")) === 1000, "shapes not moved")),
        U(() => w.press("clear"), () => expect(shapes().length === 0, "shapes not cleared")),
      ]),
    ] };
  }

  async function effects() {
    // Timers that never fire: the tickers' subscriptions are counted, not run
    const timers = new Set(), s = await load("shief_stress.wasm",
      { setInterval: () => { const t = {}; timers.add(t); return t; }, clearInterval: (t) => timers.delete(t) });
    if (s === null) return null;
    const { app, $, all, press } = s;
    const h = $("h"), got = $("h-got");
    const subs = (n, rows = 500) => expect(timers.size === n && all(".tk", h).length === rows, `${timers.size} timers, expected ${n}`);
    let a = 0;
    return { app, steps: [
      T("create 500", () => press("h-create"), () => subs(0)),
      T("start 500", () => press("h-start"), () => subs(500)),
      T("stop 500", () => press("h-stop"), () => subs(0)),
      T("start 500 again", () => press("h-start"), () => { subs(500); a = num(got); }),
      T("20 bursts of 100 replies", () => { for (let i = 0; i < 20; i++) press("h-burst"); }, () => expect(num(got) === a + 2000, got.textContent)),
      T("dispose 500 running", () => press("h-clear"), () => subs(0, 0)),
    ] };
  }

  return [table, grid, tree, interaction, effects];
}
