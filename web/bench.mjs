// bench.mjs — timing of the keyed-list benchmark and the whiteboard stress on the mock DOM.
// Prints the median and minimum wall time (WASM + mock DOM) and op count of each operation.
//   node web/bench.mjs [iterations=15] [--json out.json]

import { readFile, writeFile } from "node:fs/promises";
import { performance } from "node:perf_hooks";
import { fileURLToPath, pathToFileURL } from "node:url";
import { dirname, resolve } from "node:path";
import { mountShief } from "./shief-host.js";
import { createMockDOM } from "./mock-dom.mjs";

const dist = resolve(dirname(fileURLToPath(import.meta.url)), "../dist");
const args = process.argv.slice(2);
const jsonAt = args.indexOf("--json");
const jsonOut = jsonAt >= 0 ? args[jsonAt + 1] : null;
const iters = Number(args.find((a, i) => /^\d+$/.test(a) && (jsonAt < 0 || i !== jsonAt + 1)) ?? 15);

const click = (el) => el.dispatchEvent({ type: "click", bubbles: true });
const median = (xs) => { const s = [...xs].sort((a, b) => a - b); return s[s.length >> 1]; };

async function load(wasm, manifest) {
  const dom = createMockDOM();
  const m = await import(pathToFileURL(resolve(dist, manifest)).href);
  const app = await mountShief(await readFile(resolve(dist, wasm)), dom.rootEl, m, {
    document: dom.document,
    globalTarget: dom.docRoot,
    onPanic: (msg) => { throw new Error(`WASM panic: ${msg}`); },
  });
  return { app, ...dom };
}

// Times `act` after `setup`, `iters` times; returns median ms and the op count of the last run
function measure(app, setup, act) {
  const times = [];
  let ops = 0;
  for (let i = 0; i < iters + 2; i++) {
    setup();
    const o0 = app.stats.opCount;
    const t0 = performance.now();
    act();
    const dt = performance.now() - t0;
    ops = app.stats.opCount - o0;
    if (i >= 2) times.push(dt); // 2 warm-up runs
  }
  return { ms: median(times), min: Math.min(...times), ops };
}

async function benchApp() {
  const { app, document } = await load("shief_bench.wasm", "bench-manifest.js");
  const $ = (id) => document.getElementById(id);
  const tbody = $("tbody");
  const row = (i) => tbody.childrenArray[i];
  const sel = (tr) => tr.firstChild.nextSibling.firstChild;
  const rem = (tr) => tr.firstChild.nextSibling.nextSibling.firstChild.firstChild;
  const none = () => {};
  const fresh = () => { click($("clear")); click($("run")); };
  return {
    "create 1k": measure(app, () => click($("clear")), () => click($("run"))),
    "replace 1k": measure(app, () => click($("run")), () => click($("run"))),
    "update every 10th": measure(app, fresh, () => click($("update"))),
    "select row": measure(app, () => click(sel(row(3))), () => click(sel(row(7)))),
    "swap rows": measure(app, none, () => click($("swaprows"))),
    "remove row": measure(app, fresh, () => click(rem(row(5)))),
    "create 10k": measure(app, () => click($("clear")), () => click($("runlots"))),
    "append 1k to 1k": measure(app, fresh, () => click($("add"))),
    "clear 1k": measure(app, fresh, () => click($("clear"))),
  };
}

async function whiteboard() {
  const { app, document, body } = await load("shief_whiteboard.wasm", "whiteboard-manifest.js");
  const $ = (sel) => document.querySelector(sel);
  const shapes = () => document.querySelectorAll(".shape");
  const pointer = (el, type, x, y) =>
    el.dispatchEvent({ type, bubbles: true, clientX: x, clientY: y, buttons: type === "pointerup" ? 0 : 1, pointerId: 1 });
  const selectAll = () => body.dispatchEvent({ type: "keydown", bubbles: true, key: "a", ctrlKey: true });
  let x = 0;
  const filled = () => { click($("#clear")); click($("#add5k")); selectAll(); };
  return {
    "wb add 5k": measure(app, () => click($("#clear")), () => click($("#add5k"))),
    "wb drag all 5k": measure(app, () => { filled(); pointer($(".body", shapes()[10]), "pointerdown", 0, 0); x = 0; },
      () => { x += 5; pointer($("#canvas"), "pointermove", x, x); }),
    "wb clear 5k": measure(app, filled, () => click($("#clear"))),
  };
}

const results = { ...(await benchApp()), ...(await whiteboard()) };
console.log(`${iters} runs (ms, WASM + mock DOM): median, min`);
for (const [k, v] of Object.entries(results)) {
  console.log(`  ${k.padEnd(20)} ${v.ms.toFixed(3).padStart(9)} ${v.min.toFixed(3).padStart(9)}  ${String(v.ops).padStart(6)} ops`);
}
if (jsonOut) await writeFile(jsonOut, JSON.stringify(results, null, 2));
