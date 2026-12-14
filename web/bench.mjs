// A few realistic workloads (bench-scenarios.mjs), on the mock DOM; bench.html runs them in a browser. Usage: node web/bench.mjs [runs=21] [--filter text] [--steps]
// [--json out.json] [--compare base.json] [--pin]. A scenario is a sequence of steps; each run of it does the same work.
// Untimed steps set up; each timed step is timed alone, after a collection, and a run's time is their sum. Every
// step ends with a check of the DOM, outside the timer, so a broken build fails (exit 1) instead of posting a fast
// time. Reported: median and min ms of a run, the least of it spent in the WASM itself (the rest is the host and
// the mock DOM, which is most of a step that makes many nodes), its ops and flushes (deterministic). The table's steps are
// js-framework-benchmark's operations, timed alone as there and listed one by one (--steps lists every scenario's).
// --compare flags any increase in ops or flushes (exit 2) and shows times and sizes as deltas and ratios.
// What each step takes is also pinned, in bench-counts.json: a run whose ops or flushes differ from it fails
// (exit 1), so a change in what the library asks of the DOM is seen and, if meant, kept with --pin.

import { readFile, writeFile, readdir } from "node:fs/promises";
import { gzipSync } from "node:zlib";
import { performance } from "node:perf_hooks";
import { setFlagsFromString } from "node:v8";
import { runInNewContext } from "node:vm";
import { fileURLToPath } from "node:url";
import { dirname, resolve, join } from "node:path";
import { mockEnv, installWasmClock, clock } from "./harness.mjs";
import { scenarios as workloads, expect } from "./bench-scenarios.mjs";

const dist = process.env.SHIEF_DIST ?? resolve(dirname(fileURLToPath(import.meta.url)), "../dist");
const args = process.argv.slice(2);
const flag = (name) => { const i = args.indexOf(name); return i >= 0 ? args[i + 1] : null; };
const jsonOut = flag("--json"), compareWith = flag("--compare"), filter = flag("--filter"), allSteps = args.includes("--steps");
const countsFile = fileURLToPath(new URL("./bench-counts.json", import.meta.url)), pin = args.includes("--pin");
const pinned = JSON.parse(await readFile(countsFile, "utf8").catch(() => "{}")), unpinned = [];
const iters = Number(args.find((a, i) => /^\d+$/.test(a) && !args[i - 1]?.startsWith("--")) ?? 21);
const WARMUP = 3, gc = (setFlagsFromString("--expose-gc"), globalThis.gc ?? runInNewContext("gc"));
const median = (xs) => [...xs].sort((a, b) => a - b)[xs.length >> 1];

// The scenarios (bench-scenarios.mjs) on the mock DOM, with the time in the WASM measured around its calls
installWasmClock(() => performance.now());
const env = mockEnv({ wasm: (f) => readFile(resolve(dist, f)) });

function measure({ app, steps }) {
  const apps = [app].flat(), count = () => apps.reduce(([o, f], a) => [o + a.stats.opCount, f + a.stats.flushes], [0, 0]);
  const per = {}, runs = [], wasm = [];
  for (let i = 0; i < WARMUP + iters; i++) {
    let sum = 0, inWasm = 0;
    for (const s of steps) {
      if (s.timed) gc();
      const [o0, f0] = count(), w0 = clock.wasm, t0 = performance.now();
      s.act();
      const dt = performance.now() - t0, dw = clock.wasm - w0, [o1, f1] = count(), ops = o1 - o0, flushes = f1 - f0;
      s.check();
      if (!s.timed) continue;
      // The last warm-up run sets each step's ops and flushes (the first also sends templates); later runs match
      const p = (per[s.name] ??= { times: [], wasm: [] });
      if (i === WARMUP - 1) Object.assign(p, { ops, flushes });
      expect(i < WARMUP || (p.ops === ops && p.flushes === flushes), `${s.name}: ${ops} ops, ${flushes} flushes, before ${p.ops}, ${p.flushes}`);
      if (i >= WARMUP) { p.times.push(dt); p.wasm.push(dw); sum += dt; inWasm += dw; }
    }
    if (i >= WARMUP) { runs.push(sum); wasm.push(inWasm); }
  }
  const stat = ({ times, wasm, ops, flushes }) => ({ ms: median(times), min: Math.min(...times), wasm: Math.min(...wasm), ops, flushes });
  const ps = Object.values(per), total = (k) => ps.reduce((n, p) => n + p[k], 0);
  return { ...stat({ times: runs, wasm, ops: total("ops"), flushes: total("flushes") }),
    steps: Object.fromEntries(Object.entries(per).map(([name, p]) => [name, stat(p)])) };
}

const base = compareWith ? JSON.parse(await readFile(compareWith, "utf8")) : null;
const ratio = (c, o) => (o === 0 ? "" : ` ${(c / o).toFixed(2)}x`), delta = (c, o, d = 3) => `${c >= o ? "+" : ""}${(c - o).toFixed(d)}`;
const kb = (b) => `${(b / 1024).toFixed(1)} KB`, w = base ? 24 : 9;
const scenarios = {};
let failed = false, regressions = 0;
// One line of numbers, against the baseline's; true if ops or flushes went up
const line = (name, r, old) => {
  const cnt = (k) => (old === undefined || old[k] === r[k] ? String(r[k]) : `${old[k]}→${r[k]}`);
  const t = (k) => (old?.[k] === undefined ? r[k].toFixed(3) : `${r[k].toFixed(3)} ${delta(r[k], old[k])}${ratio(r[k], old[k])}`);
  const up = old !== undefined && (r.ops > old.ops || r.flushes > old.flushes);
  console.log(`  ${name.padEnd(26)} ${t("ms").padStart(w)} ${t("min").padStart(w)} ${t("wasm").padStart(w)} ${cnt("ops").padStart(11)} ${cnt("flushes").padStart(9)}${up ? "  MORE" : ""}`);
  return up;
};
console.log(`${iters} runs (+${WARMUP} warm-up), WASM + mock DOM; ms a run${base ? `; against ${compareWith} (${base.meta?.date ?? "?"})` : ""}`);
console.log(`  ${"scenario".padEnd(26)} ${"median".padStart(w)} ${"min".padStart(w)} ${"in wasm".padStart(w)} ${"ops".padStart(11)} ${"flushes".padStart(9)}`);
for (const scenario of workloads(env)) {
  if (filter !== null && !scenario.name.includes(filter)) continue;
  try {
    const sc = await scenario(), r = (scenarios[scenario.name] = measure(sc)), old = base?.scenarios?.[scenario.name];
    let up = line(scenario.name, r, old);
    // A step with more ops or flushes is listed even where the scenario's steps are not
    for (const [step, sr] of Object.entries(r.steps)) {
      const o = old?.steps?.[step], more = o !== undefined && (sr.ops > o.ops || sr.flushes > o.flushes);
      if (sc.detail || allSteps || more) line(`  ${step}`, sr, o);
      up ||= more;
    }
    if (up) regressions++;
    // Each step's [ops, flushes], exactly as pinned
    const now = Object.fromEntries(Object.entries(r.steps).map(([step, sr]) => [step, [sr.ops, sr.flushes]]));
    for (const step of new Set([...Object.keys(now), ...Object.keys(pinned[scenario.name] ?? {})])) {
      const was = pinned[scenario.name]?.[step]?.join("/") ?? "none", is = now[step]?.join("/") ?? "none";
      if (was !== is) unpinned.push(`${scenario.name}, ${step}: ${is} ops/flushes, pinned ${was}`);
    }
    pinned[scenario.name] = now;
  } catch (err) { console.error(`  FAIL ${scenario.name}: ${err.message}`); failed = true; }
}
const all = {};
for (const f of (await readdir(dist)).filter((f) => f.endsWith(".wasm")).sort()) {
  const bytes = await readFile(join(dist, f));
  all[f] = { raw: bytes.byteLength, gzip: gzipSync(bytes, { level: 9 }).byteLength };
}
const list = Object.entries(all).sort((a, b) => a[1].gzip - b[1].gzip), sum = (k) => list.reduce((n, [, v]) => n + v[k], 0);
const sizes = { total: { raw: sum("raw"), gzip: sum("gzip") }, smallest: list[0][0], largest: list.at(-1)[0], all };
const size = (label, v, o) => console.log(`  ${label.padEnd(36)} ${kb(v.gzip).padStart(9)} gzip ${kb(v.raw).padStart(9)} raw` +
  (o ? `   ${delta(v.gzip, o.gzip, 0)}${ratio(v.gzip, o.gzip)} gzip, ${delta(v.raw, o.raw, 0)}${ratio(v.raw, o.raw)} raw (bytes)` : ""));
console.log("sizes");
size(`total of ${list.length} bundles`, sizes.total, base?.sizes?.total);
for (const k of ["smallest", "largest"]) size(`${k}: ${sizes[k]}`, all[sizes[k]], base?.sizes?.all?.[sizes[k]]);
if (jsonOut) await writeFile(jsonOut, JSON.stringify({ meta: { iters, node: process.version, date: new Date().toISOString(), filter }, scenarios, sizes }, null, 2) + "\n");
if (base) console.log(regressions === 0 ? "no increase in ops or flushes" : `${regressions} scenario(s) with more ops or flushes`);
if (regressions > 0 && !failed) process.exitCode = 2;
if (pin && !failed) await writeFile(countsFile, JSON.stringify(pinned, null, 1).replace(/\[\s+(\d+),\s+(\d+)\s+\]/g, "[$1, $2]") + "\n");
else if (unpinned.length > 0) { console.error(`FAILED: counts differ from bench-counts.json (--pin keeps the new ones)\n  ${unpinned.join("\n  ")}`); process.exitCode = 1; }
if (failed) { console.error("FAILED: a scenario's check or load failed"); process.exitCode = 1; }
