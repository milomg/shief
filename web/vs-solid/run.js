// Times the js-framework-benchmark operations on whichever table app is on the page (they share ids and row
// markup). An operation is one click; `settle` applies the updates of a framework that applies them later. Two
// times each: the script alone, and with the layout the change causes (forced; painting is not timed).
// The browser lays out every other large creation about 12% slower, whatever made the rows, so the median is
// over an even number of runs and takes the middle two: an odd number would report one phase or the other.
const WARMUP = 4, SPIN = 4;
const median = (xs) => { const s = [...xs].sort((a, b) => a - b), h = s.length >> 1; return s.length % 2 ? s[h] : (s[h - 1] + s[h]) / 2; };

export async function bench(iters = 16, settle = () => {}) {
  const $ = (id) => document.getElementById(id), tbody = document.getElementById("tbody");
  const row = (i) => tbody.children[i], id = (i) => Number(row(i).firstElementChild.textContent);
  const link = (i, td) => row(i).children[td].firstElementChild;
  const press = (name) => { $(name).click(); settle(); };
  const fresh = () => { press("clear"); press("run"); };
  const expect = (cond, msg) => { if (!cond) throw new Error(msg); };
  const rows = (n) => expect(tbody.children.length === n, `${tbody.children.length} rows, expected ${n}`);
  let a = 0, b = 0;
  // [name, set-up, what to click, check]
  const ops = [
    ["create 1k", () => press("clear"), () => $("run"), () => rows(1000)],
    ["replace 1k", fresh, () => $("run"), () => rows(1000)],
    ["update every 10th", fresh, () => $("update"), () => expect(link(10, 1).textContent.endsWith(" !!!") && !link(11, 1).textContent.endsWith(" !!!"), "labels")],
    ["select row", fresh, () => link(1, 1), () => expect(row(1).className === "danger" && row(2).className === "", "selection")],
    ["swap rows", () => { fresh(); a = id(1); b = id(998); }, () => $("swaprows"), () => expect(id(1) === b && id(998) === a, "rows not swapped")],
    ["remove row", () => { fresh(); a = id(4); }, () => link(3, 2), () => { rows(999); expect(id(3) === a, "row not removed"); }],
    ["append 1k", fresh, () => $("add"), () => rows(2000)],
    ["clear 1k", fresh, () => $("clear"), () => rows(0)],
    ["create 10k", () => press("clear"), () => $("runlots"), () => rows(10000)],
  ];
  const out = {};
  for (const [name, setup, target, check] of ops) {
    const script = [], layout = [];
    for (let i = 0; i < WARMUP + iters; i++) {
      setup();
      void document.body.offsetHeight;
      await new Promise((r) => setTimeout(r, 0));
      // A core that has just woken runs a click up to twice as slow, so it is spun back up before the click
      for (const until = performance.now() + SPIN; performance.now() < until;);
      const el = target(), t0 = performance.now();
      el.click();
      settle();
      const t1 = performance.now();
      void document.body.offsetHeight;
      const t2 = performance.now();
      check();
      if (i >= WARMUP) { script.push(t1 - t0); layout.push(t2 - t0); }
    }
    out[name] = { script: median(script), scriptMin: Math.min(...script), layout: median(layout), layoutMin: Math.min(...layout) };
  }
  press("clear");
  return out;
}

// Where the script time of `rounds` create-and-clear rounds goes: [function:line, samples], most sampled first,
// by the page's own sampling profiler (serve.mjs allows it). DOM methods are listed under their own names.
export async function profile(rounds = 2000, settle = () => {}, top = 20) {
  const $ = (id) => document.getElementById(id), p = new Profiler({ sampleInterval: 1, maxBufferSize: 100000 });
  for (let i = 0; i < rounds; i++) {
    $("run").click(); settle(); $("clear").click(); settle();
    if (i % 50 === 49) await new Promise((r) => setTimeout(r, 0));
  }
  const trace = await p.stop(), self = new Map();
  for (const s of trace.samples) {
    const f = s.stackId === undefined ? null : trace.frames[trace.stacks[s.stackId].frameId];
    const name = f === null ? "(none)" : `${f.name || "(anonymous)"}:${f.line ?? ""}`;
    self.set(name, (self.get(name) ?? 0) + 1);
  }
  return [...self].sort((a, b) => b[1] - a[1]).slice(0, top);
}
