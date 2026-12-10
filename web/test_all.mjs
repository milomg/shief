import { readFile, access } from "node:fs/promises";
import { gzipSync } from "node:zlib";
import { performance } from "node:perf_hooks";
import { fileURLToPath, pathToFileURL } from "node:url";
import { dirname, resolve } from "node:path";
import { mountShief } from "./shief-host.js";
import { createMockDOM } from "./mock-dom.mjs";

const __dirname = dirname(fileURLToPath(import.meta.url));
const DIST_DIR = resolve(__dirname, "../dist");
const BENCH_WASM_PATH = resolve(DIST_DIR, "shief_bench.wasm");
const BENCH_MANIFEST_PATH = resolve(DIST_DIR, "bench-manifest.js");
const TODO_WASM_PATH = resolve(DIST_DIR, "shief_todo.wasm");
const TODO_MANIFEST_PATH = resolve(DIST_DIR, "todo-manifest.js");
const DASH_WASM_PATH = resolve(DIST_DIR, "shief_dashboard.wasm");
const DASH_MANIFEST_PATH = resolve(DIST_DIR, "dashboard-manifest.js");
const WB_WASM_PATH = resolve(DIST_DIR, "shief_whiteboard.wasm");
const WB_MANIFEST_PATH = resolve(DIST_DIR, "whiteboard-manifest.js");
const PG_WASM_PATH = resolve(DIST_DIR, "shief_playground.wasm");
const PG_MANIFEST_PATH = resolve(DIST_DIR, "Examples.Playground-manifest.js");
const IO_WASM_PATH = resolve(DIST_DIR, "shief_interop.wasm");
const IO_MANIFEST_PATH = resolve(DIST_DIR, "interop-manifest.js");
const NEST_WASM_PATH = resolve(DIST_DIR, "shief_nested.wasm");
const NEST_MANIFEST_PATH = resolve(DIST_DIR, "nested-manifest.js");
const TREE_WASM_PATH = resolve(DIST_DIR, "shief_tree.wasm");
const TREE_MANIFEST_PATH = resolve(DIST_DIR, "tree-manifest.js");
const WIDE_WASM_PATH = resolve(DIST_DIR, "shief_wide.wasm");
const WIDE_MANIFEST_PATH = resolve(DIST_DIR, "wide-manifest.js");
const CAT_WASM_PATH = resolve(DIST_DIR, "shief_catalog.wasm");
const CAT_MANIFEST_PATH = resolve(DIST_DIR, "catalog-manifest.js");
const FULL_WASM_PATH = resolve(DIST_DIR, "shief_fullapp.wasm");
const FULL_MANIFEST_PATH = resolve(DIST_DIR, "fullapp-manifest.js");
const OLD_HANDWRITTEN_MANIFEST = resolve(__dirname, "shief-manifest.js");

function assert(cond, msg) {
  if (!cond) throw new Error(`Assertion failed: ${msg}`);
}

function click(el) {
  el.dispatchEvent({ type: "click", bubbles: true });
}

function typeInput(el, value) {
  el._value = value;
  el.dispatchEvent({ type: "input", bubbles: true });
}

function toggleCheckbox(el, checked) {
  el._checked = Boolean(checked);
  el.dispatchEvent({ type: "change", bubbles: true });
}

function isElementVisible(el) {
  if (!el || !el.isConnected) return false;
  if (el.hidden) return false;
  if (el.style.getPropertyValue("display") === "none") return false;
  if (el.classList.contains("hidden") || el.classList.contains("shief-hidden")) return false;
  return true;
}

function getBenchRowParts(tr) {
  const tdId = tr.firstChild;
  const idText = tdId.firstChild;
  const tdLbl = tdId.nextSibling;
  const aSelect = tdLbl.firstChild;
  const lblText = aSelect.firstChild;
  const tdRem = tdLbl.nextSibling;
  const aRemove = tdRem.firstChild;
  const spanRemove = aRemove.firstChild;
  return { tdId, idText, tdLbl, aSelect, lblText, aRemove, spanRemove };
}

function formatSize(bytes) {
  const gz = gzipSync(bytes, { level: 9 }).byteLength;
  return `${bytes.byteLength} B (${(bytes.byteLength / 1024).toFixed(2)} KB raw, ${gz} B / ${(gz / 1024).toFixed(2)} KB gzip)`;
}

function makeSuiteRunner(results, getApp, domStats, resetDomStats) {
  return async (suite, name, fn) => {
    resetDomStats();
    const app0 = getApp();
    const flushesBefore = app0 ? app0.stats.flushes : 0;
    const opsBefore = app0 ? app0.stats.opCount : 0;
    const t0 = performance.now();
    try {
      const detail = await fn();
      const ms = performance.now() - t0;
      const app1 = getApp();
      const flushes = app1 ? app1.stats.flushes - flushesBefore : 0;
      const ops = app1 ? app1.stats.opCount - opsBefore : 0;
      results.push({
        suite,
        name,
        pass: true,
        ms,
        flushes,
        ops,
        dom: { ...domStats },
        detail: detail || "",
      });
    } catch (err) {
      const ms = performance.now() - t0;
      results.push({
        suite,
        name,
        pass: false,
        ms,
        flushes: 0,
        ops: 0,
        dom: { ...domStats },
        detail: err.message,
      });
    }
  };
}

async function runArtifactChecks(results) {
  const dummyStats = {};
  const runCase = makeSuiteRunner(results, () => null, dummyStats, () => {});

  await runCase("Artifacts", "No hand-written web/shief-manifest.js", async () => {
    let exists = true;
    try {
      await access(OLD_HANDWRITTEN_MANIFEST);
    } catch {
      exists = false;
    }
    assert(!exists, "obsolete hand-written web/shief-manifest.js must be deleted");
    return "deleted (zero hand-written manifests)";
  });

  await runCase("Artifacts", "Compiler-generated manifest headers", async () => {
    const benchSrc = await readFile(BENCH_MANIFEST_PATH, "utf8");
    const todoSrc = await readFile(TODO_MANIFEST_PATH, "utf8");
    const benchFirst = benchSrc.split(/\r?\n/, 1)[0];
    const todoFirst = todoSrc.split(/\r?\n/, 1)[0];
    const expectedPrefix = "// Generated by the Shief compiler";
    assert(benchFirst.startsWith(expectedPrefix), `dist/bench-manifest.js missing compiler header: "${benchFirst}"`);
    assert(todoFirst.startsWith(expectedPrefix), `dist/todo-manifest.js missing compiler header: "${todoFirst}"`);
    return `bench (${benchSrc.length} B) + todo (${todoSrc.length} B) verified`;
  });
}

async function runBenchmarkAppTests(results) {
  const wasmBytes = await readFile(BENCH_WASM_PATH);
  const manifest = await import(pathToFileURL(BENCH_MANIFEST_PATH).href);
  const { document, rootEl, domStats, resetDomStats } = createMockDOM();
  const panics = [];
  let app = null;
  let shellHandleCount = 0;

  const runCase = makeSuiteRunner(results, () => app, domStats, resetDomStats);

  await runCase("BenchApp", "1. init (mount shell)", async () => {
    app = await mountShief(wasmBytes, rootEl, manifest, {
      document,
      onPanic: (msg) => {
        panics.push(msg);
        throw new Error(`WASM panic: ${msg}`);
      },
    });
    for (const id of ["run", "runlots", "add", "update", "clear", "swaprows", "tbody"]) {
      const el = document.getElementById(id);
      assert(el !== null, `missing #${id}`);
      assert(el.isConnected, `#${id} should be connected`);
    }
    shellHandleCount = app.nodes.length;
    assert(app.stats.flushes === 1, `expected 1 flush, got ${app.stats.flushes}`);
    assert(document.getElementById("tbody").childCount === 0, "tbody should start empty");
    return `shell mounted (${shellHandleCount - 1} handles), ${formatSize(wasmBytes)}`;
  });

  if (!app) return { wasmBytes };

  const btnRun = document.getElementById("run");
  const btnRunLots = document.getElementById("runlots");
  const btnAdd = document.getElementById("add");
  const btnUpdate = document.getElementById("update");
  const btnClear = document.getElementById("clear");
  const btnSwap = document.getElementById("swaprows");
  const tbody = document.getElementById("tbody");

  let rowStride = 0;
  await runCase("BenchApp", "2. run1k (create 1,000 rows)", async () => {
    const f0 = app.stats.flushes;
    click(btnRun);
    assert(app.stats.flushes - f0 === 1, `expected 1 flush, got ${app.stats.flushes - f0}`);
    assert(tbody.childCount === 1000, `expected 1000 rows, got ${tbody.childCount}`);
    const rows = tbody.childrenArray;
    for (let i = 0; i < 1000; i++) {
      const { idText, lblText } = getBenchRowParts(rows[i]);
      assert(idText.data === String(i + 1), `row ${i} id=${idText.data}, expected ${i + 1}`);
      assert(lblText.data.length > 0 && lblText.data.includes(" "), `row ${i} bad label "${lblText.data}"`);
    }
    let liveRowHandles = 0;
    for (let i = shellHandleCount; i < app.nodes.length; i++) {
      if (app.nodes[i] !== null && app.nodes[i] !== undefined) liveRowHandles++;
    }
    rowStride = liveRowHandles / 1000;
    assert(Number.isInteger(rowStride) && rowStride >= 3, `unexpected row stride ${rowStride}`);
    return `1,000 rows (stride=${rowStride}), cloneNode=${domStats.cloneNode}, append=${domStats.appendChild}`;
  });

  await runCase("BenchApp", "3. updateEvery10th (x16)", async () => {
    const rows = tbody.childrenArray;
    const origLabels = rows.map((tr) => getBenchRowParts(tr).lblText.data);
    const f0 = app.stats.flushes;
    for (let round = 0; round < 16; round++) {
      click(btnUpdate);
    }
    assert(app.stats.flushes - f0 === 16, `expected 16 flushes, got ${app.stats.flushes - f0}`);
    const suffix16 = " !!!".repeat(16);
    for (let i = 0; i < 1000; i++) {
      const lbl = getBenchRowParts(rows[i]).lblText.data;
      if (i % 10 === 0) {
        assert(lbl === origLabels[i] + suffix16, `row ${i} label mismatch: "${lbl}"`);
      } else {
        assert(lbl === origLabels[i], `row ${i} should be untouched: "${lbl}"`);
      }
    }
    return `100 rows x 16 updates, 900 untouched`;
  });

  await runCase("BenchApp", "4. selectSlot (O(1) 2-op move)", async () => {
    const rows = tbody.childrenArray;
    click(getBenchRowParts(rows[5]).aSelect);
    let dangerCount = 0;
    for (let i = 0; i < 1000; i++) {
      if (rows[i].classList.contains("danger")) dangerCount++;
    }
    assert(dangerCount === 1 && rows[5].classList.contains("danger"), "row 5 should be sole danger row");

    const f0 = app.stats.flushes;
    const ops0 = app.stats.opCount;
    click(getBenchRowParts(rows[42]).aSelect);
    assert(app.stats.flushes - f0 === 1, "expected 1 flush for selection switch");
    assert(app.stats.opCount - ops0 === 2, `expected 2 ops for selection switch, got ${app.stats.opCount - ops0}`);
    assert(!rows[5].classList.contains("danger"), "row 5 danger class should be cleared");
    assert(rows[42].classList.contains("danger"), "row 42 should have danger class");
    dangerCount = 0;
    for (let i = 0; i < 1000; i++) {
      if (rows[i].classList.contains("danger")) dangerCount++;
    }
    assert(dangerCount === 1, `expected exactly 1 danger row, got ${dangerCount}`);
    return `2 ops (clear #5, set #42)`;
  });

  await runCase("BenchApp", "5. swapRows (1, 998 keyed)", async () => {
    const before = tbody.childrenArray;
    const tr1 = before[1];
    const tr998 = before[998];
    const ops0 = app.stats.opCount;
    click(btnSwap);
    assert(app.stats.opCount - ops0 === 2, `expected 2 move ops, got ${app.stats.opCount - ops0}`);
    const after = tbody.childrenArray;
    assert(after[1] === tr998, "rows[1] must be exact DOM object from [998]");
    assert(after[998] === tr1, "rows[998] must be exact DOM object from [1]");
    assert(after[0] === before[0] && after[2] === before[2] && after[999] === before[999], "neighbors untouched");
    click(btnSwap);
    const restored = tbody.childrenArray;
    assert(restored[1] === tr1 && restored[998] === tr998, "second swap should restore exact nodes");
    return `isKeyed=true (2 move ops)`;
  });

  await runCase("BenchApp", "6. removeRow + stale guard", async () => {
    const before = tbody.childrenArray;
    const targetTr = before[10];
    const { aRemove, spanRemove } = getBenchRowParts(targetTr);
    const removeHandlerTag = aRemove.__h0;
    const staleSlot = aRemove.__s;
    const expectedRemaining = before.filter((_, idx) => idx !== 10);

    click(spanRemove);
    assert(tbody.childCount === 999, `expected 999 rows, got ${tbody.childCount}`);
    assert(!targetTr.isConnected, "removed <tr> must be disconnected");

    const after = tbody.childrenArray;
    for (let i = 0; i < 999; i++) {
      assert(after[i] === expectedRemaining[i], `row ${i} DOM reference mismatch after remove`);
    }

    const flushesBeforeStale = app.stats.flushes;
    click(aRemove);
    assert(app.stats.flushes === flushesBeforeStale, "detached click should be blocked by isConnected");
    assert(tbody.childCount === 999, "row count unchanged after detached click");

    app.wasm.shief_dispatch_event(removeHandlerTag, staleSlot, 0);
    assert(tbody.childCount === 999, "row count unchanged after stale WASM remove");
    return `999 rows preserved, stale click & tombstone verified`;
  });

  await runCase("BenchApp", "7. append1k (1001..2000)", async () => {
    const before = tbody.childrenArray;
    const f0 = app.stats.flushes;
    click(btnAdd);
    assert(app.stats.flushes - f0 === 1, `expected 1 flush, got ${app.stats.flushes - f0}`);
    assert(tbody.childCount === 1999, `expected 1999 rows, got ${tbody.childCount}`);
    const after = tbody.childrenArray;
    for (let i = 0; i < 999; i++) {
      assert(after[i] === before[i], `existing row ${i} DOM node must be preserved on append`);
    }
    for (let i = 0; i < 1000; i++) {
      const id = getBenchRowParts(after[999 + i]).idText.data;
      assert(id === String(1001 + i), `appended row ${i} id=${id}, expected ${1001 + i}`);
    }
    return `1,999 total rows (999 preserved + 1,000 appended)`;
  });

  await runCase("BenchApp", "8. replace1k (2001..3000 + free)", async () => {
    const prevNodesLen = app.nodes.length;
    const f0 = app.stats.flushes;
    click(btnRun);
    assert(app.stats.flushes - f0 === 1, `expected 1 flush, got ${app.stats.flushes - f0}`);
    assert(tbody.childCount === 1000, `expected 1000 rows, got ${tbody.childCount}`);
    const rows = tbody.childrenArray;
    assert(getBenchRowParts(rows[0]).idText.data === "2001", "first replaced row should be 2001");
    assert(getBenchRowParts(rows[999]).idText.data === "3000", "last replaced row should be 3000");

    let nonNull = 0;
    let leaked = 0;
    for (let i = shellHandleCount; i < Math.max(prevNodesLen, app.nodes.length); i++) {
      const h = app.nodes[i];
      if (h !== null && h !== undefined) {
        nonNull++;
        if (!h.isConnected) leaked++;
      }
    }
    assert(nonNull === 1000 * rowStride, `expected ${1000 * rowStride} live handles, found ${nonNull}`);
    assert(leaked === 0, `expected 0 leaked disconnected handles, found ${leaked}`);
    return `1,000 rows (2001..3000), ${nonNull} live handles, 0 leaked`;
  });

  await runCase("BenchApp", "9. create10k (1 flush, pow2)", async () => {
    const f0 = app.stats.flushes;
    const dec0 = app.stats.batchTextDecodes;
    click(btnRunLots);
    assert(app.stats.flushes - f0 === 1, `expected 1 flush for 10k rows, got ${app.stats.flushes - f0}`);
    assert(app.stats.batchTextDecodes - dec0 === 1, `expected 1 bulk TextDecoder call, got ${app.stats.batchTextDecodes - dec0}`);
    assert(tbody.childCount === 10000, `expected 10000 rows, got ${tbody.childCount}`);
    assert(domStats.cloneNode <= 200, `expected ~157 chunk cloneNode calls, got ${domStats.cloneNode}`);
    assert(domStats.appendChild <= 200, `expected ~157 chunk appendChild calls, got ${domStats.appendChild}`);

    const firstRow = tbody.firstChild;
    const lastRow = tbody.lastChild;
    assert(getBenchRowParts(firstRow).idText.data === "3001", `first 10k row id=${getBenchRowParts(firstRow).idText.data}`);
    assert(getBenchRowParts(lastRow).idText.data === "13000", `last 10k row id=${getBenchRowParts(lastRow).idText.data}`);
    return `10k rows in 1 flush, cloneNode=${domStats.cloneNode}, append=${domStats.appendChild}, 1 TextDecode`;
  });

  await runCase("BenchApp", "10. clear + 0-leak stress", async () => {
    const f0 = app.stats.flushes;
    click(btnClear);
    assert(app.stats.flushes - f0 === 1, `expected 1 flush, got ${app.stats.flushes - f0}`);
    assert(tbody.childCount === 0, `expected 0 rows, got ${tbody.childCount}`);
    let nonNull = 0;
    for (let i = shellHandleCount; i < app.nodes.length; i++) {
      if (app.nodes[i] !== null && app.nodes[i] !== undefined) nonNull++;
    }
    assert(nonNull === 0, `expected all row nodes[] handles nulled, found ${nonNull}`);

    const memBefore = app.memory.buffer.byteLength;
    for (let round = 0; round < 10; round++) {
      click(btnRun);
      for (let k = 0; k < 10; k++) {
        click(getBenchRowParts(tbody.firstChild).aRemove);
      }
      click(btnAdd);
      assert(tbody.childCount === 1990, `stress round ${round}: expected 1990 rows, got ${tbody.childCount}`);
      click(btnClear);
      assert(tbody.childCount === 0, `stress round ${round}: expected 0 rows after clear`);
    }
    const memAfter = app.memory.buffer.byteLength;
    let leakedAfterStress = 0;
    for (let i = shellHandleCount; i < app.nodes.length; i++) {
      if (app.nodes[i] !== null && app.nodes[i] !== undefined) leakedAfterStress++;
    }
    assert(leakedAfterStress === 0, `0-leak stress failed: ${leakedAfterStress} handles left`);
    assert(panics.length === 0, `unexpected WASM panics: ${panics.join("; ")}`);
    app.destroy();
    return `0 handles left after 10x stress (WASM mem ${(memBefore / 1024).toFixed(0)}→${(memAfter / 1024).toFixed(0)} KB)`;
  });

  return { wasmBytes };
}

async function runCounterTodoAppTests(results) {
  const wasmBytes = await readFile(TODO_WASM_PATH);
  const manifest = await import(pathToFileURL(TODO_MANIFEST_PATH).href);
  const { document, rootEl, domStats, resetDomStats } = createMockDOM();
  const panics = [];
  let app = null;

  const runCase = makeSuiteRunner(results, () => app, domStats, resetDomStats);

  await runCase("TodoApp", "1. init (count=0, doubled=0, Show)", async () => {
    app = await mountShief(wasmBytes, rootEl, manifest, {
      document,
      onPanic: (msg) => {
        panics.push(msg);
        throw new Error(`WASM panic: ${msg}`);
      },
    });
    const countEl = document.getElementById("count");
    const doubledEl = document.getElementById("doubled");
    const badgeEl = document.getElementById("even-badge");
    const incBtn = document.getElementById("inc");
    const decBtn = document.getElementById("dec");
    const inputEl = document.getElementById("todo-input");
    const addBtn = document.getElementById("add-todo");
    const listEl = document.getElementById("todo-list");

    for (const [name, el] of [
      ["#count", countEl],
      ["#doubled", doubledEl],
      ["#even-badge", badgeEl],
      ["#inc", incBtn],
      ["#dec", decBtn],
      ["#todo-input", inputEl],
      ["#add-todo", addBtn],
      ["#todo-list", listEl],
    ]) {
      assert(el !== null && el.isConnected, `missing connected ${name}`);
    }
    assert(countEl.textContent.trim() === "0", `initial #count="${countEl.textContent}", expected "0"`);
    assert(doubledEl.textContent.trim() === "0", `initial #doubled="${doubledEl.textContent}", expected "0"`);
    assert(isElementVisible(badgeEl), "initial <Show when={isEven}> (#even-badge) should be mounted");
    assert(listEl.childCount === 0, "initial #todo-list should be empty");
    return `count=0, doubled=0, Show=visible, ${formatSize(wasmBytes)}`;
  });

  if (!app) return { wasmBytes };

  const countEl = document.getElementById("count");
  const doubledEl = document.getElementById("doubled");
  const badge = () => document.getElementById("even-badge");
  const incBtn = document.getElementById("inc");
  const decBtn = document.getElementById("dec");
  const inputEl = document.getElementById("todo-input");
  const addBtn = document.getElementById("add-todo");
  const listEl = document.getElementById("todo-list");

  await runCase("TodoApp", "2. #inc/#dec signals, memos, <Show>", async () => {
    click(incBtn);
    assert(countEl.textContent.trim() === "1", `after #inc #count="${countEl.textContent}", expected "1"`);
    assert(doubledEl.textContent.trim() === "2", `after #inc #doubled="${doubledEl.textContent}", expected "2"`);
    assert(badge() === null, "<Show> (#even-badge) should be unmounted when count=1");

    click(incBtn);
    assert(countEl.textContent.trim() === "2", `after 2nd #inc #count="${countEl.textContent}", expected "2"`);
    assert(doubledEl.textContent.trim() === "4", `after 2nd #inc #doubled="${doubledEl.textContent}", expected "4"`);
    assert(isElementVisible(badge()), "<Show> (#even-badge) should be mounted again when count=2");

    click(decBtn);
    assert(countEl.textContent.trim() === "1", `after #dec #count="${countEl.textContent}", expected "1"`);
    assert(doubledEl.textContent.trim() === "2", `after #dec #doubled="${doubledEl.textContent}", expected "2"`);
    assert(badge() === null, "<Show> (#even-badge) should be unmounted when count=1");
    return `0→1→2→1, doubled 0→2→4→2, Show on→off→on→off`;
  });

  await runCase("TodoApp", "3. input UTF-8 ingress & add todos", async () => {
    typeInput(inputEl, "Buy milk");
    click(addBtn);
    assert(listEl.childCount === 1, `expected 1 todo row, got ${listEl.childCount}`);
    assert(inputEl.value === "", `expected #todo-input cleared to "", got "${inputEl.value}"`);
    const row1 = listEl.childrenArray[0];
    assert(row1.querySelector("span").textContent === "Buy milk", `row1 title="${row1.querySelector("span").textContent}"`);
    assert(!row1.classList.contains("completed"), "row1 should not start completed");
    assert(row1.querySelector('input[type="checkbox"]').checked === false, "row1 checkbox should start unchecked");

    typeInput(inputEl, "Ship Shief");
    click(addBtn);
    assert(listEl.childCount === 2, `expected 2 todo rows, got ${listEl.childCount}`);
    assert(inputEl.value === "", `expected #todo-input cleared after 2nd add, got "${inputEl.value}"`);
    const rows = listEl.childrenArray;
    assert(rows[0] === row1, "row1 DOM identity preserved when appending row2");
    assert(rows[1].querySelector("span").textContent === "Ship Shief", `row2 title="${rows[1].querySelector("span").textContent}"`);
    return `2 rows mounted ("Buy milk", "Ship Shief"), input cleared`;
  });

  await runCase("TodoApp", "4. checkbox toggle (completed)", async () => {
    const [row1, row2] = listEl.childrenArray;
    const cb1 = row1.querySelector('input[type="checkbox"]');
    const cb2 = row2.querySelector('input[type="checkbox"]');
    assert(cb1 && cb2, "both todo rows should have checkbox inputs");

    toggleCheckbox(cb1, true);
    assert(row1.classList.contains("completed"), "row1 should gain 'completed' class");
    assert(cb1.checked === true, "row1 checkbox should remain checked");
    assert(!row2.classList.contains("completed"), "row2 should remain untouched (not completed)");
    assert(cb2.checked === false, "row2 checkbox should remain unchecked");
    return `row1 completed=true, row2 untouched`;
  });

  await runCase("TodoApp", "5. delete row 1 (row 2 identity)", async () => {
    const [row1, row2] = listEl.childrenArray;
    const delBtn1 = row1.querySelector("button");
    assert(delBtn1 !== null, "row1 should have a delete button");

    click(delBtn1);
    assert(listEl.childCount === 1, `expected 1 todo remaining, got ${listEl.childCount}`);
    assert(!row1.isConnected, "deleted row1 should be disconnected");
    assert(listEl.firstChild === row2, "remaining row must be exact DOM object of row2");
    assert(row2.querySelector("span").textContent === "Ship Shief", "row2 title intact");
    return `row1 removed, row2 exact DOM identity preserved`;
  });

  await runCase("TodoApp", "6. UTF-8 non-ASCII + uncheck", async () => {
    const utf8Title = "Ship café 🚀";
    typeInput(inputEl, utf8Title);
    click(addBtn);
    assert(listEl.childCount === 2, `expected 2 todos, got ${listEl.childCount}`);
    assert(inputEl.value === "", "input cleared after UTF-8 add");
    const rowUtf8 = listEl.lastChild;
    assert(rowUtf8.querySelector("span").textContent === utf8Title, `UTF-8 mismatch: "${rowUtf8.querySelector("span").textContent}"`);

    const cb = rowUtf8.querySelector('input[type="checkbox"]');
    toggleCheckbox(cb, true);
    assert(rowUtf8.classList.contains("completed") && cb.checked === true, "UTF-8 row checked");
    toggleCheckbox(cb, false);
    assert(!rowUtf8.classList.contains("completed") && cb.checked === false, "UTF-8 row unchecked");
    return `"${utf8Title}" round-tripped via ingress + check/uncheck`;
  });

  await runCase("TodoApp", "7. setAll reconcile (sort, keyed)", async () => {
    typeInput(inputEl, "Third");
    click(addBtn);
    const before = listEl.childrenArray;
    assert(before.length === 3, `expected 3 todos, got ${before.length}`);
    toggleCheckbox(before[0].querySelector('input[type="checkbox"]'), true);
    const ops0 = app.stats.opCount;
    click(document.getElementById("sort-todos"));
    const ops = app.stats.opCount - ops0;
    const after = listEl.childrenArray;
    assert(after.length === 3, `expected 3 todos after sort, got ${after.length}`);
    assert(after[0] === before[1] && after[1] === before[2] && after[2] === before[0],
      "sorted rows must be the same <li> objects, completed last");
    assert(ops === 1, `expected 1 move op, got ${ops}`);
    click(document.getElementById("sort-todos"));
    assert(app.stats.opCount - ops0 === 1, "sorting a sorted list must touch nothing");
    toggleCheckbox(after[2].querySelector('input[type="checkbox"]'), false);
    assert(!after[2].classList.contains("completed"), "moved row still routes its events");
    assert(panics.length === 0, `unexpected WASM panics: ${panics.join("; ")}`);
    app.destroy();
    return `3 rows kept, ${ops} move op`;
  });

  return { wasmBytes };
}

async function runDashboardTests(results) {
  const wasmBytes = await readFile(DASH_WASM_PATH);
  const manifest = await import(pathToFileURL(DASH_MANIFEST_PATH).href);
  const { document, rootEl, domStats, resetDomStats } = createMockDOM();
  let app = null;
  const runCase = makeSuiteRunner(results, () => app, domStats, resetDomStats);
  const $ = (sel, root = document) => root.querySelector(sel);
  const text = (el) => el.textContent.trim();

  await runCase("Dashboard", "1. init (3 components, 4 instances)", async () => {
    app = await mountShief(wasmBytes, rootEl, manifest, {
      document,
      onPanic: (msg) => { throw new Error(`WASM panic: ${msg}`); },
    });
    const src = await readFile(DASH_MANIFEST_PATH, "utf8");
    assert(src.includes("Examples.Widgets.Counter") && src.includes("Examples.Widgets.Badge") &&
      src.includes("Examples.Widgets.TodoList"), "manifest should list every linked component");
    const apples = $("#apples"), pears = $("#pears");
    assert(apples && pears && $("#list"), "component hosts missing");
    assert(text($("h3", apples)) === "Apples" && text($("h3", pears)) === "Pears", "string props not rendered");
    const counter = $(".counter", apples);
    assert(counter && counter.parentNode === apples, ".counter should be a child of #apples");
    assert(counter.nextSibling && counter.nextSibling.nodeType === 8, "anchor comment should follow the component");
    assert(text($(".count", apples)) === "0" && text($(".badge", apples)) === "0", "initial count/badge");
    assert(text($("#total")) === "0" && text($("#todo-count")) === "0", "initial total/todos");
    return `Counter×2 + Badge×2 + TodoList, ${formatSize(wasmBytes)}`;
  });
  if (!app) return { wasmBytes };

  const apples = $("#apples"), pears = $("#pears"), list = $("#list");

  await runCase("Dashboard", "2. child state + event → parent memo", async () => {
    click($(".inc", apples));
    click($(".inc", apples));
    assert(text($(".count", apples)) === "2", `apples count="${text($(".count", apples))}"`);
    assert(text($(".badge", apples)) === "2", "nested Badge prop should follow Counter state");
    assert(text($(".count", pears)) === "0", "sibling instance must be independent");
    assert(text($("#total")) === "2", `#total="${text($("#total"))}", expected 2 via changed event`);
    click($(".inc", pears));
    assert(text($("#total")) === "3", `#total="${text($("#total"))}", expected 3`);
    return "apples=2, pears=1, total=3";
  });

  await runCase("Dashboard", "3. reactive prop (step) + nested memo", async () => {
    click($("#big"));
    click($(".inc", pears));
    assert(text($(".count", pears)) === "11", `pears count="${text($(".count", pears))}", expected 11 (step 10)`);
    const badge = $(".badge", pears);
    assert(text(badge) === "11" && badge.classList.contains("big"), "Badge memo (big) should fire");
    assert(!$(".badge", apples).classList.contains("big"), "apples badge should not be big");
    click($(".dec", pears));
    assert(text($(".count", pears)) === "1", "dec by step 10");
    assert(text($("#total")) === "3", `#total="${text($("#total"))}"`);
    return "step prop 1→10, Badge.big toggled";
  });

  await runCase("Dashboard", "4. child table + child events", async () => {
    typeInput($(".draft", list), "Ship components ✓");
    click($(".add", list));
    typeInput($(".draft", list), "Write docs");
    click($(".add", list));
    const items = list.querySelectorAll("li");
    assert(items.length === 2, `expected 2 todos, got ${items.length}`);
    assert(text($("span", items[0])) === "Ship components ✓", "UTF-8 todo title");
    assert($(".draft", list).value === "", "draft cleared");
    assert(text($("#todo-count")) === "2", `#todo-count="${text($("#todo-count"))}"`);
    toggleCheckbox($("input[type=\"checkbox\"]", items[1]), true);
    assert(items[1].classList.contains("done") && !items[0].classList.contains("done"), "row toggle");
    click($(".rm", items[0]));
    const after = list.querySelectorAll("li");
    assert(after.length === 1 && after[0] === items[1], "remove keeps row identity");
    assert(text($("#todo-count")) === "1", "sizeChanged after remove");
    assert(text($("#total")) === "3", "counters untouched by list events");
    return "2 added, 1 toggled, 1 removed, todos=1";
  });

  return { wasmBytes };
}


function pointer(el, type, x, y, extra = {}) {
  el.dispatchEvent({ type, bubbles: true, clientX: x, clientY: y, buttons: type === "pointerup" ? 0 : 1,
    pointerId: 1, ...extra });
}

async function runWhiteboardTests(results) {
  const wasmBytes = await readFile(WB_WASM_PATH);
  const manifest = await import(pathToFileURL(WB_MANIFEST_PATH).href);
  const { document, rootEl, docRoot, body, domStats, resetDomStats } = createMockDOM();
  let app = null;
  const runCase = makeSuiteRunner(results, () => app, domStats, resetDomStats);
  const $ = (sel, root = document) => root.querySelector(sel);
  const $$ = (sel, root = document) => root.querySelectorAll(sel);
  const text = (el) => el.textContent.trim();
  const tools = () => $$(".tool");
  const activeTool = () => tools().filter((b) => b.classList.contains("active")).map((b) => text(b));
  const shapes = () => $$(".shape");
  const canvas = () => $("#canvas");
  const key = (k, extra = {}) => body.dispatchEvent({ type: "keydown", bubbles: true, key: k, ...extra });
  const visible = (el) => el.getAttribute("display") !== "none";
  const liveHandles = () => app.nodes.filter((n) => n !== null && n !== undefined).length;

  await runCase("Whiteboard", "1. init (SVG, contexts, toolbar)", async () => {
    app = await mountShief(wasmBytes, rootEl, manifest, {
      document,
      globalTarget: docRoot,
      onPanic: (msg) => { throw new Error(`WASM panic: ${msg}`); },
    });
    assert(manifest.SVG_TEMPLATES.length >= 1, "ShapeView should be an SVG template");
    assert(canvas() && canvas().tagName === "SVG", "canvas svg missing");
    assert(tools().length === 6, `expected 6 tool buttons, got ${tools().length}`);
    assert(activeTool().join() === "Select", `active tool = ${activeTool()}`);
    assert(text($("#count")) === "0" && text($("#zoom")) === "100", "status bar");
    assert($("#camera").getAttribute("transform") === "translate(0 0) scale(1)", $("#camera").getAttribute("transform"));
    return `${formatSize(wasmBytes)}`;
  });
  if (!app) return { wasmBytes };

  await runCase("Whiteboard", "2. context write through Toolbar", async () => {
    click(tools()[3]);
    assert(activeTool().join() === "Rect", `active after click = ${activeTool()}`);
    key("o");
    assert(activeTool().join() === "Ellipse", `active after "o" = ${activeTool()}`);
    key("r");
    return "ToolButton → tool.set → app provider → every ToolButton";
  });

  let first = null;
  await runCase("Whiteboard", "3. draw a rectangle (pointer)", async () => {
    pointer(canvas(), "pointerdown", 100, 100);
    pointer(canvas(), "pointermove", 160, 130);
    pointer(canvas(), "pointermove", 200, 160);
    pointer(canvas(), "pointerup", 200, 160);
    assert(shapes().length === 1, `shapes = ${shapes().length}`);
    first = shapes()[0];
    const path = $(".body", first);
    assert(path.getAttribute("d") === "M0 0H100V60H0Z", `d = ${path.getAttribute("d")}`);
    assert(first.getAttribute("transform") === "translate(100 100)", first.getAttribute("transform"));
    assert(first.classList.contains("selected") && visible($(".sel", first)), "new shape selected");
    assert(activeTool().join() === "Select", "tool returns to Select");
    assert(text($("#count")) === "1" && text($("#selcount")) === "1", "status counts");
    return `d="${path.getAttribute("d")}", ${first.getAttribute("transform")}`;
  });

  await runCase("Whiteboard", "4. drag a shape (press: shape under the pointer)", async () => {
    const before = app.stats.opCount;
    pointer($(".body", first), "pointerdown", 150, 130);
    const downOps = app.stats.opCount - before;
    const t0 = app.stats.opCount;
    pointer(canvas(), "pointermove", 170, 140);
    const moveOps = app.stats.opCount - t0;
    pointer(canvas(), "pointerup", 170, 140);
    assert(first.getAttribute("transform") === "translate(120 110)", first.getAttribute("transform"));
    assert(moveOps === 1, `one move should be 1 DOM op, got ${moveOps}`);
    return `move = ${moveOps} op (transform only), down = ${downOps} ops`;
  });

  await runCase("Whiteboard", "5. ellipse + marquee select", async () => {
    key("o");
    pointer(canvas(), "pointerdown", 400, 300);
    pointer(canvas(), "pointermove", 480, 340);
    pointer(canvas(), "pointerup", 480, 340);
    assert(shapes().length === 2, "second shape");
    assert(text($("#selcount")) === "1", "only the new ellipse selected");
    pointer(canvas(), "pointerdown", 700, 600);
    assert(text($("#selcount")) === "0", "click on empty canvas clears selection");
    const marquee = $(".marquee");
    assert(visible(marquee), "marquee shown");
    pointer(canvas(), "pointermove", 50, 50);
    assert(text($("#selcount")) === "2", `marquee should select both, got ${text($("#selcount"))}`);
    pointer(canvas(), "pointerup", 50, 50);
    assert($(".marquee") === null && !marquee.isConnected, "marquee unmounted");
    return "2 shapes selected by marquee";
  });

  await runCase("Whiteboard", "6. Delete key (global) + handle reuse", async () => {
    const handles = liveHandles();
    key("Delete");
    assert(shapes().length === 0, `shapes left = ${shapes().length}`);
    assert(text($("#count")) === "0" && text($("#selcount")) === "0", "counts reset");
    const after = liveHandles();
    assert(after < handles, `handles should be released (${handles} → ${after})`);
    const len = app.nodes.length;
    key("r");
    pointer(canvas(), "pointerdown", 10, 10);
    pointer(canvas(), "pointermove", 50, 50);
    pointer(canvas(), "pointerup", 50, 50);
    assert(app.nodes.length === len, `released handles should be reused (nodes ${len} → ${app.nodes.length})`);
    key("Escape");
    return `${handles} → ${after} live handles, slab length unchanged on re-add`;
  });

  await runCase("Whiteboard", "7. wheel zoom + pan (context zoom)", async () => {
    canvas().dispatchEvent({ type: "wheel", bubbles: true, clientX: 0, clientY: 0, deltaY: -50, ctrlKey: true });
    assert(text($("#zoom")) === "150", `zoom % = ${text($("#zoom"))}`);
    assert($("#camera").getAttribute("transform") === "translate(0 0) scale(1.5)", $("#camera").getAttribute("transform"));
    const before = app.stats.opCount;
    canvas().dispatchEvent({ type: "wheel", bubbles: true, clientX: 0, clientY: 0, deltaX: 30, deltaY: 20 });
    const panOps = app.stats.opCount - before;
    assert($("#camera").getAttribute("transform") === "translate(-30 -20) scale(1.5)", $("#camera").getAttribute("transform"));
    key("0");
    return `pan = ${panOps} op`;
  });

  await runCase("Whiteboard", "8. freehand draw + colour context", async () => {
    click($$(".swatch")[1]);
    assert($$(".swatch")[1].classList.contains("active") && !$$(".swatch")[0].classList.contains("active"), "red swatch active");
    key("d");
    pointer(canvas(), "pointerdown", 300, 300);
    pointer(canvas(), "pointermove", 310, 305);
    pointer(canvas(), "pointermove", 320, 290);
    pointer(canvas(), "pointerup", 320, 290);
    const s = shapes()[shapes().length - 1];
    const d = $(".body", s).getAttribute("d");
    assert(d === "M0 0L10 5L20 -10", `d = ${d}`);
    assert($(".body", s).getAttribute("stroke") === "#e03131", "stroke from ink context");
    key("v");
    return `d="${d}"`;
  });

  await runCase("Whiteboard", "9. +5,000 shapes, select all, move, clear", async () => {
    const t0 = performance.now();
    click($("#add5k"));
    const addMs = performance.now() - t0;
    assert(shapes().length === 5002, `shapes = ${shapes().length}`);
    assert(text($("#count")) === "5002", "count");
    key("a", { ctrlKey: true });
    assert(text($("#selcount")) === "5002", "select all");
    const t1 = performance.now();
    const o0 = app.stats.opCount;
    pointer($(".body", shapes()[10]), "pointerdown", 0, 0);
    pointer(canvas(), "pointermove", 5, 5);
    const moveMs = performance.now() - t1;
    const moveOps = app.stats.opCount - o0;
    pointer(canvas(), "pointerup", 5, 5);
    assert(moveOps === 5003, `press + moving 5002 shapes should be 5003 ops, got ${moveOps}`);
    const t2 = performance.now();
    click($("#clear"));
    const clearMs = performance.now() - t2;
    assert(shapes().length === 0 && text($("#count")) === "0", "cleared");
    return `add ${addMs.toFixed(1)} ms, move-all ${moveMs.toFixed(1)} ms, clear ${clearMs.toFixed(1)} ms (mock DOM)`;
  });

  return { wasmBytes };
}

async function runPlaygroundTests(results) {
  const wasmBytes = await readFile(PG_WASM_PATH);
  const manifest = await import(pathToFileURL(PG_MANIFEST_PATH).href);
  const { document, rootEl, domStats, resetDomStats } = createMockDOM();
  let app = null;
  const runCase = makeSuiteRunner(results, () => app, domStats, resetDomStats);
  const $ = (sel, root = document) => root.querySelector(sel);
  const text = (el) => el.textContent.trim();

  const requests = [];
  const fakeFetch = (url, init) => new Promise((resolve, reject) => {
    const req = { url, init, resolve, reject };
    init.signal?.addEventListener("abort", () => { req.aborted = true; reject(Object.assign(new Error("aborted"), { name: "AbortError" })); });
    requests.push(req);
  });
  const timers = new Map();
  let timerSeq = 0;
  const settle = async () => { for (let i = 0; i < 5; i++) await new Promise((r) => setImmediate(r)); };
  const reply = async (req, status, body) => { req.resolve({ status, text: async () => body }); await settle(); };
  const runTimers = async () => {
    const due = [...timers.values()];
    timers.clear();
    for (const t of due) t.fn();
    await settle();
  };
  const keydown = (el, key, extra = {}) => el.dispatchEvent({ type: "keydown", bubbles: true, key, ...extra });
  const status = () => text($(".status"));

  await runCase("Playground", "1. mount hook starts a fetch", async () => {
    app = await mountShief(wasmBytes, rootEl, manifest, {
      document,
      fetch: fakeFetch,
      setTimeout: (fn, ms) => { timers.set(++timerSeq, { fn, ms }); return timerSeq; },
      clearTimeout: (id) => { timers.delete(id); },
      onPanic: (msg) => { throw new Error(`WASM panic: ${msg}`); },
    });
    await settle();
    assert(requests.length === 1, `expected 1 request, got ${requests.length}`);
    assert(requests[0].url === "/api/playground/source" && requests[0].init.method === "GET", "GET source");
    assert($("textarea").value.startsWith("import Shief.Compiler"), "default source in the editor");
    assert(status() === "Loading…", `status="${status()}"`);
    return "GET /api/playground/source";
  });
  if (!app) return { wasmBytes };

  await runCase("Playground", "2. response callback → POST compile", async () => {
    await reply(requests[0], 200, "-- saved");
    assert($("textarea").value === "-- saved", "loaded source shown");
    assert(requests.length === 2, `expected a compile request, got ${requests.length}`);
    const post = requests[1];
    assert(post.url === "/api/playground/compile" && post.init.method === "POST" && post.init.body === "-- saved",
      "POST carries the source");
    assert(post.init.headers["Content-Type"] === "text/x-lean", "content type");
    assert(status() === "Compiling…" && $("button").disabled === true, "busy state");
    return "status Compiling…, Run disabled";
  });

  await runCase("Playground", "3. ok reply reloads the frame", async () => {
    await reply(requests[1], 200, "Built in 1234 ms · 2.0 KB\n");
    assert(status() === "Built in 1234 ms · 2.0 KB", `status="${status()}"`);
    const src = $("iframe").getAttribute("src");
    assert(src === "/web/playground-run.html?v=1", `iframe src="${src}"`);
    assert($("button").disabled === false, "not busy");
    return src;
  });

  await runCase("Playground", "4. debounce: after + cancel", async () => {
    typeInput($("textarea"), "a");
    typeInput($("textarea"), "ab");
    assert(timers.size === 1, `the second keystroke should cancel the first timer (${timers.size} pending)`);
    assert([...timers.values()][0].ms === 700, "700 ms");
    assert(requests.length === 2, "no request before the timer fires");
    await runTimers();
    assert(requests.length === 3 && requests[2].init.body === "ab", "timer → compile with the latest text");
    return "2 keystrokes → 1 compile";
  });

  await runCase("Playground", "5. queued run + error reply", async () => {
    keydown($("textarea"), "Enter", { metaKey: true });
    assert(requests.length === 3, "a compile is running, so Cmd+Enter is queued");
    await reply(requests[2], 422, "Build failed (5 ms)\nUser.lean:3:2: unknown identifier 'x'");
    // The queued compile starts right away, so the status says so; the log keeps the errors
    assert(status() === "Compiling…" && $(".status").classList.contains("err"), `status="${status()}"`);
    assert(text($(".log")) === "User.lean:3:2: unknown identifier 'x'", `log="${text($(".log"))}"`);
    assert(!$(".log").classList.contains("hidden") && $("iframe").classList.contains("hidden"), "log shown");
    assert(requests.length === 4, "the queued compile starts after the reply");
    await reply(requests[3], 500, "boom");
    assert(status() === "Server error 500", `status="${status()}"`);
    return "queued compile ran, log shown";
  });

  await runCase("Playground", "6. destroy drops pending results", async () => {
    typeInput($("textarea"), "abc");
    keydown($("textarea"), "Enter", { ctrlKey: true });
    await settle(); // the host starts a fetch on a microtask
    assert(timers.size === 0, "Ctrl+Enter cancels the pending timer");
    assert(requests.length === 5, `compile started (${requests.length} requests, ${timers.size} timers, status "${status()}")`);
    const before = app.stats.flushes;
    app.destroy();
    assert(requests[4].aborted === true, "destroy aborts the request");
    await settle();
    assert(app.stats.flushes === before, "no dispatch after destroy");
    return "aborted, 0 flushes";
  });

  return { wasmBytes };
}

async function runInteropTests(results) {
  const wasmBytes = await readFile(IO_WASM_PATH);
  const manifest = await import(pathToFileURL(IO_MANIFEST_PATH).href);
  const { document, rootEl, domStats, resetDomStats } = createMockDOM();
  let app = null;
  const runCase = makeSuiteRunner(results, () => app, domStats, resetDomStats);
  const $ = (sel, root = document) => root.querySelector(sel);
  const text = (el) => el.textContent.trim();
  const intervals = new Map();
  let seq = 0;
  const tickAll = () => { for (const t of [...intervals.values()]) t.fn(); };
  const enter = (el, value, key = "Enter") => { el.value = value; el.dispatchEvent({ type: "keydown", bubbles: true, key }); };
  const rowEls = () => document.querySelectorAll(".ticker");
  const rows = () => rowEls().length;

  await runCase("Interop", "1. init (refs, no timers)", async () => {
    app = await mountShief(wasmBytes, rootEl, manifest, {
      document,
      setInterval: (fn, ms) => { intervals.set(++seq, { fn, ms }); return seq; },
      clearInterval: (id) => { intervals.delete(id); },
      onPanic: (msg) => { throw new Error(`WASM panic: ${msg}`); },
    });
    assert(text($(".width")) === "0" && text($(".total")) === "0", "initial text");
    assert(intervals.size === 0 && rows() === 0, "no rows yet");
    return "mounted";
  });
  if (!app) return { wasmBytes };

  await runCase("Interop", "2. decoder SKIP: non-Enter keys", async () => {
    const before = app.stats.flushes;
    enter($(".name"), "a", "a");
    enter($(".name"), "ab", "Shift");
    assert(app.stats.flushes === before, "skipped keys never reach Lean");
    assert(rows() === 0, "no rows");
    return "0 flushes";
  });

  await runCase("Interop", "3. Enter → row + every + focus (queued)", async () => {
    enter($(".name"), "first");
    enter($(".name"), "second");
    assert(rows() === 2, `rows=${rows()}`);
    assert(text(rowEls()[0]) === "first: 0", `row text "${text(rowEls()[0])}"`);
    assert(intervals.size === 2 && [...intervals.values()].every((t) => t.ms === 1000), "one 1 s interval per row");
    // focus() fires a non-bubbling focus event during dispatch; the host queues and drains it
    assert(text($(".focuses")) === "2", `focuses=${text($(".focuses"))}`);
    return "2 rows, 2 intervals";
  });

  await runCase("Interop", "4. interval callbacks → child event → parent", async () => {
    tickAll();
    tickAll();
    assert(text($(".total")) === "4", `total=${text($(".total"))}`);
    assert(text(rowEls()[1]) === "second: 2", `row "${text(rowEls()[1])}"`);
    return "total 4";
  });

  await runCase("Interop", "5. query: measure returns a struct", async () => {
    $(".box").getBoundingClientRect = () => ({ width: 120.5, height: 30, x: 0, y: 0, left: 0, top: 0, right: 120.5, bottom: 30 });
    $(".measure").dispatchEvent({ type: "click", bubbles: true });
    assert(text($(".width")) === "120.5", `width=${text($(".width"))}`);
    return "120.5";
  });

  await runCase("Interop", "6. unmount row stops its resource", async () => {
    $(".remove").dispatchEvent({ type: "click", bubbles: true });
    assert(rows() === 1 && intervals.size === 1, `rows=${rows()} intervals=${intervals.size}`);
    tickAll();
    assert(text($(".total")) === "5", `total=${text($(".total"))}`);
    assert(text(rowEls()[0]) === "second: 3", "remaining row ticks");
    return "1 interval left";
  });

  await runCase("Interop", "7. clearing leaf rows stops their resources", async () => {
    $(".add-ping").dispatchEvent({ type: "click", bubbles: true });
    $(".add-ping").dispatchEvent({ type: "click", bubbles: true });
    for (const li of document.querySelectorAll(".pinger")) click($("button", li));
    assert(intervals.size === 3, `intervals=${intervals.size}`);
    tickAll();
    assert(text($(".pinged")) === "2", `pinged=${text($(".pinged"))}`);
    $(".clear-pings").dispatchEvent({ type: "click", bubbles: true });
    assert(document.querySelectorAll(".pinger").length === 0, "pingers cleared");
    assert(intervals.size === 1, `intervals after clear=${intervals.size}`);
    return "2 intervals stopped by clear";
  });

  await runCase("Interop", "8. destroy clears every resource", async () => {
    app.destroy();
    assert(intervals.size === 0, `intervals=${intervals.size}`);
    return "0 intervals";
  });

  return { wasmBytes };
}

async function runNestedTests(results) {
  const wasmBytes = await readFile(NEST_WASM_PATH);
  const manifest = await import(pathToFileURL(NEST_MANIFEST_PATH).href);
  const { document, rootEl, domStats, resetDomStats } = createMockDOM();
  let app = null;
  const runCase = makeSuiteRunner(results, () => app, domStats, resetDomStats);
  const $ = (sel, root = document) => root.querySelector(sel);
  const $$ = (sel, root = document) => root.querySelectorAll(sel);
  const text = (el) => el.textContent.trim();
  const within = (anc, el) => { for (let c = el; c; c = c.parentNode) if (c === anc) return true; return false; };
  const board = () => $("#board");
  const cols = () => $$(".card", board());
  const col = (i) => cols()[i];
  const titles = (c) => $$(".title", c).map(text);
  const logText = () => ($("#log") ? $$("li", $("#log")).map(text) : null);
  const last = (a) => a[a.length - 1];
  const panelCard = () => $(".card", $(".panel"));

  await runCase("Nested", "1. init: slots filled, nested rows", async () => {
    app = await mountShief(wasmBytes, rootEl, manifest, {
      document,
      onPanic: (msg) => { throw new Error(`WASM panic: ${msg}`); },
    });
    const pc = panelCard();
    assert(text($("h3", pc)) === "Board", `panel title "${text($("h3", pc))}"`);
    const header = $("header", pc);
    assert(within(header, $("#add-col")), "tools content in the card's header");
    const order = [];
    for (let c = header.firstChild; c; c = c.nextSibling) if (c.nodeType === 1) order.push(c);
    assert(order.findIndex((c) => within(c, $("#add-col"))) < order.indexOf($(".fold", header)), "actions before the fold button");
    const body = $(".card-body", pc);
    assert($(".intro", body) != null && within(body, $("#clicks")), "default slot content in the card body");
    assert(text($("#clicks")) === "0", "clicks 0");
    assert(cols().length === 1 && text($("h3", col(0))) === "Todo", `columns ${cols().length}`);
    assert(titles(col(0)).join("|") === "Write docs|Ship", `tasks ${titles(col(0))}`);
    const lis = $$("li", col(0));
    assert(!lis[0].classList.contains("done") && lis[1].classList.contains("done"), "done class");
    assert($(".check", lis[0]) == null && $(".check", lis[1]) != null, "check only on done task");
    assert($("#log") == null, "no log yet");
    return "board mounted";
  });
  if (!app) return { wasmBytes };

  await runCase("Nested", "2. handler in forwarded slot content", async () => {
    click($("#add-col"));
    assert(text($("#clicks")) === "1", `clicks=${text($("#clicks"))}`);
    assert(cols().length === 2 && text($("h3", col(1))) === "Column 4", "second column");
    assert(titles(col(1)).length === 0, "empty column");
    assert(JSON.stringify(logText()) === JSON.stringify(["added column 4"]), `log ${logText()}`);
    return "column added";
  });

  await runCase("Nested", "3. row handlers in a row's slot content", async () => {
    click($(".add-task", col(1)));
    click($(".add-task", col(1)));
    assert(titles(col(1)).join("|") === "Task 5|Task 6", `tasks ${titles(col(1))}`);
    assert(titles(col(0)).length === 2, "other column untouched");
    click($(".rename", col(1)));
    assert(text($("h3", col(1))) === "Column 4!", `title ${text($("h3", col(1)))}`);
    return "2 tasks, renamed";
  });

  await runCase("Nested", "4. inner handler: outer slot + inner field", async () => {
    const li = $$("li", col(0))[0];
    click($(".title", li));
    assert(li.classList.contains("done") && $(".check", li) != null, "toggled to done");
    assert($$("li", col(0))[0] === li, "same element (keyed)");
    assert(last(logText()) === "toggled task 2", `log ${last(logText())}`);
    click($(".title", li));
    assert(!li.classList.contains("done") && $(".check", li) == null, "toggled back");
    return "toggle ok";
  });

  await runCase("Nested", "5. inner handler: inner slot + two fields", async () => {
    click($(".rm", $$("li", col(0))[1]));
    assert(titles(col(0)).join("|") === "Write docs", `tasks ${titles(col(0))}`);
    assert(/^removed Ship \(slot \d+\)$/.test(last(logText())), `log ${last(logText())}`);
    return last(logText());
  });

  await runCase("Nested", "6. keyed reverse moves rows", async () => {
    const before = $$("li", col(1));
    click($(".reverse", col(1)));
    const after = $$("li", col(1));
    assert(titles(col(1)).join("|") === "Task 6|Task 5", `tasks ${titles(col(1))}`);
    assert(after[0] === before[1] && after[1] === before[0], "instances moved, not remounted");
    return "moved";
  });

  await runCase("Nested", "7. slot inside the child's <Show> keeps its content", async () => {
    const ul = $(".tasks", col(1));
    const lis = $$("li", col(1));
    click($(".fold", col(1)));
    assert($(".card-body", col(1)) == null && $(".tasks", col(1)) == null, "content hidden");
    click($(".add-task", col(1)));
    click($(".fold", col(1)));
    assert($(".tasks", col(1)) === ul, "same list element");
    const lis2 = $$("li", col(1));
    assert(lis2[0] === lis[0] && lis2[1] === lis[1], "same rows");
    assert(titles(col(1)).join("|") === "Task 6|Task 5|Task 7", `tasks ${titles(col(1))}`);
    click($(".fold", panelCard()));
    assert($("#clicks") == null, "panel body hidden");
    click($("#add-col"));
    click($(".fold", panelCard()));
    assert(text($("#clicks")) === "2" && cols().length === 3, `clicks=${$("#clicks") && text($("#clicks"))} cols=${cols().length}`);
    return "content kept";
  });

  await runCase("Nested", "8. array <For> without a key (log)", async () => {
    const n = logText().length;
    assert(n === 8, `log size ${n}: ${logText()}`);
    click($("#clear-log"));
    assert($("#log") == null, "log hidden when empty");
    click($(".add-task", col(2)));
    assert(JSON.stringify(logText()) === JSON.stringify(["added task 9"]), `log ${logText()}`);
    return `${n} entries, then cleared`;
  });

  await runCase("Nested", "9. destroy", async () => {
    app.destroy();
    return "ok";
  });

  return { wasmBytes };
}

async function runTreeTests(results) {
  const wasmBytes = await readFile(TREE_WASM_PATH);
  const manifest = await import(pathToFileURL(TREE_MANIFEST_PATH).href);
  const { document, rootEl, domStats, resetDomStats } = createMockDOM();
  let app = null;
  const runCase = makeSuiteRunner(results, () => app, domStats, resetDomStats);
  const $ = (sel, root = document) => root.querySelector(sel);
  const $$ = (sel, root = document) => root.querySelectorAll(sel);
  const text = (el) => el.textContent.trim();
  const nodes = () => $$(".node");
  const names = () => $$(".name").map(text);
  const node = (n) => { const s = $$(".name").find((e) => text(e) === n); return s ? s.parentNode : null; };
  const nameEl = (n) => $(".name", node(n));
  const depth = (n) => node(n).getAttribute("data-depth");
  const fold = (n) => {
    for (let c = node(n).firstChild; c; c = c.nextSibling) if (c.nodeType === 1 && c.classList.contains("fold")) return c;
    return null;
  };
  const actives = () => nodes().filter((e) => e.classList.contains("active")).map((e) => text($(".name", e)));

  await runCase("Tree", "1. init: nested items, depths, folds", async () => {
    app = await mountShief(wasmBytes, rootEl, manifest, {
      document,
      onPanic: (msg) => { throw new Error(`WASM panic: ${msg}`); },
    });
    assert(names().join("|") === "src|main.lean|util|a.lean|b.lean|README.md", `names ${names()}`);
    const ds = ["src", "main.lean", "util", "a.lean", "b.lean", "README.md"].map(depth).join("");
    assert(ds === "011220", `depths ${ds}`);
    assert(fold("src") && fold("util") && !fold("a.lean") && !fold("README.md"), "fold buttons on folders only");
    assert(actives().length === 0, "nothing selected");
    return "6 items, 3 levels";
  });
  if (!app) return { wasmBytes };

  await runCase("Tree", "2. pick at depth 2: context + event chain", async () => {
    click(nameEl("a.lean"));
    assert(text($("#last")) === "a.lean", `last=${text($("#last"))}`);
    assert(text($("#sel")) === "4", `sel=${text($("#sel"))}`);
    assert(actives().join("|") === "a.lean", `active ${actives()}`);
    click(nameEl("src"));
    assert(text($("#last")) === "src" && text($("#sel")) === "1", "picked src");
    assert(actives().join("|") === "src", `active ${actives()}`);
    return "picked through 3 levels";
  });

  await runCase("Tree", "3. fold and unfold a nested item", async () => {
    click(fold("util"));
    assert(names().join("|") === "src|main.lean|util|README.md", `folded ${names()}`);
    assert(text(fold("util")) === "+", "fold shows +");
    click(fold("util"));
    assert(names().join("|") === "src|main.lean|util|a.lean|b.lean|README.md", `unfolded ${names()}`);
    click(nameEl("b.lean"));
    assert(text($("#last")) === "b.lean" && actives().join("|") === "b.lean", "remounted item picks");
    return "folded, unfolded";
  });

  await runCase("Tree", "4. new grandchild keeps its parent's state", async () => {
    click(fold("util"));
    click($("#add"));
    assert(text(fold("util")) === "+" && node("f7.lean") == null, "util still folded");
    click(fold("util"));
    assert(names().join("|") === "src|main.lean|util|a.lean|b.lean|f7.lean|README.md", `names ${names()}`);
    assert(depth("f7.lean") === "2", "new item at depth 2");
    click(nameEl("f7.lean"));
    assert(text($("#last")) === "f7.lean" && text($("#sel")) === "7", "picked new item");
    return "f7.lean under util";
  });

  const onames = () => $$(".oname", $("#outline")).map(text).join("|");
  const olActive = () => $$(".ol", $("#outline")).filter((e) => e.classList.contains("active")).map((e) => text($(".oname", e))).join("|");

  await runCase("Tree", "5. a component in its own slot content", async () => {
    assert(onames() === "top|src|main.lean|util|a.lean|b.lean|f7.lean|README.md", `onames ${onames()}`);
    assert(olActive() === "f7.lean", `active ${olActive()}`);
    click(nameEl("a.lean"));
    assert(olActive() === "a.lean", `active ${olActive()}`);
    return "context at depth 3";
  });

  await runCase("Tree", "6. dropping a subtree unmounts it", async () => {
    click($("#drop"));
    assert(names().join("|") === "README.md", `names ${names()}`);
    click(nameEl("README.md"));
    assert(text($("#last")) === "README.md" && actives().join("|") === "README.md", "root item picks");
    assert(onames() === "top|README.md", `outline ${onames()}`);
    return "1 item left";
  });

  await runCase("Tree", "7. teardown", async () => {
    app.destroy();
    return "ok";
  });

  return { wasmBytes };
}

async function runWideTests(results) {
  const wasmBytes = await readFile(WIDE_WASM_PATH);
  const manifest = await import(pathToFileURL(WIDE_MANIFEST_PATH).href);
  const { document, rootEl, domStats, resetDomStats } = createMockDOM();
  let app = null;
  const runCase = makeSuiteRunner(results, () => app, domStats, resetDomStats);
  const $ = (sel, root = document) => root.querySelector(sel);
  const text = (el) => el.textContent.trim();
  const b = (i) => $(`#b${i}`);
  const counts = () => Array.from({ length: 72 }, (_, i) => text(b(i)));

  await runCase("Wide", "1. init: 72 counters", async () => {
    app = await mountShief(wasmBytes, rootEl, manifest, {
      document,
      onPanic: (msg) => { throw new Error(`WASM panic: ${msg}`); },
    });
    assert(counts().every((c) => c === "0"), "all zero");
    assert(text($("#total")) === "0" && text($("#tail")) === "0", "memos zero");
    assert($("#many") == null && text($("#meter")) === "0", "no many, meter 0");
    return "72 signals, 2 memos";
  });
  if (!app) return { wasmBytes };

  await runCase("Wide", "2. counters on both sides of the word edge", async () => {
    for (const i of [0, 61, 62, 63, 64, 70]) click(b(i));
    const c = counts();
    const ones = c.flatMap((v, i) => (v === "1" ? [i] : []));
    assert(ones.join(",") === "0,61,62,63,64,70", `ones ${ones}`);
    assert(c.filter((v) => v !== "0" && v !== "1").length === 0, "others zero");
    assert(text($("#total")) === "6", `total=${text($("#total"))}`);
    assert(text($("#tail")) === "1", `tail=${text($("#tail"))}`);
    return "6 counters";
  });

  await runCase("Wide", "3. second-word memo, Show and child prop", async () => {
    resetDomStats();
    click(b(71));
    assert(text($("#meter")) === "1" && !$("#meter").classList.contains("high"), "meter 1");
    assert($("#many") != null, "tail 2 shows many");
    click(b(71));
    click(b(71));
    assert(text($("#meter")) === "3" && $("#meter").classList.contains("high"), "meter 3 high");
    assert(text($("#tail")) === "4" && text($("#total")) === "9", `tail ${text($("#tail"))} total ${text($("#total"))}`);
    return "meter 3";
  });

  await runCase("Wide", "4. a click past bit 62 (shared dirty bit)", async () => {
    resetDomStats();
    click(b(65));
    assert(text(b(65)) === "1" && text($("#total")) === "10", "b65 + total");
    assert(text($("#tail")) === "4", "tail unchanged");
    return "ok";
  });

  await runCase("Wide", "5. reset clears both words", async () => {
    click($("#reset"));
    assert(counts().every((c) => c === "0"), "all zero");
    assert(text($("#total")) === "0" && $("#many") == null && text($("#meter")) === "0", "memos, show, child reset");
    click(b(68));
    assert(text(b(68)) === "1" && text($("#total")) === "1", "still reactive after reset");
    return "reset";
  });

  await runCase("Wide", "6. teardown", async () => {
    app.destroy();
    return "ok";
  });

  return { wasmBytes };
}

async function runCatalogTests(results) {
  const wasmBytes = await readFile(CAT_WASM_PATH);
  const manifest = await import(pathToFileURL(CAT_MANIFEST_PATH).href);
  const { document, rootEl, domStats, resetDomStats } = createMockDOM();
  let app = null;
  const runCase = makeSuiteRunner(results, () => app, domStats, resetDomStats);
  const $ = (sel, root = document) => root.querySelector(sel);
  const $$ = (sel, root = document) => root.querySelectorAll(sel);
  const text = (el) => el.textContent.trim();
  const tasks = () => $$(".task", $("#tasks")).map(text);
  const done = () => $$(".task", $("#tasks")).map((e) => (e.classList.contains("done") ? "y" : "n")).join("");
  const count = (id) => text($(".count", $(id)));

  await runCase("Catalog", "1. init: two lists, two chip rows", async () => {
    app = await mountShief(wasmBytes, rootEl, manifest, {
      document,
      onPanic: (msg) => { throw new Error(`WASM panic: ${msg}`); },
    });
    assert(tasks().join("|") === "- Write|- Ship", `tasks ${tasks()}`);
    assert(done() === "ny", `done ${done()}`);
    assert(count("#tasks") === "2" && count("#people") === "2", "counts");
    assert($$(".person", $("#people")).map(text).join("|") === "Ada|Lin", "people");
    assert($$(".chip", $("#chips1")).map(text).join("|") === "Ada|Lin", "chips1");
    assert($$(".chip", $("#chips2")).map(text).join("|") === "Ada|Lin", "chips2");
    assert($(".empty", $("#tasks")) == null, "not empty");
    return "2 tasks, 2 people";
  });
  if (!app) return { wasmBytes };

  await runCase("Catalog", "2. handler in content reads the row", async () => {
    click($$(".toggle", $("#tasks"))[0]);
    assert(done() === "yy", `done ${done()}`);
    click($$(".toggle", $("#tasks"))[1]);
    assert(done() === "yn", `done ${done()}`);
    click($$(".person", $("#people"))[1]);
    assert(text($("#last")) === "hi Lin", `last=${text($("#last"))}`);
    return "toggled, greeted";
  });

  await runCase("Catalog", "3. content reads the app's signal", async () => {
    click($("#mark"));
    assert(tasks().join("|") === "* Write|* Ship", `tasks ${tasks()}`);
    return "mark passed through";
  });

  await runCase("Catalog", "4. rows added and cleared", async () => {
    click($("#add"));
    assert(tasks().join("|") === "* Write|* Ship|* Task 3", `tasks ${tasks()}`);
    assert(count("#tasks") === "3", "count 3");
    click($$(".toggle", $("#tasks"))[2]);
    assert(done() === "yny", `done ${done()}`);
    click($("#clear"));
    assert(tasks().length === 0 && count("#tasks") === "0", "cleared");
    assert(text($(".empty", $("#tasks"))) === "No tasks", "empty text");
    assert($(".empty", $("#people")) == null, "people untouched");
    return "added, cleared";
  });

  await runCase("Catalog", "5. content in a <For> row reads that row", async () => {
    const members = () => $$(".member", $("#groups")).map(text).join("|");
    assert(members() === "A*Ada|B*Lin|B*Max", `members ${members()}`);
    click($$(".member", $("#groups"))[2]);
    assert(text($("#last")) === "group 2 member 3", `last=${text($("#last"))}`);
    click($$(".member", $("#groups"))[0]);
    assert(text($("#last")) === "group 1 member 1", `last=${text($("#last"))}`);
    assert($$(".e", $("#each")).map(text).join("|") === "Ada|Lin", "each (default slot)");
    return "3 members";
  });

  await runCase("Catalog", "6. events from a generic component", async () => {
    click($$(".chip", $("#chips1"))[0]);
    assert(text($("#last")) === "chose 1", `last=${text($("#last"))}`);
    click($$(".chip", $("#chips2"))[1]);
    assert(text($("#last")) === "chose 2", `last=${text($("#last"))}`);
    return "chosen";
  });

  await runCase("Catalog", "7. teardown", async () => {
    app.destroy();
    return "ok";
  });

  return { wasmBytes };
}

async function runFullAppTests(results) {
  const wasmBytes = await readFile(FULL_WASM_PATH);
  const manifest = await import(pathToFileURL(FULL_MANIFEST_PATH).href);
  const { document, rootEl, body, domStats, resetDomStats } = createMockDOM();
  let app = null;
  const runCase = makeSuiteRunner(results, () => app, domStats, resetDomStats);
  const $ = (sel, root = document) => root.querySelector(sel);
  const $$ = (sel, root = document) => root.querySelectorAll(sel);
  const text = (el) => el.textContent.trim();

  const fetches = [];
  const storageMap = new Map([["role", "editor"]]);
  const storage = {
    getItem: (k) => (storageMap.has(k) ? storageMap.get(k) : null),
    setItem: (k, v) => storageMap.set(k, String(v)),
    removeItem: (k) => storageMap.delete(k),
  };
  const location = { pathname: "/", search: "", hash: "" };
  const historyLog = [];
  const history = {
    pushState(_st, _t, url) {
      historyLog.push(url);
      const u = new URL(url, "http://shief.local");
      location.pathname = u.pathname;
      location.search = u.search;
      location.hash = u.hash;
    },
    replaceState(_st, _t, url) {
      const u = new URL(url, "http://shief.local");
      location.pathname = u.pathname;
      location.search = u.search;
      location.hash = u.hash;
    },
  };
  const winListeners = Object.create(null);
  const globalTarget = {
    addEventListener(type, fn) { (winListeners[type] ||= []).push(fn); },
    removeEventListener(type, fn) {
      const l = winListeners[type];
      if (l) { const i = l.indexOf(fn); if (i !== -1) l.splice(i, 1); }
    },
    emit(type) { for (const fn of (winListeners[type] || []).slice()) fn({ type }); },
  };
  const mockFetch = (url, init) => new Promise((resolve, reject) => {
    const entry = { url, init, aborted: false, resolve, reject };
    if (init?.signal) {
      init.signal.addEventListener("abort", () => {
        entry.aborted = true;
        const err = new Error("Aborted");
        err.name = "AbortError";
        reject(err);
      });
    }
    fetches.push(entry);
  });
  const tick = () => new Promise((r) => setTimeout(r, 0));

  await runCase("FullApp", "1. init: shared store, CSS, <Match>, <Provide> in <For>", async () => {
    app = await mountShief(wasmBytes, rootEl, manifest, {
      document,
      fetch: mockFetch,
      storage,
      location,
      history,
      globalTarget,
      onPanic: (msg) => { throw new Error(`WASM panic: ${msg}`); },
    });
    assert(!app.isCrashed(), "not crashed");
    const styleEl = body.querySelector("style");
    assert(styleEl != null && styleEl.textContent.includes(".full-app") && styleEl.textContent.includes(".badge"),
      `styles injected: ${styleEl?.textContent}`);
    assert(text($("#user-banner")) === "Hi, Ada", `banner: ${text($("#user-banner"))}`);
    assert($("#page-home") != null && $("#page-home").tagName === "SECTION", "home <section> mounted");
    assert($("#doc-link").getAttribute("href") === "https://lean-lang.org", "initial href");
    const badges = $$(".badge", $("#cards")).map(text);
    assert(badges.join(",") === "red,blue", `badges: ${badges.join(",")}`);
    assert($("#locked-btn").disabled === false && !$("#locked-btn").hasAttribute("disabled"), "unlocked initially");
    assert(text($("#lock-edges")) === "0" && text($("#unlock-edges")) === "0",
      `edge triggers should not fire on mount: pos=${text($("#lock-edges"))} neg=${text($("#unlock-edges"))}`);
    return "shared, CSS, Match, Provide-in-For ok";
  });
  if (!app) return { wasmBytes };

  await runCase("FullApp", "2. .stop, .prevent, bool disabled, href update", async () => {
    click($("#stop-btn"));
    assert(text($("#inner-hits")) === "1" && text($("#outer-hits")) === "0",
      `stop failed: inner=${text($("#inner-hits"))} outer=${text($("#outer-hits"))}`);
    click($("#bubble-btn"));
    assert(text($("#inner-hits")) === "2" && text($("#outer-hits")) === "1",
      `bubble failed: inner=${text($("#inner-hits"))} outer=${text($("#outer-hits"))}`);
    const evRes = $("#doc-link").dispatchEvent({ type: "click", bubbles: true });
    assert(evRes === false, "preventDefault should make dispatchEvent return false");
    assert(text($("#link-hits")) === "1", "link click handled");
    assert($("#doc-link").getAttribute("href") === "https://example.com/docs", "href updated");
    click($("#lock-toggle"));
    assert($("#locked-btn").disabled === true && $("#locked-btn").hasAttribute("disabled"), "locked");
    assert(text($("#lock-edges")) === "1" && text($("#unlock-edges")) === "0",
      `posedge locked expected (1,0), got (${text($("#lock-edges"))},${text($("#unlock-edges"))})`);
    click($("#lock-toggle"));
    assert($("#locked-btn").disabled === false && !$("#locked-btn").hasAttribute("disabled"), "unlocked");
    assert(text($("#lock-edges")) === "1" && text($("#unlock-edges")) === "1",
      `negedge locked expected (1,1), got (${text($("#lock-edges"))},${text($("#unlock-edges"))})`);
    return ".stop, .prevent, disabled, posedge/negedge, href ok";
  });

  await runCase("FullApp", "3. dynamic <Provide> update in <For> + shief_shared", async () => {
    click($("#recolor-btn"));
    const badges = $$(".badge", $("#cards")).map(text);
    assert(badges.join(",") === "gold,blue", `recolored badges: ${badges.join(",")}`);
    click($("#signin-bob"));
    assert(text($("#user-banner")) === "Hi, Bob" && $("#user-banner").getAttribute("data-user") === "Bob",
      `shared banner: ${text($("#user-banner"))}`);
    return "Provide updated gold,blue + Session Bob";
  });

  await runCase("FullApp", "4. <Match> route switch + effect fetch + abort on prop change", async () => {
    click($("#nav-item1"));
    await tick();
    assert($("#page-home") == null && $("#item-detail") != null, "switched to item detail");
    assert(text($("#item-title")) === "One" && text($("#item-id")) === "1", "pattern vars bound");
    assert(historyLog[historyLog.length - 1] === "/items/1?t=One", "pushState recorded");
    assert(fetches.length === 1 && fetches[0].url === "/api/items/1", `fetch1: ${fetches[0]?.url}`);
    assert(fetches[0].init.headers.Authorization === "Bearer tok-bob",
      `auth header: ${JSON.stringify(fetches[0].init.headers)}`);

    click($("#nav-item2"));
    await tick();
    assert(text($("#item-title")) === "Two" && text($("#item-id")) === "2", "in-place arm update");
    assert(fetches[0].aborted === true, "previous fetch aborted on prop change");
    assert(fetches.length === 2 && fetches[1].url === "/api/items/2", "fetch2 started");

    fetches[1].resolve({
      status: 200,
      headers: { "X-Req-Id": "req-42" },
      text: async () => JSON.stringify({ summary: "Loaded item two" }),
    });
    await tick();
    assert(text($("#item-status")) === "ready", `status: ${text($("#item-status"))}`);
    assert(text($("#item-req")) === "req-42", `reqId: ${text($("#item-req"))}`);
    assert(text($("#item-body")) === "Loaded item two", `body: ${text($("#item-body"))}`);
    return "Match arm + effect abort + JSON + headers";
  });

  await runCase("FullApp", "5. <Match> branch event, popstate, <select> + watch storage", async () => {
    click($("#back-btn"));
    assert($("#page-home") != null && $("#item-detail") == null, "back event returned to home");
    location.pathname = "/settings";
    location.search = "";
    globalTarget.emit("popstate");
    assert($("#page-settings") != null, "popstate navigated to settings");
    assert($("#role-select").value === "editor", `initial storage role: ${$("#role-select").value}`);
    assert(text($("#saved-pref")) === "editor", `savedPref: ${text($("#saved-pref"))}`);
    $("#role-select")._value = "admin";
    $("#role-select").dispatchEvent({ type: "change", bubbles: true });
    assert(storageMap.get("role") === "admin", `storage updated: ${storageMap.get("role")}`);
    assert(text($("#saved-pref")) === "admin", `savedPref updated: ${text($("#saved-pref"))}`);
    return "popstate + select + watch storage ok";
  });

  await runCase("FullApp", "6. unmount cancels branch effect + destroy cleans CSS", async () => {
    click($("#nav-item1"));
    await tick();
    assert(fetches.length === 3 && !fetches[2].aborted, "fetch3 active");
    click($("#nav-home"));
    assert(fetches[2].aborted === true, "fetch3 aborted on branch unmount");
    assert(storageMap.get("lastClosedItem") === "1", `on unmount wrote lastClosedItem: ${storageMap.get("lastClosedItem")}`);
    app.destroy();
    assert(body.querySelector("style") == null, "injected <style> removed on destroy");
    return "cleanup + CSS teardown ok";
  });

  return { wasmBytes };
}

async function main() {
  const results = [];
  await runArtifactChecks(results);
  const benchInfo = await runBenchmarkAppTests(results);
  const todoInfo = await runCounterTodoAppTests(results);
  const dashInfo = await runDashboardTests(results);
  const wbInfo = await runWhiteboardTests(results);
  await runPlaygroundTests(results);
  await runInteropTests(results);
  await runNestedTests(results);
  await runTreeTests(results);
  await runWideTests(results);
  await runCatalogTests(results);
  await runFullAppTests(results);

  printTable(results, benchInfo.wasmBytes, todoInfo.wasmBytes, dashInfo.wasmBytes, wbInfo.wasmBytes);

  const failed = results.filter((r) => !r.pass);
  if (failed.length > 0) {
    process.exit(1);
  }
}

function printTable(results, benchBytes, todoBytes, dashBytes, wbBytes) {
  console.log("\n=== Shief M4 End-to-End WASM Test Suite (Compiler-Generated Manifests) ===");
  const header =
    "Status | Suite     | Scenario                           |   Time (ms) | Flushes |  Ops | Details";
  const sep = "-".repeat(header.length + 30);
  console.log(sep);
  console.log(header);
  console.log(sep);
  for (const r of results) {
    const status = r.pass ? " PASS " : " FAIL ";
    const suite = r.suite.padEnd(10);
    const name = r.name.padEnd(34);
    const ms = r.ms.toFixed(2).padStart(11);
    const flushes = String(r.flushes).padStart(7);
    const ops = String(r.ops).padStart(4);
    console.log(`${status} | ${suite} | ${name} | ${ms} | ${flushes} | ${ops} | ${r.detail}`);
  }
  console.log(sep);
  const passed = results.filter((r) => r.pass).length;
  console.log(`Summary: ${passed}/${results.length} passed`);
  if (benchBytes) console.log(`  dist/shief_bench.wasm : ${formatSize(benchBytes)}`);
  if (todoBytes) console.log(`  dist/shief_todo.wasm  : ${formatSize(todoBytes)}`);
  if (dashBytes) console.log(`  dist/shief_dashboard.wasm : ${formatSize(dashBytes)}`);
  if (wbBytes) console.log(`  dist/shief_whiteboard.wasm : ${formatSize(wbBytes)}`);
  console.log("");
}

main().catch((err) => {
  console.error("Test runner crashed:", err);
  process.exit(1);
});
