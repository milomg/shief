import { mount } from "../web/shief-host.js";
import { reads as stdReads } from "../web/shief-std.js";
import { Skip, kids, count, tag, settle } from "./harness.mjs";

let env = null;
const assert = (cond, msg) => { if (!cond) throw new Error(`Assertion failed: ${msg}`); };
const fire = (el, type, init) => env.fire(el, type, init);
const click = (el) => fire(el, "click");
const typeInput = (el, value) => { el.value = value; fire(el, "input"); };
const toggleCheckbox = (el, checked) => { el.checked = Boolean(checked); fire(el, "change"); };
const text = (el) => el.textContent.trim();
const liveNodes = (app) => app.nodes.filter((n) => n !== null && n !== undefined).length;
const fakeTimers = (set, clear, repeat = false) => {
  const due = new Map();
  let seq = 0;
  const run = () => { for (const [id, t] of [...due]) { if (!repeat) due.delete(id); t.fn(); } };
  return { due, run, opts: { [set]: (fn, ms) => { due.set(++seq, { fn, ms }); return seq; }, [clear]: (id) => { due.delete(id); } } };
};
const fakeFetch = () => {
  const requests = [];
  const fetch = (url, init) => new Promise((resolve, reject) => {
    const req = { url, init, resolve, aborted: false };
    init?.signal?.addEventListener("abort", () => { req.aborted = true; reject(Object.assign(new Error("aborted"), { name: "AbortError" })); });
    requests.push(req);
  });
  return { requests, fetch };
};

const suites = [];
const suite = (name, wasm, opts, cases) => ({ name, wasm, opts, cases });

export async function runSuites(environment, { filter = null } = {}) {
  env = environment;
  const results = [];
  for (const make of suites) {
    const s = make();
    if (filter === null || s.name.includes(filter)) await runSuite(s, results);
  }
  return results;
}

async function runSuite({ name, wasm, opts, cases }, results) {
  const bytes = await env.wasm(wasm);
  const dom = env.dom();
  const { document } = dom;
  const $ = (sel, root = dom.rootEl) => root.querySelector(sel);
  const $$ = (sel, root = dom.rootEl) => [...root.querySelectorAll(sel)];
  const panics = [];
  let app = null;
  const t = { dom, document, $, $$, panics, get app() { return app; } };
  const all = [["init", async () => {
    app = env.track(await mount(bytes, dom.rootEl, {
      document, ...opts(dom),
      onPanic: (msg) => { panics.push(msg); throw new Error(`WASM panic: ${msg}`); },
    }));
    return env.size(bytes);
  }], ...cases];
  let stopped = null;
  for (const [label, fn] of all) {
    if (stopped !== null) { results.push({ suite: name, name: label, skip: true, detail: `not run: "${stopped}" failed` }); continue; }
    const f0 = app?.stats.flushes ?? 0, o0 = app?.stats.opCount ?? 0, t0 = performance.now();
    try {
      const detail = await fn(t);
      results.push({ suite: name, name: label, pass: true, ms: performance.now() - t0,
        flushes: app.stats.flushes - f0, ops: app.stats.opCount - o0, detail: detail ?? "" });
    } catch (err) {
      if (err instanceof Skip) { results.push({ suite: name, name: label, skip: true, detail: err.message }); continue; }
      results.push({ suite: name, name: label, pass: false, ms: performance.now() - t0, flushes: 0, ops: 0, detail: err.message });
      stopped = label;
    }
  }
  if (panics.length > 0) results.push({ suite: name, name: "no panics", pass: false, ms: 0, flushes: 0, ops: 0, detail: panics.join("; ") });
  env.cleanup();
}

suites.push(() => {
  function benchRow(tr) {
    const tdId = tr.firstChild, tdLbl = tdId.nextSibling, aSelect = tdLbl.firstChild, tdRem = tdLbl.nextSibling;
    return { idText: tdId.firstChild, aSelect, lblText: aSelect.firstChild, aRemove: tdRem.firstChild, spanRemove: tdRem.firstChild.firstChild };
  }

  let shellNodes = 0, rowStride = 0;
  return suite("Bench", "bench.wasm", () => ({}), [
    ["mount shell", ({ app, $ }) => {
      for (const id of ["run", "runlots", "add", "update", "clear", "swaprows", "tbody"]) assert($("#" + id)?.isConnected, `#${id}`);
      assert(app.stats.flushes === 1, `1 flush, got ${app.stats.flushes}`);
      assert(count($("#tbody")) === 0, "tbody empty");
      shellNodes = liveNodes(app);
    }],
    ["create 1,000 rows", ({ app, $ }) => {
      const f0 = app.stats.flushes;
      click($("#run"));
      const tbody = $("#tbody");
      assert(app.stats.flushes - f0 === 1 && count(tbody) === 1000, `rows ${count(tbody)}`);
      kids(tbody).forEach((tr, i) => {
        const { idText, lblText } = benchRow(tr);
        assert(idText.data === String(i + 1) && lblText.data.includes(" "), `row ${i}`);
      });
      rowStride = (liveNodes(app) - shellNodes) / 1000;
      assert(Number.isInteger(rowStride), `stride ${rowStride}`);
      return `${rowStride} nodes a row`;
    }],
    ["update every 10th (x16)", ({ app, $ }) => {
      const rows = kids($("#tbody"));
      const orig = rows.map((tr) => benchRow(tr).lblText.data);
      for (let r = 0; r < 16; r++) click($("#update"));
      rows.forEach((tr, i) => {
        const l = benchRow(tr).lblText.data;
        assert(l === (i % 10 === 0 ? orig[i] + " !!!".repeat(16) : orig[i]), `row ${i}: ${l}`);
      });
    }],
    ["select: 2 ops", ({ app, $ }) => {
      const rows = kids($("#tbody"));
      click(benchRow(rows[5]).aSelect);
      const o0 = app.stats.opCount;
      click(benchRow(rows[42]).aSelect);
      assert(app.stats.opCount - o0 === 2, `ops ${app.stats.opCount - o0}`);
      assert(rows.filter((r) => r.classList.contains("danger")).length === 1 && rows[42].classList.contains("danger"), "one danger row");
    }],
    ["swap rows: 2 moves", ({ app, $ }) => {
      const tbody = $("#tbody"), before = kids(tbody);
      const o0 = app.stats.opCount;
      click($("#swaprows"));
      const after = kids(tbody);
      assert(app.stats.opCount - o0 === 2, `ops ${app.stats.opCount - o0}`);
      assert(after[1] === before[998] && after[998] === before[1] && after[0] === before[0] && after[999] === before[999], "swapped nodes");
      for (const i of [998, 1]) {
        click(benchRow(kids(tbody)[i]).aSelect);
        assert(kids(tbody)[i].classList.contains("danger"), `select swapped row ${i}`);
      }
      click($("#swaprows"));
      assert(kids(tbody)[1] === before[1], "swapped back");
    }],
    ["remove a row; detached clicks do nothing", ({ app, $ }) => {
      const tbody = $("#tbody"), before = kids(tbody), tr = before[10];
      const { aRemove, spanRemove } = benchRow(tr);
      click(spanRemove);
      assert(count(tbody) === 999 && !tr.isConnected, "removed");
      kids(tbody).forEach((r, i) => assert(r === before[i < 10 ? i : i + 1], `row ${i} kept`));
      const f0 = app.stats.flushes;
      click(aRemove);
      assert(app.stats.flushes === f0 && count(tbody) === 999, "detached click ignored");
      for (const i of [998, 500, 10, 9, 0]) {
        click(benchRow(kids(tbody)[i]).aSelect);
        const danger = kids(tbody).filter((r) => r.classList.contains("danger"));
        assert(danger.length === 1 && danger[0] === kids(tbody)[i], `select row ${i} after removal`);
      }
    }],
    ["append 1,000", ({ app, $ }) => {
      const tbody = $("#tbody"), before = kids(tbody);
      click($("#add"));
      const after = kids(tbody);
      assert(after.length === 1999 && before.every((r, i) => after[i] === r), "kept");
      assert(benchRow(after[999]).idText.data === "1001" && benchRow(after[1998]).idText.data === "2000", "ids");
    }],
    ["replace 1,000; nodes released", ({ app, $ }) => {
      click($("#run"));
      const tbody = $("#tbody");
      assert(count(tbody) === 1000 && benchRow(tbody.firstChild).idText.data === "2001", "replaced");
      const disconnected = app.nodes.filter((n, i) => i > 0 && n != null && !n.isConnected).length;
      assert(disconnected === 0, `expected 0 disconnected nodes held, got ${disconnected}`);
      return `${liveNodes(app) - shellNodes} row nodes held, ${disconnected} stale`;
    }],
    ["create 10,000 in 1 flush", ({ app, $ }) => {
      const f0 = app.stats.flushes;
      click($("#runlots"));
      const tbody = $("#tbody");
      assert(app.stats.flushes - f0 === 1 && count(tbody) === 10000, "10k rows");
      assert(benchRow(tbody.firstChild).idText.data === "3001" && benchRow(tbody.lastChild).idText.data === "13000", "ids");
    }],
    ["clear; stress without growth", ({ app, $ }) => {
      const tbody = $("#tbody"), id = (x) => $("#" + x);
      click(id("clear"));
      assert(count(tbody) === 0, "cleared");
      const len = app.nodes.length;
      for (let round = 0; round < 10; round++) {
        click(id("run"));
        for (let k = 0; k < 10; k++) click(benchRow(tbody.firstChild).aRemove);
        click(id("add"));
        assert(count(tbody) === 1990, `round ${round}: ${count(tbody)}`);
        click(id("clear"));
      }
      assert(app.nodes.length === len, `node table grew ${len} → ${app.nodes.length}`);
      app.destroy();
    }],
  ]);
});

suites.push(() => {
  return suite("Dashboard", "dashboard.wasm", () => ({}), [
    ["components mounted", ({ $ }) => {
      const apples = $("#apples"), pears = $("#pears");
      assert(text($("h3", apples)) === "Apples" && text($("h3", pears)) === "Pears", "labels");
      assert($(".counter", apples).parentNode === apples, "counter in #apples");
      assert(text($(".count", apples)) === "0" && text($(".badge", apples)) === "0", "count, badge");
      assert(text($("#total")) === "0" && text($("#todo-count")) === "0", "totals");
    }],
    ["child messages → parent state", ({ $ }) => {
      const apples = $("#apples"), pears = $("#pears");
      click($(".inc", apples)); click($(".inc", apples));
      assert(text($(".count", apples)) === "2" && text($(".badge", apples)) === "2" && text($(".count", pears)) === "0", "apples 2");
      click($(".inc", pears));
      assert(text($("#total")) === "3", `total ${text($("#total"))}`);
    }],
    ["step from the parent", ({ $ }) => {
      const apples = $("#apples"), pears = $("#pears");
      click($("#big"));
      click($(".inc", pears));
      assert(text($(".count", pears)) === "11" && $(".badge", pears).classList.contains("big"), "step 10");
      assert(!$(".badge", apples).classList.contains("big"), "apples small");
      click($(".dec", pears));
      assert(text($(".count", pears)) === "1" && text($("#total")) === "3", "dec by 10");
    }],
    ["todo list component", ({ $, $$ }) => {
      const list = $("#list");
      typeInput($(".draft", list), "Ship components ✓"); click($(".add", list));
      typeInput($(".draft", list), "Write docs"); click($(".add", list));
      const items = $$("li", list);
      assert(items.length === 2 && text($("span", items[0])) === "Ship components ✓" && $(".draft", list).value === "", "2 added");
      assert(text($("#todo-count")) === "2", "count 2");
      toggleCheckbox($("input", items[1]), true);
      assert(items[1].classList.contains("done") && !items[0].classList.contains("done"), "toggled");
      click($(".rm", items[0]));
      const after = $$("li", list);
      assert(after.length === 1 && after[0] === items[1] && !items[0].isConnected && text($("#todo-count")) === "1" && text($("#total")) === "3", "removed");
    }],
    ["total, Show", ({ $ }) => {
      assert(text($("#total")) === "3" && $("#even-badge") == null, "initial");
      click($(".inc", $("#apples")));
      assert(text($("#total")) === "4" && $("#even-badge") != null, "even");
      click($(".inc", $("#apples")));
      assert(text($("#total")) === "5" && $("#even-badge") == null, "odd");
      click($(".dec", $("#apples")));
      assert(text($("#total")) === "4" && $("#even-badge") != null, "even again");
    }],
    ["an element's only text is its own text, rewritten in place", ({ $ }) => {
      const total = $("#total"), node = total.firstChild;
      click($(".inc", $("#apples")));
      assert(count(total) === 1 && total.firstChild === node && node.data === "5", "the same text node, with the new text");
      click($(".dec", $("#apples")));
    }],
    ["add todos (UTF-8)", ({ $ }) => {
      const list = $("ul", $("#list"));
      typeInput($(".draft", $("#list")), "Buy milk");
      click($(".add", $("#list")));
      const row1 = list.lastChild;
      typeInput($(".draft", $("#list")), "Ship café 🚀");
      click($(".add", $("#list")));
      assert(count(list) === 3 && kids(list)[1] === row1, "3 rows, earlier kept");
      assert($(".draft", $("#list")).value === "", "input cleared");
      assert(text($("span", list.lastChild)) === "Ship café 🚀", "UTF-8 title");
    }],
    ["sort: one move, then none", ({ app, $ }) => {
      const list = $("ul", $("#list")), before = kids(list);
      assert(before.length === 3, `rows ${before.length}`);
      toggleCheckbox($("input", before[0]), true);
      const o0 = app.stats.opCount;
      click($(".sort", $("#list")));
      const after = kids(list);
      assert(after[0] === before[1] && after[1] === before[2] && after[2] === before[0], "completed last");
      assert(app.stats.opCount - o0 === 1, `ops ${app.stats.opCount - o0}`);
      click($(".sort", $("#list")));
      assert(app.stats.opCount - o0 === 1, "sorted list untouched");
      toggleCheckbox($("input", after[2]), false);
      assert(!after[2].classList.contains("done"), "moved row still routes events");
      app.destroy();
    }],
  ]);
});

suites.push(() => {
  const within = (anc, el) => { for (let c = el; c; c = c.parentNode) if (c === anc) return true; return false; };
  let cols, col, titles, logText, panelCard, task;
  const { due: timeouts, run: fire, opts } = fakeTimers("setTimeout", "clearTimeout");
  return suite("Nested", "nested.wasm", () => opts, [
    ["slots filled, nested rows", ({ $, $$ }) => {
      cols = () => $$(".card", $("#board"));
      col = (i) => cols()[i];
      titles = (c) => $$(".title", c).map(text);
      logText = () => ($("#log") ? $$("li", $("#log")).map(text) : null);
      panelCard = () => $(".card", $(".panel"));
      const pc = panelCard(), header = $("header", pc);
      assert(text($("h3", pc)) === "Board" && within(header, $("#add-col")), "panel header");
      const kids = [];
      for (let c = header.firstChild; c; c = c.nextSibling) if (c.nodeType === 1) kids.push(c);
      assert(kids.findIndex((c) => within(c, $("#add-col"))) < kids.indexOf($(".fold", header)), "tools before fold");
      assert($(".intro", $(".card-body", pc)) != null && within($(".card-body", pc), $("#clicks")), "body slot");
      assert(cols().length === 1 && text($("h3", col(0))) === "Todo" && titles(col(0)).join("|") === "Write docs|Ship", "board");
      const lis = $$("li", col(0));
      assert(lis[1].classList.contains("done") && $(".check", lis[0]) == null && $(".check", lis[1]) != null, "done");
      assert($("#log") == null, "no log");
    }],
    ["handler in slot content", ({ $ }) => {
      click($("#add-col"));
      assert(text($("#clicks")) === "1" && cols().length === 2 && text($("h3", col(1))) === "Column 4", "column added");
      assert(JSON.stringify(logText()) === '["added column 4"]', `log ${logText()}`);
    }],
    ["row handlers in a row's slots", ({ $ }) => {
      click($(".add-task", col(1))); click($(".add-task", col(1)));
      assert(titles(col(1)).join("|") === "Task 5|Task 6" && titles(col(0)).length === 2, "tasks");
      click($(".rename", col(1)));
      assert(text($("h3", col(1))) === "Column 4!", "renamed");
    }],
    ["inner rows read the outer row", ({ $, $$ }) => {
      const li = $$("li", col(0))[0];
      click($(".title", li));
      assert(li.classList.contains("done") && $(".check", li) != null && $$("li", col(0))[0] === li, "toggled in place");
      assert(logText().at(-1) === "toggled task 2", logText().at(-1));
      click($(".title", li));
      assert(!li.classList.contains("done") && $(".check", li) == null, "back");
      click($(".rm", $$("li", col(0))[1]));
      assert(titles(col(0)).join("|") === "Write docs" && logText().at(-1) === "removed Ship (id 3)", logText().at(-1));
    }],
    ["keyed reverse moves rows", ({ $, $$ }) => {
      const before = $$("li", col(1));
      click($(".reverse", col(1)));
      const after = $$("li", col(1));
      assert(titles(col(1)).join("|") === "Task 6|Task 5" && after[0] === before[1] && after[1] === before[0], "moved");
    }],
    ["folded content comes back", ({ $ }) => {
      click($(".fold", col(1)));
      assert($(".card-body", col(1)) == null, "hidden");
      click($(".add-task", col(1)));
      click($(".fold", col(1)));
      assert(titles(col(1)).join("|") === "Task 6|Task 5|Task 7", `tasks ${titles(col(1))}`);
      click($(".fold", panelCard()));
      assert($("#clicks") == null, "panel folded");
      click($("#add-col"));
      click($(".fold", panelCard()));
      assert(text($("#clicks")) === "2" && cols().length === 3, "panel back");
    }],
    ["a row's own state: an editor", ({ app, $, $$ }) => {
      task = (c, title) => $$("li", col(c)).find((e) => text($(".title", e)) === title);
      const row = task(1, "Task 5"), log0 = logText().length;
      click($(".edit", row));
      assert($(".draft", row).value === "Task 5" && $(".edit", row) == null, "open on the title");
      assert($$(".draft", $("#board")).length === 1, "only in that row");
      const f0 = app.stats.flushes, o0 = app.stats.opCount;
      typeInput($(".draft", row), "Task five");
      assert(app.stats.flushes === f0 + 1 && app.stats.opCount - o0 <= 1, `typing: ${app.stats.opCount - o0} ops`);
      assert(logText().length === log0 && text($(".title", row)) === "Task 5", "the app has not heard");
    }],
    ["it moves with its row, and stays through the app's updates", ({ $, $$ }) => {
      const row = task(1, "Task 5"), at = $$("li", col(1)).indexOf(row);
      click($(".reverse", col(1)));
      assert(task(1, "Task 5") === row && $$("li", col(1)).indexOf(row) === 2 - at, "moved");
      assert($(".draft", row).value === "Task five" && $$(".draft", $("#board")).length === 1, "the draft went along");
      click($(".title", row));
      click($(".add-task", col(1)));
      click($(".rename", col(0)));
      assert(row.classList.contains("done") && $(".draft", row).value === "Task five", "kept");
    }],
    ["a save reaches the app, its timer the row", ({ app, $, $$ }) => {
      const row = task(1, "Task 5");
      click($(".save", row));
      assert(text($(".title", row)) === "Task five" && logText().at(-1) === "retitled task 5", logText().at(-1));
      assert($(".draft", row) == null && $(".edit", row) != null, "closed");
      assert($$(".saved", $("#board")).length === 1 && $(".saved", row) != null && timeouts.size === 1, "saved, for a moment");
      const f0 = app.stats.flushes, log0 = logText().length;
      fire();
      assert($(".saved", row) == null && app.stats.flushes === f0 + 1 && logText().length === log0, "the row's timer");
      click($(".edit", row)); typeInput($(".draft", row), "nope"); click($(".cancel", row));
      assert(text($(".title", row)) === "Task five" && logText().length === log0 && $(".saved", row) == null, "cancelled");
    }],
    ["a row that goes takes its state and its timer", ({ app, $, $$ }) => {
      const row = task(1, "Task 6");
      click($(".edit", row)); typeInput($(".draft", row), "Task six"); click($(".save", row));
      const pending = [...timeouts.values()];
      assert(pending.length === 1 && $(".saved", task(1, "Task six")) != null, "a timer running");
      click($(".rm", task(1, "Task six")));
      assert(timeouts.size === 0 && task(1, "Task six") == null, "cancelled with the row");
      const f0 = app.stats.flushes;
      pending[0].fn();
      assert(app.stats.flushes === f0, "a late report is dropped");
      click($(".edit", task(1, "Task 7")));
      click($(".fold", col(1))); click($(".fold", col(1)));
      assert($$(".draft", $("#board")).length === 0 && $(".edit", task(1, "Task 7")) != null, "a new row, a new state");
    }],
    ["two lists, two chip rows", ({ $, $$ }) => {
      const tasks = $$(".task", $("#backlog")).map(text);
      assert(tasks.join("|") === "- Write|- Ship", `tasks ${tasks}`);
      assert(text($(".count", $("#backlog"))) === "2" && text($(".count", $("#people"))) === "2", "counts");
      assert($$(".person").map(text).join("|") === "Ada|Lin", "people");
      assert($$(".chip", $("#chips1")).map(text).join("|") === "Ada|Lin" && $$(".chip", $("#chips2")).length === 2, "chips");
      assert($(".empty", $("#backlog")) == null, "not empty");
    }],
    ["rows' handlers read the row", ({ $, $$ }) => {
      const done = () => $$(".task", $("#backlog")).map((e) => (e.classList.contains("done") ? "y" : "n")).join("");
      click($$(".toggle", $("#backlog"))[0]);
      assert(done() === "yy", done());
      click($$(".toggle", $("#backlog"))[1]);
      assert(done() === "yn", done());
      click($$(".person")[1]);
      assert(text($("#last")) === "hi Lin", text($("#last")));
    }],
    ["rows read the app's state", ({ $, $$ }) => {
      click($("#mark"));
      assert($$(".task", $("#backlog")).map(text).join("|") === "* Write|* Ship", "mark");
    }],
    ["added and cleared", ({ $, $$ }) => {
      click($("#add"));
      assert($$(".task", $("#backlog")).map(text).join("|") === "* Write|* Ship|* Task 3" && text($(".count", $("#backlog"))) === "3", "added");
      click($("#clear"));
      assert($$(".task", $("#backlog")).length === 0 && text($(".empty", $("#backlog"))) === "No tasks" && $(".empty", $("#people")) == null, "cleared");
    }],
    ["lists in a list's rows", ({ $, $$ }) => {
      assert($$(".member").map(text).join("|") === "A*Ada|B*Lin|B*Max", $$(".member").map(text).join("|"));
      click($$(".member")[2]);
      assert(text($("#last")) === "group 2 member 3", text($("#last")));
      assert($$(".e", $("#each")).map(text).join("|") === "Ada|Lin", "each");
    }],
    ["events from a generic component", ({ $, $$ }) => {
      click($$(".chip", $("#chips1"))[0]);
      assert(text($("#last")) === "chose 1", text($("#last")));
      click($$(".chip", $("#chips2"))[1]);
      assert(text($("#last")) === "chose 2", text($("#last")));
    }],
    ["unkeyed list (log)", ({ app, $ }) => {
      assert(logText().length === 13, `log ${logText()}`);
      click($("#clear-log"));
      assert($("#log") == null, "cleared");
      click($(".add-task", col(2)));
      assert(JSON.stringify(logText()) === '["added task 10"]', `log ${logText()}`);
      const row = task(2, "Task 10");
      click($(".edit", row)); click($(".save", row));
      assert(timeouts.size === 1, "a timer running");
      app.destroy();
      assert(timeouts.size === 0, "stopped with the app");
    }],
  ]);
});

suites.push(() => {
  let names, node, nameEl, depth, fold, actives, onames, olActive;
  return suite("Tree", "tree.wasm", () => ({}), [
    ["nested items, depths, folds", ({ $, $$ }) => {
      names = () => $$(".name").map(text).join("|");
      node = (n) => $$(".name").find((e) => text(e) === n)?.parentNode ?? null;
      nameEl = (n) => $(".name", node(n));
      depth = (n) => node(n).getAttribute("data-depth");
      fold = (n) => { for (let c = node(n).firstChild; c; c = c.nextSibling) if (c.nodeType === 1 && c.classList.contains("fold")) return c; return null; };
      actives = () => $$(".node").filter((e) => e.classList.contains("active")).map((e) => text($(".name", e))).join("|");
      onames = () => $$(".oname", $("#outline")).map(text).join("|");
      olActive = () => $$(".ol", $("#outline")).filter((e) => e.classList.contains("active")).map((e) => text($(".oname", e))).join("|");
      assert(names() === "src|main.lean|util|a.lean|b.lean|README.md", names());
      assert(["src", "main.lean", "util", "a.lean", "b.lean", "README.md"].map(depth).join("") === "011220", "depths");
      assert(fold("src") && fold("util") && !fold("a.lean") && !fold("README.md") && actives() === "", "folds");
    }],
    ["pick at depth 2", ({ $ }) => {
      click(nameEl("a.lean"));
      assert(text($("#last")) === "a.lean" && text($("#sel")) === "4" && actives() === "a.lean", actives());
      click(nameEl("src"));
      assert(text($("#sel")) === "1" && actives() === "src", actives());
    }],
    ["fold and unfold", ({ $ }) => {
      click(fold("util"));
      assert(names() === "src|main.lean|util|README.md" && text(fold("util")) === "+", names());
      click(fold("util"));
      assert(names() === "src|main.lean|util|a.lean|b.lean|README.md", names());
      click(nameEl("b.lean"));
      assert(actives() === "b.lean", actives());
    }],
    ["new grandchild keeps the fold", ({ $ }) => {
      click(fold("util"));
      click($("#add"));
      assert(text(fold("util")) === "+" && node("f7.lean") == null, "still folded");
      click(fold("util"));
      assert(names() === "src|main.lean|util|a.lean|b.lean|f7.lean|README.md" && depth("f7.lean") === "2", names());
      click(nameEl("f7.lean"));
      assert(text($("#sel")) === "7", "picked");
    }],
    ["a view in its own list's rows", () => {
      assert(onames() === "top|src|main.lean|util|a.lean|b.lean|f7.lean|README.md" && olActive() === "f7.lean", onames());
      click(nameEl("a.lean"));
      assert(olActive() === "a.lean", olActive());
    }],
    ["contexts reach items however they come to be", ({ app }) => {
      click(nameEl("a.lean"));
      click(fold("util")); click(fold("util"));
      assert(actives() === "a.lean" && depth("a.lean") === "2" && depth("f7.lean") === "2", `${actives()} at ${depth("a.lean")}`);
      click(fold("src")); click(fold("src"));
      assert(actives() === "a.lean" && ["src", "main.lean", "util", "a.lean"].map(depth).join("") === "0112", "after src came back");
      const o0 = app.stats.opCount;
      click(nameEl("b.lean"));
      assert(actives() === "b.lean" && olActive() === "b.lean" && app.stats.opCount - o0 <= 6, `a pick: ${app.stats.opCount - o0} ops`);
    }],
    ["a reader takes only what concerns it", ({ app, $ }) => {
      const o0 = app.stats.opCount;
      click(nameEl("main.lean"));
      assert(actives() === "main.lean" && app.stats.opCount - o0 === 6 && !$("#pinned").classList.contains("active"),
        `a pick: ${actives()}, ${app.stats.opCount - o0} ops`);
      click(nameEl("README.md"));
      assert(text($("#pinned")) === "src" && !$("#pinned").classList.contains("active"), "pinned src");
      const o1 = app.stats.opCount;
      click($("#pin"));
      assert(text($("#pinned")) === "README.md" && $("#pinned").classList.contains("active") && app.stats.opCount - o1 === 2,
        `pinned README.md: ${app.stats.opCount - o1} ops`);
      click($("#pin"));
      assert(text($("#pinned")) === "src" && !$("#pinned").classList.contains("active"), "pinned src again");
      click(nameEl("src"));
      assert(actives() === "src" && $("#pinned").classList.contains("active"), "src picked");
    }],
    ["marks add to the selection", ({ app, $ }) => {
      click($("#mark"));
      assert(actives() === "src", actives());
      const o0 = app.stats.opCount;
      click(nameEl("a.lean"));
      assert(actives() === "src|a.lean" && $("#pinned").classList.contains("active") && app.stats.opCount - o0 === 5,
        `a pick beside a mark: ${actives()}, ${app.stats.opCount - o0} ops`);
      click($("#mark")); click(nameEl("b.lean"));
      assert(actives() === "src|a.lean|b.lean", actives());
      click(nameEl("src")); click($("#mark"));
      assert(actives() === "src|a.lean", actives());
      click(nameEl("README.md"));
      assert(actives() === "a.lean|README.md" && !$("#pinned").classList.contains("active"), actives());
      click(fold("src")); click(fold("src"));
      assert(actives() === "a.lean|README.md", actives());
      click(nameEl("a.lean")); click($("#mark")); click(nameEl("src"));
      assert(actives() === "src", actives());
    }],
    ["a whole reader sees a count that stays above zero", ({ $ }) => {
      const tally = () => text($("#tally"));
      assert(tally() === "0", tally());
      click(nameEl("README.md"));
      assert(tally() === "1", tally());
      click($("#mark"));
      assert(tally() === "2", `marked: ${tally()}`);
      click($("#mark"));
      assert(tally() === "1", `unmarked: ${tally()}`);
    }],
    ["a note reaches the item it is for", ({ app, $, $$ }) => {
      const noted = () => $$(".node").filter((e) => text($(".note", e)) !== "").map((e) => `${text($(".name", e))}:${text($(".note", e))}`).join("|");
      assert(noted() === "", noted());
      click(nameEl("main.lean"));
      const o0 = app.stats.opCount;
      click($("#touch"));
      assert(noted() === "main.lean:M" && app.stats.opCount - o0 === 1, `a note: ${noted()}, ${app.stats.opCount - o0} ops`);
      click(nameEl("f7.lean")); click($("#touch"));
      assert(noted() === "main.lean:M|f7.lean:M", noted());
      const o1 = app.stats.opCount;
      click($("#touch"));
      assert(noted() === "main.lean:M|f7.lean:M" && app.stats.opCount === o1, `the same note: ${app.stats.opCount - o1} ops`);
      click(fold("util")); click(fold("util"));
      assert(noted() === "main.lean:M|f7.lean:M", noted());
      const o2 = app.stats.opCount;
      click($("#save"));
      assert(noted() === "" && app.stats.opCount - o2 === 2, `saved: ${noted()}, ${app.stats.opCount - o2} ops`);
      click($("#touch"));
      assert(noted() === "f7.lean:M", noted());
    }],
    ["dropping a subtree", ({ app, $ }) => {
      click($("#drop"));
      assert(names() === "README.md" && onames() === "top|README.md", names());
      click(nameEl("README.md"));
      assert(actives() === "README.md", actives());
      app.destroy();
    }],
  ]);
});

suites.push(() => {
  const { due: intervals, run: tickAll, opts } = fakeTimers("setInterval", "clearInterval", true);
  const enter = (el, value, key = "Enter") => { el.value = value; fire(el, "keydown", { key }); };
  const rows = (dom) => [...dom.rootEl.querySelectorAll(".label")];
  const widgets = [];
  const widget = (el, v, o) => {
    widgets.push(`start ${v}`);
    o.emit(el, "widget", [v * 10 + 1]);
    return { update: (x) => { widgets.push(`update ${x}`); o.emit(el, "widget", [x * 10 + 1]); }, destroy: () => widgets.push("stop") };
  };
  const logged = (what) => widgets.filter((w) => w.startsWith(what)).length;
  const readCalls = [];
  let boxWidth = 0;
  const reads = Object.fromEntries(Object.entries({ ...stdReads, stamp: (e, el) => [el.className, 7] })
    .map(([name, f]) => [name, (...a) => { readCalls.push(name); return f(...a); }]));
  return suite("Interop", "interop.wasm", () => ({ ...opts, uses: { widget }, reads }), [
    ["no timers yet", async ({ $, dom }) => {
      await env.frame();
      boxWidth = $(".box").getBoundingClientRect().width;
      assert(text($(".width")) === "0" && text($(".total")) === "0" && intervals.size === 0 && rows(dom).length === 0, "initial");
    }],
    ["other keys never reach Lean", ({ app, $, dom }) => {
      const f0 = app.stats.flushes;
      enter($(".name"), "a", "a");
      enter($(".name"), "ab", "Shift");
      assert(app.stats.flushes === f0 && rows(dom).length === 0, "0 flushes");
    }],
    ["Enter: a row, its timer, focus", ({ $, dom }) => {
      enter($(".name"), "first");
      $(".name").blur();
      enter($(".name"), "second");
      assert(rows(dom).length === 2 && text(rows(dom)[0]) === "first: 0", text(rows(dom)[0]));
      assert(intervals.size === 2 && [...intervals.values()].every((t) => t.ms === 1000), "a 1 s timer per row");
      assert(text($(".focuses")) === "2", `focuses ${text($(".focuses"))}`);
    }],
    ["timer ticks update rows and the total", ({ $, dom }) => {
      tickAll(); tickAll();
      assert(text($(".total")) === "4" && text(rows(dom)[1]) === "second: 2", text($(".total")));
    }],
    ["measure reports a size", ({ $ }) => {
      $(".box").getBoundingClientRect = () => ({ width: 120.5, height: 30, x: 0, y: 0, left: 0, top: 0, right: 120.5, bottom: 30 });
      click($(".measure"));
      assert(text($(".width")) === "120.5", `width ${text($(".width"))}`);
    }],
    ["removing a row stops its timer", ({ $, dom }) => {
      click($(".remove"));
      assert(rows(dom).length === 1 && intervals.size === 1, `intervals ${intervals.size}`);
      tickAll();
      assert(text($(".total")) === "5" && text(rows(dom)[0]) === "second: 3", "remaining row ticks");
    }],
    ["clearing rows stops their timers", ({ $, $$ }) => {
      click($(".add-ping")); click($(".add-ping"));
      for (const li of $$(".pinger")) click($("button", li));
      assert(intervals.size === 3, `intervals ${intervals.size}`);
      tickAll();
      assert(text($(".pinged")) === "2", `pinged ${text($(".pinged"))}`);
      click($(".clear-pings"));
      assert($$(".pinger").length === 0 && intervals.size === 1, `intervals ${intervals.size}`);
    }],
    ["a directive per row: started, updated, answering by event", ({ $ }) => {
      assert(logged("start") === 2 && logged("stop") === 1 && widgets[2] === "update 1" && widgets.at(-1) === "update 4", widgets.join(", "));
      tickAll();
      assert(widgets.at(-1) === "update 5" && text($(".said")) === "2:51", `said ${text($(".said"))}`);
    }],
    ["use:focus focuses the row being edited", ({ app, $, $$ }) => {
      const f0 = app.stats.flushes;
      click($(".edit"));
      assert(text($(".row-focus")) === "2" && text($(".focuses")) === "2", `row ${text($(".row-focus"))}`);
      assert(app.stats.flushes === f0 + 2, "the click, then the focus it caused");
      assert($$(".field").length === 1, "one field");
    }],
    ["use:measure sent the box's size once mounted", ({ $ }) => {
      assert(Math.abs(Number(text($(".box-w"))) - boxWidth) < 0.01, `box ${text($(".box-w"))}, measured ${boxWidth}`);
    }],
    ["a drop's files, read by name, then their text; keys in a msg arm cancel nothing", async ({ $ }) => {
      const items = () => { const out = []; for (let li = $(".files").firstChild; li !== null; li = li.nextSibling) out.push(text(li)); return out.join("|"); };
      const ok = fire($(".drop"), "drop", { files: [["a.txt", "abc"], ["b.txt", "xy"]] });
      assert(!ok, "default prevented");
      assert(items() === "a.txt|b.txt", `names first: ${items()}`);
      await settle();
      assert(items() === "a.txt: abc|b.txt: xy", items());
    }],
    ["a paste's text and a scroll position, read by name", ({ $ }) => {
      $(".scroller").scrollTop = 120;
      fire($(".scroller"), "scroll");
      assert(text($(".scroll-y")) === "120", `scroll ${text($(".scroll-y"))}`);
      fire($(".paste"), "paste", { text: "pasted!" });
      assert(text($(".pasted")) === "pasted!", `pasted ${text($(".pasted"))}`);
    }],
    ["multi-handler keydown.escape + keyword attr `open`", ({ $ }) => {
      assert(text($(".escapes")) === "0" && !$(".more").hasAttribute("open"), "closed initially");
      enter($(".name"), "", "Escape");
      assert(text($(".escapes")) === "1" && $(".more").hasAttribute("open"), "escaped opened details");
    }],
    ["component-scoped focus selector", ({ $ }) => {
      click($(".box-go", $("#fbox-b")));
      assert(text($(".box-n", $("#fbox-a"))) === "0" && text($(".box-n", $("#fbox-b"))) === "1", "scoped to fbox-b");
      click($(".box-go", $("#fbox-a")));
      assert(text($(".box-n", $("#fbox-a"))) === "1" && text($(".box-n", $("#fbox-b"))) === "1", "scoped to fbox-a");
    }],
    ["keyed <Mount component> remounts fresh in 1 flush", ({ app, $ }) => {
      assert(text($(".kkey")) === "1" && text($(".kval")) === "0", "key 1, val 0");
      click($(".kinc")); click($(".kinc"));
      assert(text($(".kval")) === "2", "incremented");
      const f0 = app.stats.flushes;
      click($(".next-key"));
      assert(app.stats.flushes === f0 + 1, `1 flush, got ${app.stats.flushes - f0}`);
      assert(text($(".kkey")) === "2" && text($(".kval")) === "0", "remounted fresh");
    }],
    ["a bulk clear stops the last row's directive", ({ $, dom }) => {
      click($(".remove"));
      assert(rows(dom).length === 0 && logged("stop") === 2, widgets.join(", "));
    }],
    ["a handler that reads nothing: no reader, no getBoundingClientRect", ({ $ }) => {
      let proto = Object.getPrototypeOf($(".kinc"));
      while (!Object.hasOwn(proto, "getBoundingClientRect")) proto = Object.getPrototypeOf(proto);
      const rect = proto.getBoundingClientRect;
      let rects = 0;
      proto.getBoundingClientRect = function () { rects++; return rect.call(this); };
      try {
        readCalls.length = 0;
        const n = Number(text($(".kval")));
        click($(".kinc"));
        fire($(".pos"), "click", { clientX: 5, clientY: 5 });
        assert(Number(text($(".kval"))) === n + 1, "clicked");
        assert(readCalls.length === 0 && rects === 0, `readers [${readCalls}], ${rects} rects`);
      } finally { proto.getBoundingClientRect = rect; }
    }],
    ["x and y: one getBoundingClientRect", ({ $ }) => {
      let rects = 0;
      $(".pos").getBoundingClientRect = () => { rects++; return { left: 10, top: 15, width: 100, height: 100 }; };
      readCalls.length = 0;
      fire($(".pos"), "pointerdown", { clientX: 30, clientY: 40 });
      assert(text($(".pos")) === "20,25", `pos ${text($(".pos"))}`);
      assert(rects === 1 && readCalls.sort().join() === "x,y", `readers [${readCalls}], ${rects} rects`);
    }],
    ["the app's own reader, read by name", ({ $ }) => {
      click($(".stamp"));
      assert(text($(".stamp")) === "stamp:7", `stamp ${text($(".stamp"))}`);
    }],
    ["an event kept past its end reads nothing", ({ $ }) => {
      typeInput($(".keep"), "hello");
      assert(text($(".kept-now")) === "hello", `now ${text($(".kept-now"))}`);
      readCalls.length = 0;
      click($(".show-kept"));
      assert(text($(".kept-later")) === "[|false|0|0|0]", `later ${text($(".kept-later"))}`);
      assert(readCalls.length === 0, `readers [${readCalls}]`);
    }],
    ["a <Show> that holds only a component adds no element", ({ $ }) => {
      if ($("#fbox-c") == null) click($(".next-key"));
      const box = $("#fbox-c");
      assert(box != null && box.parentNode === $("#fbox-a").parentNode, "mounted in place, with nothing around it");
      click($(".box-go", box));
      assert(text($(".box-n", box)) === "1", "its events reach it");
      click($(".next-key"));
      assert($("#fbox-c") == null, "gone when the condition stops holding");
    }],
    ["keys whose hashes collide are still matched by key", ({ app, $ }) => {
      const ul = $(".clash"), before = kids(ul), o0 = app.stats.opCount;
      click($(".rot-clash"));
      const after = kids(ul);
      assert(after.map(text).join("") === "312", `order ${after.map(text).join("")}`);
      assert(after[0] === before[2] && after[1] === before[0] && after[2] === before[1], "the same rows, moved");
      assert(app.stats.opCount - o0 === 1, `ops ${app.stats.opCount - o0}`);
    }],
    ["fragment rows: <dt>/<dd> pairs with nothing around them, reordered, removed, cleared", ({ $, $$ }) => {
      const dl = $(".terms"), tags = () => kids(dl).map((n) => tag(n) ?? n.nodeType).join(" ");
      const hit = () => text($(".hit"));
      assert(tags() === "DT DD DT DD DT DD" && text(dl) === "adef of abdef of bcdef of c", tags());
      click($$("dd", dl)[1]); assert(hit() === "dd 2", hit());
      click($$("dt", dl)[2]); assert(hit() === "dt 3", hit());
      const [dt1, dd1] = [$$("dt", dl)[0], $$("dd", dl)[0]];
      click($(".rev-terms"));
      assert(tags() === "DT DD DT DD DT DD" && text(dl) === "cdef of cbdef of badef of a", text(dl));
      assert(dl.lastChild === dd1 && dd1.previousSibling === dt1, "the pair moved together");
      click($$("dt", dl)[0]); assert(hit() === "dt 3", hit());
      click(dd1); assert(hit() === "dd 1", hit());
      click($(".rot-terms"));
      assert(tags() === "DT DD DT DD DT DD" && text(dl) === "bdef of badef of acdef of c", text(dl));
      click($$("dd", dl)[2]); assert(hit() === "dd 3", hit());
      click($$("dt", dl)[1]); assert(hit() === "dt 1", hit());
      click($(".rot-terms")); click($(".rot-terms"));
      assert(text(dl) === "cdef of cbdef of badef of a", text(dl));
      click($(".drop-term"));
      assert(tags() === "DT DD DT DD" && text(dl) === "cdef of cadef of a", text(dl));
      click($$("dd", dl)[1]); assert(hit() === "dd 1", hit());
      click($(".clear-terms"));
      assert(count(dl) === 0, `cleared: ${tags()}`);
      click($(".reset-terms"));
      assert(tags() === "DT DD DT DD DT DD" && text(dl) === "adef of abdef of bcdef of c", tags());
      click($$("dt", dl)[1]); assert(hit() === "dt 2", hit());
    }],
    ["rows of text, and of SVG elements", ({ $ }) => {
      const p1 = $(".plain1"), p2 = $(".plain2"), svg = $(".dots");
      assert(p1.textContent === "abc" && count(p1) === 3 && kids(p1).every((n) => n.nodeType === 3), "text rows");
      assert(p2.textContent === "a;b;c;" && count(p2) === 9, `${p2.textContent} ${count(p2)}`);
      assert(kids(svg).map(tag).join() === "CIRCLE,TEXT,CIRCLE,TEXT,CIRCLE,TEXT" && kids(svg).every(env.svgNS), "svg pairs, in the SVG namespace");
      click($(".rev-terms"));
      assert(p1.textContent === "cba" && p2.textContent === "c;b;a;" && svg.textContent === "cba", p2.textContent);
      click($(".drop-term"));
      assert(p1.textContent === "ca" && p2.textContent === "c;a;" && count(p2) === 6 && count(svg) === 4, p2.textContent);
      click($(".reset-terms"));
      assert(p1.textContent === "abc" && p2.textContent === "a;b;c;" && svg.textContent === "abc", p2.textContent);
    }],
    ["a <Show> body of text, an empty one, and one that is a list", ({ $, $$ }) => {
      const maybe = $(".maybe"), empty = $(".empty-show"), host = $(".frag-host");
      assert(count(maybe) === 0 && count(empty) === 0 && $$(".direct").length === 0, "hidden");
      click($(".flag"));
      assert(count(maybe) === 1 && maybe.firstChild.nodeType === 3 && text(maybe) === "yes", "text, no element");
      assert(count(empty) === 1 && empty.firstChild.nodeType === 8, "an empty body is one marker comment");
      const direct = $$(".direct");
      assert(direct.length === 3 && direct.every((a) => a.parentNode === host), "the list's rows are in the page where the <Show> is");
      click(direct[2]); assert(text($(".hit")) === "direct 3", text($(".hit")));
      const both = $(".both");
      assert(count(both) === 0, "inner condition off");
      click($(".mode1"));
      assert(count(both) === 1 && both.firstChild.nodeType === 3 && text(both) === "both", `both: ${count(both)}`);
      click($(".flag")); assert(count(both) === 0, "outer off");
      click($(".flag")); click($(".mode0")); assert(count(both) === 0, "inner off");
      click($(".rev-terms"));
      click($$(".direct")[0]); assert(text($(".hit")) === "direct 3", text($(".hit")));
      click($(".reset-terms"));
      click($(".flag"));
      assert(count(maybe) === 0 && count(empty) === 0 && $$(".direct").length === 0, "hidden again");
    }],
    ["regions at the top level of fragment rows, nested: events routed at each depth", ({ $, $$ }) => {
      const nest = $(".nest"), hit = () => text($(".hit"));
      const clickAll = (sel, root = nest) => $$(sel, root).map((el) => { click(el); return hit(); }).join(", ");
      assert(clickAll("h4") === "group 1, group 2" && clickAll(".it") === "item 1.1, item 1.2, item 2.3", clickAll(".it"));
      click($(".open-y")); click($(".open-g1"));
      assert(clickAll(".deep") === "deep 1.2" && clickAll(".foot") === "foot 1", clickAll(".deep"));
      assert($$("*", nest).every((el) => el.parentNode === nest), "no element around anything");
      click($(".rev-items"));
      assert(text(nest) === "g1ydeepxfootg2z", text(nest));
      assert(clickAll(".it") === "item 1.2, item 1.1, item 2.3" && clickAll(".deep") === "deep 1.2", clickAll(".it"));
      click($(".rev-groups"));
      assert(text(nest) === "g2zg1ydeepxfoot", text(nest));
      assert(clickAll("h4") === "group 2, group 1" && clickAll(".it") === "item 2.3, item 1.2, item 1.1", clickAll(".it"));
      assert(clickAll(".deep") === "deep 1.2" && clickAll(".foot") === "foot 1", clickAll(".foot"));
      click($(".open-g2"));
      assert(clickAll(".foot") === "foot 2, foot 1", clickAll(".foot"));
      const ul = $(".marked");
      assert($$(".mk", ul).every((li) => li.parentNode === ul) && clickAll(".mk", ul) === "mk 2, mk 1", clickAll(".mk", ul));
      click($(".rev-groups"));
      assert(clickAll(".mk", ul) === "mk 1, mk 2", clickAll(".mk", ul));
      click($(".open-g1")); click($(".open-g2")); click($(".open-y"));
      assert($$(".mk", ul).length === 0 && $$(".foot", nest).length === 0 && $$(".deep", nest).length === 0, "closed");
      assert(count(ul) === 2 && kids(ul).every((n) => n.nodeType === 8), "a closed <Show> row is one comment");
      click($(".open-g2"));
      assert(kids(ul)[0].nodeType === 8 && kids(ul)[1].className === "mk" && count(ul) === 2, "opened in its row's place");
      click($(".rev-groups"));
      assert(kids(ul)[0].className === "mk" && clickAll(".mk", ul) === "mk 2", "moves with its row");
      click($(".open-g2"));
      click($(".rev-groups"));
    }],
    ["<For> rows that are a lone <Match>: no wrapper, arms swap in place, a component arm, no match", ({ $, $$ }) => {
      const ol = $(".kinds"), hit = () => text($(".hit"));
      const shape = () => kids(ol).map((n) => n.nodeType === 8 ? "#" : n.nodeType === 3 ? n.data : n.className).join("|");
      assert(shape() === "#|kc", `closed g1 shows nothing, closed g2 its arm: ${shape()}`);
      click($(".kc", ol)); assert(hit() === "kc 2", hit());
      click($(".open-g2"));
      assert(shape() === "#|kd|!", `g2's arm replaced where it was: ${shape()}`);
      click($(".kd", ol)); assert(hit() === "kd 2", hit());
      const n0 = intervals.size;
      click($(".open-g1"));
      assert(shape() === "ticks |tk-n|tk-go|kd|!", `the component in g1's place: ${shape()}`);
      click($(".tk-go", ol));
      assert(intervals.size === n0 + 1, `timer ${intervals.size}`);
      tickAll();
      assert(text($(".tk-n", ol)) === "1", text($(".tk-n", ol)));
      click($(".rev-groups"));
      assert(shape() === "kd|!|ticks |tk-n|tk-go", `rows move whole: ${shape()}`);
      click($(".kd", ol)); assert(hit() === "kd 2", hit());
      tickAll();
      assert(text($(".tk-n", ol)) === "2", "the component keeps its state when moved");
      click($(".open-g1"));
      assert(shape() === "kd|!|#" && intervals.size === n0, `the component gone, its timer stopped: ${shape()}`);
      click($(".rev-groups")); click($(".open-g2"));
      assert(shape() === "#|kc", shape());
      click($(".kc", ol)); assert(hit() === "kc 2", hit());
    }],
    ["a <Match> of a template arm and a lone component arm, neither wrapped", ({ $ }) => {
      const host = $(".frag-host");
      assert($(".m0").parentNode === host && $(".m0").nextSibling.data === " and text", "template arm in place");
      click($(".m0")); assert(text($(".hit")) === "m0", text($(".hit")));
      const n0 = intervals.size;
      click($(".mode1"));
      assert($(".m0") == null && !host.textContent.includes(" and text"), "arm 0 gone");
      const n = $(".tk-n");
      assert(n.parentNode === host && n.previousSibling.data === "ticks ", "the component's fragment in place");
      click($(".tk-go"));
      assert(intervals.size === n0 + 1, `timer ${intervals.size}`);
      tickAll(); tickAll();
      assert(text($(".tk-n")) === "2", `ticks ${text($(".tk-n"))}`);
      click($(".mode0"));
      assert($(".tk-n") == null && !host.textContent.includes("ticks ") && intervals.size === n0, "gone, timer stopped");
      assert($(".m0").parentNode === host, "arm 0 back");
    }],
    ["a keyed view of two elements remounts whole", ({ app, $, $$ }) => {
      const [a, b] = [$(".kf"), $(".kf2")];
      assert(text(a) === "1" && a.nextSibling === b && a.parentNode === $(".frag-host"), "two elements in place");
      click(b); assert(text($(".hit")) === "kf 1", text($(".hit")));
      const f0 = app.stats.flushes;
      click($(".next-frag"));
      assert(app.stats.flushes === f0 + 1 && !a.isConnected && !b.isConnected, "the old pair is gone");
      assert($$(".kf").length === 1 && $$(".kf2").length === 1 && text($(".kf")) === "2" && $(".kf").nextSibling === $(".kf2"), "one fresh pair");
      assert($(".kf2").nextSibling.nodeType === 8 && $(".kf2").nextSibling.nextSibling === $(".hit"), "where it was");
      click($(".kf2")); assert(text($(".hit")) === "kf 2", text($(".hit")));
      click($(".next-frag"));
      click($(".kf2")); assert(text($(".hit")) === "kf 3" && $$(".kf").length === 1, text($(".hit")));
    }],
    ["a list is left alone while its items and what its rows read from outside stay", ({ app, $ }) => {
      const o0 = app.stats.opCount, e0 = Number(text($(".escapes")));
      enter($(".name"), "", "Escape");
      assert(text($(".escapes")) === String(e0 + 1) && app.stats.opCount - o0 === 1, `an unrelated change works out no row part (ops ${app.stats.opCount - o0})`);
      const o1 = app.stats.opCount;
      click($(".reshift"));
      const fs = kids($(".clash")).map((li) => li.getAttribute("data-f")).join(",");
      assert(app.stats.opCount - o1 === 3 && fs === "4,2,3", `what the rows read changed: each row's part is worked out (ops ${app.stats.opCount - o1}, ${fs})`);
    }],
    ["JsRef bridge: calls, objects, constructors, DOM, errors, Value JsRef, and RC drop", ({ app, $ }) => {
      const liveRefs = () => app.refs.slice(1).filter((r) => r !== undefined).length;
      assert(liveRefs() === 0, `initially 0 live refs, got ${liveRefs()}`);
      click($(".js-run"));
      assert(text($(".js-out")) === '42|{"a":1,"b":"hi"}|true/true|20|99/true/object/true|caught|BUTTON/click/true',
        `unexpected jsOut: ${text($(".js-out"))}`);
      assert(liveRefs() === 1, `expected 1 live ref (jsHeld), got ${liveRefs()}`);
      assert($(".js-box").jsObj?.tag === "from-lean", `jsObj property: ${JSON.stringify($(".js-box").jsObj)}`);
      const cap1 = app.refs.length;
      click($(".js-drop"));
      assert(text($(".js-out")) === "dropped" && liveRefs() === 0 && $(".js-box").jsObj === null,
        `after drop: live=${liveRefs()}, jsObj=${$(".js-box").jsObj}`);
      click($(".js-run"));
      assert(liveRefs() === 1 && app.refs.length === cap1, `reused slots: len ${app.refs.length} vs ${cap1}`);
      click($(".js-drop"));
      assert(liveRefs() === 0, `dropped again: live=${liveRefs()}`);
    }],
    ["destroy stops everything", ({ app, $ }) => {
      enter($(".name"), "third");
      assert(logged("start") === 3, "a third widget");
      app.destroy();
      assert(intervals.size === 0, `intervals ${intervals.size}`);
      assert(logged("stop") === 3, widgets.join(", "));
    }],
  ]);
});

suites.push(() => {
  const at = (x, y) => { const r = canvas().getBoundingClientRect(); return { clientX: r.left + x, clientY: r.top + y }; };
  const whole = (dom) => {
    const r = canvas().getBoundingClientRect(), dx = Math.ceil(r.left) - r.left, dy = Math.ceil(r.top) - r.top, st = dom.body.style;
    if (dx !== 0 || dy !== 0) {
      st.position = "relative";
      st.left = `${(parseFloat(st.left) || 0) + dx}px`;
      st.top = `${(parseFloat(st.top) || 0) + dy}px`;
    }
    const q = canvas().getBoundingClientRect();
    assert(Number.isInteger(q.left) && Number.isInteger(q.top), `canvas at ${q.left}, ${q.top}: not whole pixels`);
  };
  const pointer = (el, type, x, y, extra = {}) =>
    fire(el, type, { ...at(x, y), buttons: type === "pointerup" ? 0 : 1, pointerId: 1, ...extra });
  let tools, activeTool, shapes, canvas, key, visible, first;
  return suite("Whiteboard", "whiteboard.wasm", (dom) => ({ globalTarget: dom.docRoot }), [
    ["SVG canvas, toolbar, status", ({ $, $$, dom }) => {
      tools = () => $$(".tool");
      activeTool = () => tools().filter((b) => b.classList.contains("active")).map(text).join();
      shapes = () => $$(".shape");
      canvas = () => $("#canvas");
      key = (k, extra = {}) => fire(dom.body, "keydown", { key: k, ...extra });
      visible = (el) => el.getAttribute("display") !== "none";
      assert(tag(canvas()) === "SVG" && env.svgNS(canvas()) && tools().length === 6 && activeTool() === "Select", activeTool());
      assert(text($("#count")) === "0" && text($("#zoom")) === "100", "status");
      assert($("#camera").getAttribute("transform") === "translate(0 0) scale(1)", $("#camera").getAttribute("transform"));
    }],
    ["tools by click and key", () => {
      click(tools()[3]);
      assert(activeTool() === "Rect", activeTool());
      key("o");
      assert(activeTool() === "Ellipse", activeTool());
      key("r");
    }],
    ["draw a rectangle", ({ $ }) => {
      pointer(canvas(), "pointerdown", 100, 100);
      pointer(canvas(), "pointermove", 160, 130);
      pointer(canvas(), "pointermove", 200, 160);
      pointer(canvas(), "pointerup", 200, 160);
      assert(shapes().length === 1, `shapes ${shapes().length}`);
      first = shapes()[0];
      assert($(".body", first).getAttribute("d") === "M0 0H100V60H0Z", $(".body", first).getAttribute("d"));
      assert(first.getAttribute("transform") === "translate(100 100)", first.getAttribute("transform"));
      assert(first.classList.contains("selected") && visible($(".sel", first)) && activeTool() === "Select", "selected");
      assert(text($("#count")) === "1" && text($("#selcount")) === "1", "counts");
    }],
    ["drag the shape pressed: 1 op a move", ({ app, $ }) => {
      pointer($(".body", first), "pointerdown", 150, 130);
      const o0 = app.stats.opCount;
      pointer(canvas(), "pointermove", 170, 140);
      const ops = app.stats.opCount - o0;
      pointer(canvas(), "pointerup", 170, 140);
      assert(first.getAttribute("transform") === "translate(120 110)", first.getAttribute("transform"));
      assert(ops === 1, `ops ${ops}`);
    }],
    ["ellipse, then marquee select", ({ $ }) => {
      key("o");
      pointer(canvas(), "pointerdown", 400, 300);
      pointer(canvas(), "pointermove", 480, 340);
      pointer(canvas(), "pointerup", 480, 340);
      assert(shapes().length === 2 && text($("#selcount")) === "1", "ellipse");
      pointer(canvas(), "pointerdown", 700, 600);
      assert(text($("#selcount")) === "0", "click clears selection");
      const marquee = $(".marquee");
      assert(visible(marquee), "marquee");
      pointer(canvas(), "pointermove", 50, 50);
      assert(text($("#selcount")) === "2", text($("#selcount")));
      pointer(canvas(), "pointerup", 50, 50);
      assert($(".marquee") == null && !marquee.isConnected, "marquee gone");
    }],
    ["Delete key; nodes reused", ({ app, $ }) => {
      key("Delete");
      assert(shapes().length === 0 && text($("#count")) === "0" && text($("#selcount")) === "0", "deleted");
      const len = app.nodes.length;
      key("r");
      pointer(canvas(), "pointerdown", 10, 10);
      pointer(canvas(), "pointermove", 50, 50);
      pointer(canvas(), "pointerup", 50, 50);
      assert(app.nodes.length === len, `nodes ${len} → ${app.nodes.length}`);
      key("Escape");
    }],
    ["wheel zoom and pan", ({ $, dom }) => {
      whole(dom);
      fire(canvas(), "wheel", { ...at(0, 0), deltaY: -50, ctrlKey: true });
      assert(text($("#zoom")) === "150" && $("#camera").getAttribute("transform") === "translate(0 0) scale(1.5)", $("#camera").getAttribute("transform"));
      fire(canvas(), "wheel", { ...at(0, 0), deltaX: 30, deltaY: 20 });
      assert($("#camera").getAttribute("transform") === "translate(-30 -20) scale(1.5)", $("#camera").getAttribute("transform"));
      key("0");
    }],
    ["freehand in the chosen colour", ({ $, $$ }) => {
      click($$(".swatch")[1]);
      assert($$(".swatch")[1].classList.contains("active") && !$$(".swatch")[0].classList.contains("active"), "red");
      key("d");
      pointer(canvas(), "pointerdown", 300, 300);
      pointer(canvas(), "pointermove", 310, 305);
      pointer(canvas(), "pointermove", 320, 290);
      pointer(canvas(), "pointerup", 320, 290);
      const body = $(".body", shapes().at(-1));
      assert(body.getAttribute("d") === "M0 0L10 5L20 -10" && body.getAttribute("stroke") === "#e03131", body.getAttribute("d"));
      key("v");
    }],
    ["a press without a release", ({ $ }) => {
      const n = shapes().length;
      pointer(canvas(), "pointerdown", 700, 600);
      assert($(".marquee") != null, "marquee");
      pointer($(".body", shapes()[0]), "pointerdown", 20, 20);
      assert($(".marquee") == null && text($("#selcount")) === "1", "a press on a shape ends the marquee");
      pointer(canvas(), "pointerup", 20, 20);
      key("r");
      pointer(canvas(), "pointerdown", 10, 10);
      pointer(canvas(), "pointerdown", 20, 20);
      pointer(canvas(), "pointercancel", 20, 20);
      pointer(canvas(), "pointermove", 90, 90);
      key("d");
      pointer(canvas(), "pointerdown", 10, 10);
      pointer(canvas(), "pointerup", 10, 10);
      assert(shapes().length === n, `${shapes().length - n} empty shapes left`);
      key("v");
    }],
    ["+5,000 shapes, select all, move, clear", ({ app, $ }) => {
      const t0 = performance.now();
      click($("#add5k"));
      const addMs = performance.now() - t0;
      assert(shapes().length === 5002 && text($("#count")) === "5002", "added");
      key("a", { ctrlKey: true });
      assert(text($("#selcount")) === "5002", "select all");
      const t1 = performance.now(), o0 = app.stats.opCount;
      pointer($(".body", shapes()[10]), "pointerdown", 0, 0);
      pointer(canvas(), "pointermove", 5, 5);
      const moveMs = performance.now() - t1, ops = app.stats.opCount - o0;
      pointer(canvas(), "pointerup", 5, 5);
      assert(ops === 5003, `press + move: ${ops} ops (capture + 5002 transforms)`);
      const t2 = performance.now();
      click($("#clear"));
      assert(shapes().length === 0 && text($("#count")) === "0", "cleared");
      return `add ${addMs.toFixed(1)} ms, move-all ${moveMs.toFixed(1)} ms, clear ${(performance.now() - t2).toFixed(1)} ms (${env.name})`;
    }],
  ]);
});

suites.push(() => {
  const { requests: fetches, fetch } = fakeFetch();
  const storageMap = new Map([["role", "editor"]]);
  const storage = { getItem: (k) => (storageMap.has(k) ? storageMap.get(k) : null), setItem: (k, v) => storageMap.set(k, String(v)) };
  const location = { pathname: "/", search: "", hash: "" };
  const historyLog = [];
  const history = {
    pushState(_st, _t, url) {
      historyLog.push(url);
      const u = new URL(url, "http://shief.local");
      Object.assign(location, { pathname: u.pathname, search: u.search, hash: u.hash });
    },
  };
  const appStyle = (dom) => [...dom.styleRoot.querySelectorAll("style")].find((s) => s.textContent.includes(".full-app"));
  const winListeners = Object.create(null);
  const globalTarget = {
    addEventListener(type, fn) { (winListeners[type] ||= []).push(fn); },
    removeEventListener(type, fn) { const l = winListeners[type]; if (l) l.splice(l.indexOf(fn), 1); },
    emit(type) { for (const fn of (winListeners[type] || []).slice()) fn({ type }); },
  };
  return suite("FullApp", "fullapp.wasm", () => ({ fetch, storage, location, history, globalTarget }), [
    ["CSS, components, <Match>, a list of components", ({ $, $$, dom }) => {
      const style = appStyle(dom);
      assert(style?.textContent.includes(".full-app") && style.textContent.includes(".badge"), "styles");
      assert(text($("#user-banner")) === "Hi, Ada" && $("#page-home")?.tagName === "SECTION", "home");
      assert($("#doc-link").getAttribute("href") === "https://lean-lang.org", "href");
      assert($$(".badge", $("#cards")).map(text).join(",") === "red,blue", "badges");
      assert($("#locked-btn").disabled === false && !$("#locked-btn").hasAttribute("disabled"), "unlocked");
      assert(text($("#lock-edges")) === "0" && text($("#unlock-edges")) === "0", "edges");
    }],
    [".stop, .prevent, bool attribute, href", ({ $ }) => {
      click($("#stop-btn"));
      assert(text($("#inner-hits")) === "1" && text($("#outer-hits")) === "0", "stop");
      click($("#bubble-btn"));
      assert(text($("#inner-hits")) === "2" && text($("#outer-hits")) === "1", "bubble");
      assert(click($("#doc-link")) === false, "prevent");
      assert(text($("#link-hits")) === "1" && $("#doc-link").getAttribute("href") === "https://example.com/docs", "href");
      assert(!storageMap.has("locked"), "no change yet");
      click($("#lock-toggle"));
      assert($("#locked-btn").disabled === true && $("#locked-btn").hasAttribute("disabled") && text($("#lock-edges")) === "1", "locked");
      assert(storageMap.get("locked") === "yes", "on! change, locked");
      click($("#lock-toggle"));
      assert($("#locked-btn").disabled === false && text($("#unlock-edges")) === "1", "unlocked");
      assert(storageMap.get("locked") === "no", "on! change, unlocked");
    }],
    ["state through components in a list", ({ $, $$ }) => {
      click($("#recolor-btn"));
      assert($$(".badge", $("#cards")).map(text).join(",") === "gold,blue", "recolored");
      click($("#signin-bob"));
      assert(text($("#user-banner")) === "Hi, Bob" && $("#user-banner").getAttribute("data-user") === "Bob", "Bob");
    }],
    ["routes, fetch with headers, aborted on change", async ({ app, $ }) => {
      click($("#nav-item1"));
      await settle();
      assert($("#page-home") == null && text($("#item-title")) === "One" && text($("#item-id")) === "1", "item page");
      assert(historyLog.at(-1) === "/items/1?t=One" && fetches.length === 1 && fetches[0].url === "/api/items/1", "fetch1");
      assert(fetches[0].init.headers.Authorization === "Bearer tok-bob", "auth");
      assert(storageMap.get("lastOpenedItem") === "1", "on! mount");
      fetches[0].resolve({ status: 200, headers: {}, text: async () => JSON.stringify({ summary: "Loaded item one" }) });
      await settle();
      assert(text($("#item-status")) === "ready" && text($("#item-body")) === "Loaded item one", "loaded one");
      const f0 = app.stats.flushes;
      click($("#nav-item2"));
      assert(app.stats.flushes === f0 + 1, "the click and its state reset in one flush");
      await settle();
      assert(text($("#item-title")) === "Two" && fetches[0].aborted === true && fetches[1].url === "/api/items/2", "fetch2");
      assert(text($("#item-status")) === "loading" && text($("#item-body")) === "" && storageMap.get("lastOpenedItem") === "2", "started over");
      assert(!storageMap.has("lastClosedItem"), "not gone");
      fetches[1].resolve({ status: 200, headers: { "X-Req-Id": "req-42" }, text: async () => JSON.stringify({ summary: "Loaded item two" }) });
      await settle();
      assert(text($("#item-status")) === "ready" && text($("#item-req")) === "req-42" && text($("#item-body")) === "Loaded item two", "loaded");
    }],
    ["back, popstate, <select>, storage", ({ $ }) => {
      click($("#back-btn"));
      assert($("#page-home") != null && $("#item-detail") == null, "home");
      assert(storageMap.get("lastClosedItem") === "2", "on! unmount");
      location.pathname = "/settings";
      globalTarget.emit("popstate");
      assert($("#page-settings") != null && $("#role-select").value === "editor" && text($("#saved-pref")) === "editor", "settings");
      $("#role-select").value = "admin";
      fire($("#role-select"), "change");
      assert(storageMap.get("role") === "admin" && text($("#saved-pref")) === "admin", "saved");
    }],
    ["leaving aborts; destroy removes the CSS", async ({ app, $, dom }) => {
      click($("#nav-item1"));
      await settle();
      assert(fetches.length === 3 && !fetches[2].aborted, "fetch3");
      click($("#nav-home"));
      assert(fetches[2].aborted === true && storageMap.get("lastClosedItem") === "1", "aborted, saved");
      app.destroy();
      assert(appStyle(dom) == null, "CSS removed");
    }],
  ]);
});


suites.push(() => {
  let marked = 0;
  const mark = () => { marked++; return () => { marked--; }; };
  const hitDeepest = ($, $$, levels) => {
    typeInput($("#nest"), String(levels));
    const buttons = $$(".nest");
    assert(buttons.length === levels + 1, `${buttons.length} levels`);
    click(buttons.at(-1));
    assert(text($("#hit")) === "0", `the click reached level ${text($("#hit"))}`);
    click(buttons[0]);
    assert(text($("#hit")) === String(levels), "outermost");
  };
  return suite("Limits", "limits.wasm", () => ({ uses: { mark } }), [
    ["JSON numbers keep every digit", ({ $ }) => {
      const json = JSON.stringify([0, 0.1, 0.0001, -37.774929, 1.23456789, 4294967295, 9007199254740991, 1e-7, 1e21]);
      typeInput($("#json-in"), json);
      assert(text($("#json-out")) === json, text($("#json-out")));
    }],
    ["whole numbers decode exactly or not at all", ({ $ }) => {
      for (const [n, ...want] of [[0, 1, 1, 1], [2147483647, 1, 1, 1], [-2147483648, 0, 0, 1], [2147483648, 1, 1, 0], [4294967295, 1, 1, 0],
        [4294967296, 1, 0, 0], [9007199254740991, 1, 0, 0], [9007199254740992, 1, 0, 0], [9007199254740994, 0, 0, 0],
        [-1, 0, 0, 1], [-2147483649, 0, 0, 0], [1.5, 0, 0, 0], [-0.5, 0, 0, 0], [1e300, 0, 0, 0], ["1", 0, 0, 0]]) {
        typeInput($("#ints-in"), JSON.stringify([n]));
        assert(text($("#ints-out")) === want.map((ok) => (ok ? `[${n}]` : "-")).join(" "), `${n}: ${text($("#ints-out"))}`);
      }
    }],
    ["code Lean compiled for a macro links into the app", ({ $ }) => {
      typeInput($("#json-in"), "[0,1]");
      assert(text($("#reused")) === "[[zero, 1]]", text($("#reused")));
    }],
    ["clear more rows than one op buffer holds", ({ $ }) => {
      for (let round = 0; round < 2; round++) {
        click($("#fill"));
        assert(count($("#rows")) === 20000 && marked === 20000, "filled");
        click($("#clear"));
        assert(count($("#rows")) === 0 && marked === 0, `${count($("#rows"))} rows, ${marked} directives left`);
      }
    }],
    ["a click 200 levels deep", ({ $, $$ }) => hitDeepest($, $$, 200)],
    ["a click 500 levels deep", ({ $, $$ }) => hitDeepest($, $$, 500)],
  ]);
});

suites.push(() => {
  const log = [];
  const inc = ($) => { log.length = 0; click($("#inc")); };
  const saw = (name, ...want) => {
    const got = log.filter((a) => a[0] === name).map((a) => a.slice(1).join());
    assert(got.join("|") === want.join("|"), `${name} saw ${got.join("|")}`);
  };
  return suite("Contexts", "contexts.wasm", () => ({ fns: { record: (a) => { log.push([...a]); } } }), [
    ["a context derived from another", ({ $ }) => { inc($); saw("diamond", "0,2,20,0"); }],
    ["two derived at different depths", () => saw("nested", "0,0,20,200")],
    ["one provided again below itself", () => saw("again", "0,4,20,0")],
    ["a context that also came as a prop", () => saw("passed", "2,2,0,0")],
    ["a reader dropped, then mounted, by the same change", ({ app, $ }) => {
      assert(kids($("#odd")).length === 0, "dropped");
      saw("odd");
      inc($);
      assert(kids($("#odd")).length === 1, "mounted");
      saw("odd"); saw("diamond", "0,3,30,0"); saw("nested", "0,0,30,300"); saw("again", "0,5,30,0"); saw("passed", "3,3,0,0");
      app.destroy();
    }],
  ]);
});

suites.push(() => {
  const names = ($, id) => [...$(id).childNodes].map((n) => n.textContent).join("");
  return suite("Patches", "patches.wasm", () => ({}), [
    ["a row named like the state shows the row", ({ $ }) => {
      assert(names($, "#same-name") === "abcd", names($, "#same-name"));
    }],
    ["a binder named like the state is the binder", ({ $ }) => {
      assert(names($, "#binder") === "abcd", names($, "#binder"));
    }],
    ["a case variable next to the state", ({ $ }) => {
      assert(names($, "#case") === "11121314", names($, "#case"));
      click($("#rename"));
      assert(names($, "#case") === "12131415", names($, "#case"));
    }],
    ["a row that swapped its root still moves and leaves", ({ $ }) => {
      for (const [id, want] of [["#flip", "abcd"], ["#rotate", "bcda"], ["#flip", "bcda"], ["#far", "acdb"], ["#near", "adcb"]]) {
        click($(id));
        assert(names($, "#faces") === want && names($, "#keyed") === want, `${id}: ${names($, "#faces")}`);
      }
    }],
    ["neighbours swap in one move, others in two", ({ $, app }) => {
      const ops = (id) => { const o0 = app.stats.opCount; click($(id)); return app.stats.opCount - o0; };
      const near = ops("#near"), far = ops("#far");
      assert(names($, "#keyed") === "bcda" && far - near === 2, `${names($, "#keyed")}: ${near} and ${far} ops`);
    }],
    ["a new class keeps class:x", ({ $ }) => {
      click($("#cls"));
      for (const id of ["#first", "#last"])
        assert($(id).classList.contains("ab") && $(id).classList.contains("done"), `${id}: ${$(id).className}`);
    }],
    ["a click on a row that is gone does not reach the new one", ({ $ }) => {
      click($("#page").querySelector("button"));
      assert(text($("#hits")) === "", `hit ${text($("#hits"))}`);
    }],
  ]);
});
