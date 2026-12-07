// test_all.mjs — Zero-dependency Node.js end-to-end WASM test suite for Shief
// Proves BOTH compiler-generated Shief apps (Bench.Main + Examples.CounterTodo) work end-to-end
// against real dist/*.wasm + compiler-emitted dist/*-manifest.js with ZERO hand-written JS manifests.

import { readFile, access } from "node:fs/promises";
import { gzipSync } from "node:zlib";
import { performance } from "node:perf_hooks";
import { fileURLToPath, pathToFileURL } from "node:url";
import { dirname, resolve } from "node:path";
import { mountShief } from "./shief-host.js";

const __dirname = dirname(fileURLToPath(import.meta.url));
const DIST_DIR = resolve(__dirname, "../dist");
const BENCH_WASM_PATH = resolve(DIST_DIR, "shief_bench.wasm");
const BENCH_MANIFEST_PATH = resolve(DIST_DIR, "bench-manifest.js");
const TODO_WASM_PATH = resolve(DIST_DIR, "shief_todo.wasm");
const TODO_MANIFEST_PATH = resolve(DIST_DIR, "todo-manifest.js");
const OLD_HANDWRITTEN_MANIFEST = resolve(__dirname, "shief-manifest.js");

// ============================================================================
// 1. Faithful, O(1)-linked Mock DOM with exact operation telemetry
// ============================================================================

const VOID_TAGS = new Set([
  "area", "base", "br", "col", "embed", "hr", "img", "input",
  "link", "meta", "param", "source", "track", "wbr",
]);

function createMockDOM() {
  const domStats = {
    cloneNode: 0,
    appendChild: 0,
    insertBefore: 0,
    remove: 0,
    setText: 0,
    appendData: 0,
    setClassName: 0,
    toggleClass: 0,
    setStyleProp: 0,
    setPropBool: 0,
    setInputValue: 0,
    clearChildren: 0,
  };

  const resetDomStats = () => {
    for (const k of Object.keys(domStats)) domStats[k] = 0;
  };

  class MockNode {
    constructor(nodeType) {
      this.nodeType = nodeType;
      this.parentNode = null;
      this.firstChild = null;
      this.lastChild = null;
      this.previousSibling = null;
      this.nextSibling = null;
      this._childCount = 0;
    }

    get isConnected() {
      let cur = this;
      while (cur.parentNode) cur = cur.parentNode;
      return cur === docRoot;
    }

    get childCount() {
      return this._childCount;
    }

    get childrenArray() {
      const out = [];
      let cur = this.firstChild;
      while (cur) {
        out.push(cur);
        cur = cur.nextSibling;
      }
      return out;
    }

    _detachFromParent() {
      const p = this.parentNode;
      if (!p) return;
      if (this.previousSibling) {
        this.previousSibling.nextSibling = this.nextSibling;
      } else {
        p.firstChild = this.nextSibling;
      }
      if (this.nextSibling) {
        this.nextSibling.previousSibling = this.previousSibling;
      } else {
        p.lastChild = this.previousSibling;
      }
      p._childCount--;
      this.parentNode = null;
      this.previousSibling = null;
      this.nextSibling = null;
    }

    _appendRaw(node) {
      if (node.nodeType === 11) {
        let cur = node.firstChild;
        while (cur) {
          const next = cur.nextSibling;
          cur.parentNode = this;
          cur.previousSibling = this.lastChild;
          cur.nextSibling = null;
          if (this.lastChild) this.lastChild.nextSibling = cur;
          else this.firstChild = cur;
          this.lastChild = cur;
          this._childCount++;
          cur = next;
        }
        node.firstChild = null;
        node.lastChild = null;
        node._childCount = 0;
        return node;
      }
      node._detachFromParent();
      node.parentNode = this;
      node.previousSibling = this.lastChild;
      node.nextSibling = null;
      if (this.lastChild) this.lastChild.nextSibling = node;
      else this.firstChild = node;
      this.lastChild = node;
      this._childCount++;
      return node;
    }

    _insertBeforeRaw(node, ref) {
      if (ref === null || ref === undefined) {
        return this._appendRaw(node);
      }
      if (ref.parentNode !== this) {
        throw new Error("MockDOM.insertBefore: refNode is not a child of this node");
      }
      if (node === ref) return node;
      if (node.nodeType === 11) {
        const first = node.firstChild;
        if (!first) return node;
        const last = node.lastChild;
        const count = node._childCount;
        let cur = first;
        while (cur) {
          cur.parentNode = this;
          cur = cur.nextSibling;
        }
        const prev = ref.previousSibling;
        if (prev) {
          prev.nextSibling = first;
          first.previousSibling = prev;
        } else {
          this.firstChild = first;
          first.previousSibling = null;
        }
        last.nextSibling = ref;
        ref.previousSibling = last;
        this._childCount += count;
        node.firstChild = null;
        node.lastChild = null;
        node._childCount = 0;
        return node;
      }
      node._detachFromParent();
      node.parentNode = this;
      const prev = ref.previousSibling;
      if (prev) {
        prev.nextSibling = node;
        node.previousSibling = prev;
      } else {
        this.firstChild = node;
        node.previousSibling = null;
      }
      node.nextSibling = ref;
      ref.previousSibling = node;
      this._childCount++;
      return node;
    }

    appendChild(node) {
      domStats.appendChild++;
      return this._appendRaw(node);
    }

    insertBefore(node, ref) {
      domStats.insertBefore++;
      return this._insertBeforeRaw(node, ref);
    }

    remove() {
      domStats.remove++;
      this._detachFromParent();
    }

    cloneNode(deep = false) {
      domStats.cloneNode++;
      return this._cloneInternal(deep);
    }
  }

  class MockText extends MockNode {
    constructor(data = "") {
      super(3);
      this._data = String(data);
    }

    get data() {
      return this._data;
    }

    set data(v) {
      domStats.setText++;
      this._data = String(v);
    }

    get textContent() {
      return this._data;
    }

    set textContent(v) {
      this.data = v;
    }

    appendData(s) {
      domStats.appendData++;
      this._data += String(s);
    }

    _cloneInternal() {
      return new MockText(this._data);
    }
  }

  class MockDocumentFragment extends MockNode {
    constructor() {
      super(11);
    }

    _cloneInternal(deep) {
      const copy = new MockDocumentFragment();
      if (deep) {
        let cur = this.firstChild;
        while (cur) {
          copy._appendRaw(cur._cloneInternal(true));
          cur = cur.nextSibling;
        }
      }
      return copy;
    }
  }

  class MockElement extends MockNode {
    constructor(tagName) {
      super(1);
      this.tagName = tagName.toUpperCase();
      this.attributes = Object.create(null);
      this._className = "";
      this.id = "";
      this._value = "";
      this.type = "";
      this._checked = false;
      this._hidden = false;
      this._disabled = false;
      this._listeners = Object.create(null);
      this._styles = Object.create(null);
      const self = this;
      this.style = {
        setProperty(k, v) {
          domStats.setStyleProp++;
          const sv = String(v);
          if (sv === "") {
            delete self._styles[k];
          } else {
            self._styles[k] = sv;
          }
        },
        removeProperty(k) {
          domStats.setStyleProp++;
          const prev = self._styles[k] ?? "";
          delete self._styles[k];
          return prev;
        },
        getPropertyValue(k) {
          return self._styles[k] ?? "";
        },
        get display() {
          return self._styles.display ?? "";
        },
        set display(v) {
          this.setProperty("display", v);
        },
      };
      this.classList = {
        contains(cls) {
          if (!self._className) return false;
          return self._className.split(/\s+/).includes(cls);
        },
        add(...classes) {
          const set = new Set(self._className ? self._className.split(/\s+/).filter(Boolean) : []);
          for (const cls of classes) if (cls) set.add(cls);
          self.className = Array.from(set).join(" ");
        },
        remove(...classes) {
          const set = new Set(self._className ? self._className.split(/\s+/).filter(Boolean) : []);
          for (const cls of classes) set.delete(cls);
          self.className = Array.from(set).join(" ");
        },
        toggle(cls, force) {
          domStats.toggleClass++;
          const set = new Set(self._className ? self._className.split(/\s+/).filter(Boolean) : []);
          const enable = force === undefined ? !set.has(cls) : Boolean(force);
          if (enable) set.add(cls);
          else set.delete(cls);
          self.className = Array.from(set).join(" ");
          return enable;
        },
      };
    }

    get value() {
      return this._value;
    }

    set value(v) {
      domStats.setInputValue++;
      this._value = String(v);
    }

    get checked() {
      return this._checked;
    }

    set checked(v) {
      domStats.setPropBool++;
      this._checked = Boolean(v);
    }

    get hidden() {
      return this._hidden;
    }

    set hidden(v) {
      domStats.setPropBool++;
      this._hidden = Boolean(v);
    }

    get disabled() {
      return this._disabled;
    }

    set disabled(v) {
      domStats.setPropBool++;
      this._disabled = Boolean(v);
    }

    get className() {
      return this._className;
    }

    set className(v) {
      domStats.setClassName++;
      this._className = String(v);
      this.attributes.class = this._className;
    }

    setAttribute(k, v) {
      const sv = String(v);
      this.attributes[k] = sv;
      if (k === "id") this.id = sv;
      else if (k === "class") this._className = sv;
      else if (k === "type") this.type = sv;
      else if (k === "value") this._value = sv;
      else if (k === "checked") this._checked = true;
      else if (k === "hidden") this._hidden = true;
      else if (k === "disabled") this._disabled = true;
    }

    removeAttribute(k) {
      delete this.attributes[k];
      if (k === "id") this.id = "";
      else if (k === "class") this._className = "";
      else if (k === "checked") this._checked = false;
      else if (k === "hidden") this._hidden = false;
      else if (k === "disabled") this._disabled = false;
    }

    getAttribute(k) {
      return k in this.attributes ? this.attributes[k] : null;
    }

    get textContent() {
      let out = "";
      let cur = this.firstChild;
      while (cur) {
        out += cur.textContent;
        cur = cur.nextSibling;
      }
      return out;
    }

    set textContent(v) {
      const sv = String(v);
      if (sv === "") domStats.clearChildren++;
      let cur = this.firstChild;
      while (cur) {
        const next = cur.nextSibling;
        cur.parentNode = null;
        cur.previousSibling = null;
        cur.nextSibling = null;
        cur = next;
      }
      this.firstChild = null;
      this.lastChild = null;
      this._childCount = 0;
      if (sv !== "") {
        this._appendRaw(new MockText(sv));
      }
    }

    addEventListener(type, fn, capture = false) {
      const key = `${type}:${capture ? 1 : 0}`;
      if (!this._listeners[key]) this._listeners[key] = [];
      this._listeners[key].push(fn);
    }

    removeEventListener(type, fn, capture = false) {
      const key = `${type}:${capture ? 1 : 0}`;
      const list = this._listeners[key];
      if (!list) return;
      const idx = list.indexOf(fn);
      if (idx !== -1) list.splice(idx, 1);
    }

    dispatchEvent(event) {
      const evt = {
        type: event.type,
        target: this,
        keyCode: event.keyCode ?? 0,
        bubbles: event.bubbles ?? (event.type !== "focus" && event.type !== "blur"),
        defaultPrevented: false,
        preventDefault() {
          this.defaultPrevented = true;
        },
      };
      const path = [];
      let cur = this;
      while (cur) {
        path.push(cur);
        cur = cur.parentNode;
      }
      for (let i = path.length - 1; i >= 0; i--) {
        const node = path[i];
        const list = node._listeners?.[`${evt.type}:1`];
        if (list) {
          for (const fn of list.slice()) fn(evt);
        }
      }
      if (evt.bubbles) {
        for (let i = 0; i < path.length; i++) {
          const node = path[i];
          const list = node._listeners?.[`${evt.type}:0`];
          if (list) {
            for (const fn of list.slice()) fn(evt);
          }
        }
      } else {
        const list = this._listeners?.[`${evt.type}:0`];
        if (list) {
          for (const fn of list.slice()) fn(evt);
        }
      }
      return !evt.defaultPrevented;
    }

    focus() {
      this.dispatchEvent({ type: "focus", bubbles: false });
    }

    getElementById(id) {
      if (this.id === id) return this;
      let cur = this.firstChild;
      while (cur) {
        if (cur.nodeType === 1) {
          const found = cur.getElementById(id);
          if (found) return found;
        }
        cur = cur.nextSibling;
      }
      return null;
    }

    querySelectorAll(selector, out = []) {
      const matches = (el) => {
        if (selector.startsWith("#")) return el.id === selector.slice(1);
        if (selector.startsWith(".")) return el.classList.contains(selector.slice(1));
        const attrMatch = /^([a-zA-Z0-9-]+)\[([a-zA-Z0-9_-]+)="([^"]*)"\]$/.exec(selector);
        if (attrMatch) {
          return el.tagName === attrMatch[1].toUpperCase() && el.getAttribute(attrMatch[2]) === attrMatch[3];
        }
        return el.tagName === selector.toUpperCase();
      };
      let cur = this.firstChild;
      while (cur) {
        if (cur.nodeType === 1) {
          if (matches(cur)) out.push(cur);
          cur.querySelectorAll(selector, out);
        }
        cur = cur.nextSibling;
      }
      return out;
    }

    querySelector(selector) {
      return this.querySelectorAll(selector)[0] ?? null;
    }

    _cloneInternal(deep) {
      const copy = new MockElement(this.tagName);
      copy._className = this._className;
      copy.id = this.id;
      copy.type = this.type;
      copy._value = this._value;
      copy._checked = this._checked;
      copy._hidden = this._hidden;
      copy._disabled = this._disabled;
      for (const k of Object.keys(this.attributes)) {
        copy.attributes[k] = this.attributes[k];
      }
      for (const k of Object.keys(this._styles)) {
        copy._styles[k] = this._styles[k];
      }
      if (deep) {
        let cur = this.firstChild;
        while (cur) {
          copy._appendRaw(cur._cloneInternal(true));
          cur = cur.nextSibling;
        }
      }
      return copy;
    }
  }

  class MockTemplateElement extends MockElement {
    constructor() {
      super("template");
      this.content = new MockDocumentFragment();
    }

    set innerHTML(html) {
      this.content.firstChild = null;
      this.content.lastChild = null;
      this.content._childCount = 0;
      const stack = [this.content];
      const tokenRe = /<\/?([a-zA-Z0-9-]+)([^>]*?)\s*(\/?)>|([^<]+)/g;
      let m;
      while ((m = tokenRe.exec(html)) !== null) {
        if (m[4] !== undefined) {
          stack[stack.length - 1]._appendRaw(new MockText(m[4]));
        } else if (m[0].startsWith("</")) {
          if (stack.length > 1) stack.pop();
        } else {
          const tag = m[1].toLowerCase();
          const attrsStr = m[2];
          const selfClose = m[3] === "/" || VOID_TAGS.has(tag);
          const el = new MockElement(tag);
          if (attrsStr) {
            const attrRe = /([a-zA-Z0-9_-]+)(?:="([^"]*)")?/g;
            let am;
            while ((am = attrRe.exec(attrsStr)) !== null) {
              el.setAttribute(am[1], am[2] ?? "");
            }
          }
          stack[stack.length - 1]._appendRaw(el);
          if (!selfClose) stack.push(el);
        }
      }
    }
  }

  const docRoot = new MockElement("html");
  const body = new MockElement("body");
  const rootEl = new MockElement("div");
  rootEl.setAttribute("id", "main");
  docRoot._appendRaw(body);
  body._appendRaw(rootEl);

  const document = {
    createElement(tag) {
      if (tag.toLowerCase() === "template") return new MockTemplateElement();
      return new MockElement(tag);
    },
    createDocumentFragment() {
      return new MockDocumentFragment();
    },
    createTextNode(text) {
      return new MockText(text);
    },
    getElementById(id) {
      return docRoot.getElementById(id);
    },
    querySelector(sel) {
      return docRoot.querySelector(sel);
    },
    querySelectorAll(sel) {
      return docRoot.querySelectorAll(sel);
    },
  };

  return { document, rootEl, domStats, resetDomStats };
}

// ============================================================================
// 2. Test Helpers & Assertions
// ============================================================================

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

// ============================================================================
// 3. Compiler Artifact Integrity Verification
// ============================================================================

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
    const expectedPrefix = "// Generated by Shief Lean 4 MetaM Compiler";
    assert(benchFirst.startsWith(expectedPrefix), `dist/bench-manifest.js missing compiler header: "${benchFirst}"`);
    assert(todoFirst.startsWith(expectedPrefix), `dist/todo-manifest.js missing compiler header: "${todoFirst}"`);
    return `bench (${benchSrc.length} B) + todo (${todoSrc.length} B) verified`;
  });
}

// ============================================================================
// 4. App 1: BenchmarkApp (Bench.Main) — All 10 Keyed DOM Tests + Leak Stress
// ============================================================================

async function runBenchmarkAppTests(results) {
  const wasmBytes = await readFile(BENCH_WASM_PATH);
  const manifest = await import(pathToFileURL(BENCH_MANIFEST_PATH).href);
  const { document, rootEl, domStats, resetDomStats } = createMockDOM();
  const panics = [];
  let app = null;
  let shellHandleCount = 0;

  const runCase = makeSuiteRunner(results, () => app, domStats, resetDomStats);

  // Test 1: shief_init -> shell mounted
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

  // Test 2: run1k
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

  // Test 3: updateEvery10th (x16)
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

  // Test 4: selectSlot (O(1) 2-op move)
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

  // Test 5: swapRows (1, 998) — exact <tr> DOM identity preserved
  await runCase("BenchApp", "5. swapRows (1, 998 keyed)", async () => {
    const before = tbody.childrenArray;
    const tr1 = before[1];
    const tr998 = before[998];
    const ops0 = app.stats.opCount;
    click(btnSwap);
    assert(app.stats.opCount - ops0 === 1, `expected 1 SWAP_NODES op, got ${app.stats.opCount - ops0}`);
    const after = tbody.childrenArray;
    assert(after[1] === tr998, "rows[1] must be exact DOM object from [998]");
    assert(after[998] === tr1, "rows[998] must be exact DOM object from [1]");
    assert(after[0] === before[0] && after[2] === before[2] && after[999] === before[999], "neighbors untouched");
    click(btnSwap);
    const restored = tbody.childrenArray;
    assert(restored[1] === tr1 && restored[998] === tr998, "second swap should restore exact nodes");
    return `isKeyed=true (1 SWAP_NODES op)`;
  });

  // Test 6: removeRow + stale guard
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

  // Test 7: append1k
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

  // Test 8: replace1k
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

  // Test 9: create10k in 1 single flush with power-of-2 chunk cloning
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

  // Test 10: clear + 0-leak stress check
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

    // Stress cycle: 10 rounds of run1k -> remove 10 rows -> append1k -> clear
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

// ============================================================================
// 5. App 2: CounterTodoApp (Examples.CounterTodo) — Signals, Memos, <Show>, <input>, <For>
// ============================================================================

async function runCounterTodoAppTests(results) {
  const wasmBytes = await readFile(TODO_WASM_PATH);
  const manifest = await import(pathToFileURL(TODO_MANIFEST_PATH).href);
  const { document, rootEl, domStats, resetDomStats } = createMockDOM();
  const panics = [];
  let app = null;

  const runCase = makeSuiteRunner(results, () => app, domStats, resetDomStats);

  // Test 1: Initial render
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
    assert(badgeEl.hidden === false && isElementVisible(badgeEl), "initial <Show when={isEven}> (#even-badge) should be visible (hidden=false)");
    assert(listEl.childCount === 0, "initial #todo-list should be empty");
    return `count=0, doubled=0, Show=visible, ${formatSize(wasmBytes)}`;
  });

  if (!app) return { wasmBytes };

  const countEl = document.getElementById("count");
  const doubledEl = document.getElementById("doubled");
  const badgeEl = document.getElementById("even-badge");
  const incBtn = document.getElementById("inc");
  const decBtn = document.getElementById("dec");
  const inputEl = document.getElementById("todo-input");
  const addBtn = document.getElementById("add-todo");
  const listEl = document.getElementById("todo-list");

  // Test 2: Counter signals + memos + <Show> toggle
  await runCase("TodoApp", "2. #inc/#dec signals, memos, <Show>", async () => {
    click(incBtn);
    assert(countEl.textContent.trim() === "1", `after #inc #count="${countEl.textContent}", expected "1"`);
    assert(doubledEl.textContent.trim() === "2", `after #inc #doubled="${doubledEl.textContent}", expected "2"`);
    assert(badgeEl.hidden === true && !isElementVisible(badgeEl), "<Show> (#even-badge) should be hidden (hidden=true) when count=1");

    click(incBtn);
    assert(countEl.textContent.trim() === "2", `after 2nd #inc #count="${countEl.textContent}", expected "2"`);
    assert(doubledEl.textContent.trim() === "4", `after 2nd #inc #doubled="${doubledEl.textContent}", expected "4"`);
    assert(badgeEl.hidden === false && isElementVisible(badgeEl), "<Show> (#even-badge) should be visible (hidden=false) when count=2");

    click(decBtn);
    assert(countEl.textContent.trim() === "1", `after #dec #count="${countEl.textContent}", expected "1"`);
    assert(doubledEl.textContent.trim() === "2", `after #dec #doubled="${doubledEl.textContent}", expected "2"`);
    assert(badgeEl.hidden === true && !isElementVisible(badgeEl), "<Show> (#even-badge) should be hidden (hidden=true) when count=1");
    return `0→1→2→1, doubled 0→2→4→2, Show on→off→on→off`;
  });

  // Test 3: Input UTF-8 ingress + add todos into <For> + clear input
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

  // Test 4: Toggle checkbox (change event) -> class:completed + prop:checked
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

  // Test 5: Delete row 1 -> row 2 DOM identity preserved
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

  // Test 6: Non-ASCII UTF-8 ingress round-trip + uncheck toggle + cleanup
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
    assert(panics.length === 0, `unexpected WASM panics: ${panics.join("; ")}`);
    app.destroy();
    return `"${utf8Title}" round-tripped via ingress + check/uncheck`;
  });

  return { wasmBytes };
}

// ============================================================================
// 6. Main Entry Point & Summary Table
// ============================================================================

async function main() {
  const results = [];
  await runArtifactChecks(results);
  const benchInfo = await runBenchmarkAppTests(results);
  const todoInfo = await runCounterTodoAppTests(results);

  printTable(results, benchInfo.wasmBytes, todoInfo.wasmBytes);

  const failed = results.filter((r) => !r.pass);
  if (failed.length > 0) {
    process.exit(1);
  }
}

function printTable(results, benchBytes, todoBytes) {
  console.log("\n=== Shief M4 End-to-End WASM Test Suite (Compiler-Generated Manifests) ===");
  const header =
    "Status | Suite     | Scenario                           |   Time (ms) | Flushes |  Ops | Details";
  const sep = "-".repeat(header.length + 30);
  console.log(sep);
  console.log(header);
  console.log(sep);
  for (const r of results) {
    const status = r.pass ? " PASS " : " FAIL ";
    const suite = r.suite.padEnd(9);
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
  console.log("");
}

main().catch((err) => {
  console.error("Test runner crashed:", err);
  process.exit(1);
});
