# SolidJS Performance Architecture, Browser DOM Realities, and Requirements to Beat SolidJS in Lean 4 → WASM

> **Scope & Goal:** Establish the exact low-level mechanics that make SolidJS (1.x and 2.0 / `@solidjs/signals`) the performance ceiling among mainstream JavaScript UI frameworks, analyze current 2025–2026 `js-framework-benchmark` data across JS and WASM contenders, dissect every remaining millisecond and heap allocation of SolidJS overhead against the hard physical floor of Blink/V8/WASM interop, and derive the **mandatory performance architecture invariants** a Lean 4 → WebAssembly framework must satisfy to be *measurably faster than SolidJS in real browser benchmarks*.

---

## 1. Why SolidJS Is So Fast

SolidJS achieves a weighted geometric mean within **~3%–12% of hand-written VanillaJS** (`1.03×–1.12×`) on `js-framework-benchmark` because it eliminates two entire classes of work that dominate Virtual DOM frameworks: **tree-level component re-execution** and **VNode allocation/diffing**. Instead, it combines an Ahead-of-Time (AOT) JSX-to-DOM compiler (`babel-plugin-jsx-dom-expressions`) with a minimal push-pull fine-grained reactive runtime.

### 1.1 Compile-Time JSX → `<template>` Cloning & Static Path Walkers

Rather than emitting `document.createElement` calls per element at runtime, `dom-expressions` partitions JSX into maximal static HTML islands and dynamic binding holes:

1. **Module-Level `<template>` Hoisting:** Static markup is emitted once as a single HTML string wrapped in `template("<tr><td class='col-md-1'> </td>...</tr>")`. At first use, Solid parses this string *once* via `document.createElement("template").innerHTML = html` and caches the resulting DOM subtree.
2. **Single-Call C++ Deep Clone (`cloneNode(true)`):** Instantiating a component or list row executes `_tmpl$.cloneNode(true)`. In Blink, `cloneNode(true)` copies the entire C++ `Element`/`Text` subtree inside native C++ without crossing the V8 ↔ Blink WebIDL boundary per node.
3. **Static `firstChild` / `nextSibling` Path Walkers:** Because the compiler knows the exact static tree shape, it never runs `querySelector` or `childNodes[i]` (which allocates or walks a live `NodeList`). It emits direct pointer chains:
   ```js
   const _el$ = _tmpl$();                  // _tmpl$.cloneNode(true)
   const _el$2 = _el$.firstChild;          // <td class="col-md-1">
   const _el$3 = _el$2.nextSibling;        // <td class="col-md-4">
   const _el$4 = _el$3.firstChild;         // <a>
   const _el$5 = _el$4.firstChild;         // Text node for label
   ```
4. **Direct Text Node Mutation (`.data` vs `.textContent`):** For text-only holes, Solid inserts a placeholder text node (e.g. a single space `" "` or empty comment/text boundary) into the template and mutates `textNode.data = value` directly. Mutating `CharacterData.data` updates the C++ string in-place without tearing down or reallocating child DOM nodes, unlike `element.textContent = value`.
5. **Zero-Closure Delegated Event Handlers (`delegateEvents` + `$$clickData`):** Solid attaches *one* listener per delegated event type (`click`, `input`, etc.) at `document` via `delegateEvents(["click"])`. In JSX, the array-binding syntax `onClick={[remove, item.id]}` compiles to expando properties on the element:
   ```js
   _el$.$$click = remove;
   _el$.$$clickData = item.id;
   ```
   When a click bubbles to `document`, the single delegated dispatcher walks up `composedPath()`/`parentNode`, checks `node.$$click`, and invokes `handler(node.$$clickData, event)`—avoiding both `addEventListener` WebIDL calls and per-row closure allocations for event handlers.

### 1.2 Reactive Graph Internals: Solid 1.x vs. Solid 2.0 (`@solidjs/signals`) & `alien-signals`

Understanding *both* Solid 1.x and the 2025–2026 Solid 2.0 / `alien-signals` generation is critical: we are targeting a moving frontier, not 2021 JS reactivity.

#### Solid 1.x (`packages/solid/src/reactive/signal.ts`)
* **Bidirectional Parallel Slot Arrays:** To avoid `Set` hashing overhead and enable $O(1)$ swap-pop unsubscription, Solid 1.x stores edges in four parallel JS arrays:
  * Producer (`SignalState` / `Memo`): `observers: Computation[]` and `observerSlots: number[]` (index of this producer inside each observer's `sources`).
  * Consumer (`Computation`): `sources: SignalState[]` and `sourceSlots: number[]` (index of this consumer inside each source's `observers`).
* **3-State Push-Pull (`0` Clean, `STALE = 1`, `PENDING = 2`):**
  * On signal write, `writeSignal` marks direct observers `STALE`, marks indirect downstream memos `PENDING` via `markDownstream`, and pushes affected computations into global `Updates` (pure memos) and `Effects` (render/user effects) queues.
  * `runUpdates` executes `Updates` before `Effects` in topological pull order (`lookUpstream` checks `PENDING` ancestors before re-evaluating), guaranteeing **glitch-freedom** (every computation runs at most once per batch).
* **Full Unlink/Re-link on Re-run (`cleanNode`):** Before every computation re-execution, `cleanNode` removes *all* `sources`/`sourceSlots` entries via swap-pop, then re-tracks every signal read during execution. This keeps dynamic branches leak-free but pays edge-teardown and edge-rebuild cost even when a binding's dependencies *never change*.
* **Synchronous Batching:** Signal writes flush immediately at the end of `writeSignal` unless explicitly wrapped in `batch(() => ...)`.

#### Solid 2.0 (`@solidjs/signals`) & `alien-signals` (2025–2026 State of the Art)
Influenced by `reactively` and Johnson Chu's **`alien-signals`** (adopted into Vue 3.6+ and benchmarked at the top of `js-reactivity-benchmark`), modern JS reactivity eliminates array churn, recursion, and boolean property bags:
* **Intrusive Doubly-Linked `Link` Edges (Zero `Array`/`Set`/`Map`):** Each dependency edge is a flat 7-field `Link` object participating simultaneously in two doubly-linked lists:
  ```ts
  interface Link {
    version: number;          // Epoch/version for O(1) dependency reuse without unlink
    dep: ReactiveNode;        // Producer
    sub: ReactiveNode;        // Consumer
    prevSub: Link | undefined; nextSub: Link | undefined; // dep's subscriber list
    prevDep: Link | undefined; nextDep: Link | undefined; // sub's dependency list
  }
  ```
  When a computation re-runs and reads the same signals in the same order, the runtime advances `depsTail` and reuses existing `Link` objects in-place (zero allocation, zero unlinking), pruning only trailing unused links afterward.
* **Single-Integer Bitmask State (`ReactiveFlags`):** Multiple boolean flags collapse into one SMI bitmask (`Mutable = 1<<0`, `Watching = 1<<1`, `RecursedCheck = 1<<2`, `Recursed = 1<<3`, `Dirty = 1<<4`, `Pending = 1<<5`), enabling single-instruction bitwise checks (`&`, `|`, `^`) and smaller V8 hidden-class shapes.
* **Iterative Stack Traversal (Zero Recursion):** `alien-signals` implements both `propagate` (push) and `checkDirty` (pull verification) with explicit `do...while` loops and a manual stack/pointer cursor instead of recursive JS function calls—eliminating call-frame overhead and stack-overflow risk on deep graphs.
* **Solid 2.0 Architectural Additions:**
  * **Automatic Microtask Batching:** Explicit `batch()` is removed; writes stage synchronously (reads immediately see updated values) and effects flush automatically on a microtask boundary (with `flush()` escape hatch).
  * **First-Class Async & `createProjection`:** Promises/async iterables live inside the reactive graph (enabling `<Loading>` and `createOptimistic`), while `createProjection` computes keyed/granular derived projections without full re-diffing.

### 1.3 List Reconciliation (`<For>` / `mapArray`, `<Index>`, `reconcileArrays`) & `createSelector`

1. **`<For>` (`mapArray`) + `reconcileArrays`:**
   * `mapArray` caches mapped results by item identity and wraps **each row** in an isolated `createRoot(disposer => ...)` reactive scope so row destruction cleanly disposes row-local signals/effects.
   * `reconcileArrays` applies a 3-tier keyed DOM diff (modeled on `udomdiff` / `ivi` / `stage0`):
     1. **Prefix & Suffix Trim ($O(1)$ per unchanged boundary item):** Advances start/end cursors while old and new nodes match, immediately skipping unchanged items on append/prepend/middle edit.
     2. **Swap Fast-Path:** Detects 2-element swaps (specifically critical for `05_swap1k`) and executes minimal `insertBefore` calls without allocating a key map.
     3. **Map Lookup + LIS (Longest Increasing Subsequence):** For arbitrary permutations, builds a `Map` of remaining new keys, removes deleted nodes, and moves only elements outside the stable increasing subsequence via `insertBefore`.
2. **`<Index>` (`indexArray`):** Keys DOM nodes by array index and passes item values as signals—ideal for primitive lists where DOM nodes stay stationary and only text changes.
3. **`createSelector` ($O(1)$ Row Selection):** In a 1,000-row table, naive `class={selected() === row.id ? 'danger' : ''}` subscribes all 1,000 rows to `selected`, forcing $O(N)$ re-checks on every click. Solid's `createSelector(selected)` maintains a `Map<Key, Set<Computation>>` of active subscribers per key. On selection change from `prevKey` to `nextKey`, it notifies **only** the 1 subscriber for `prevKey` and 1 subscriber for `nextKey`—achieving $O(1)$ updates (essential for `04_select1k`).
4. **`Owner` Disposal Trees:** Every `<For>` item, `<Show>` branch, and component creates an `Owner` node linked to its parent. On unmount, `cleanNode` recursively walks `owner.owned`, runs `onCleanup` callbacks, and detaches every owned computation from upstream signals.

---

## 2. 2025–2026 `js-framework-benchmark` Reality Check

### 2.1 Benchmark Methodology & Exact Weights

Stefan Krause's `js-framework-benchmark` drives real Google Chrome via Puppeteer/CDP under CPU throttling (typically 4×–6× mobile simulation depending on test) and measures **click-to-first-commit** duration (including JS/WASM execution, Blink `Recalculate Style`, `Layout`, `Paint`, and `Composite`).

Since Chrome 118, the overall CPU score is a **weighted geometric mean** of per-test slowdown factors (each framework's median duration divided by the fastest implementation's duration for that test; lower is better, `1.00` = theoretical optimum):

| Benchmark ID | Operation | Official Weight | What It Primarily Stresses |
| :--- | :--- | :---: | :--- |
| `01_run1k` | Create 1,000 rows in empty table | **0.64** | Template cloning, per-row runtime allocation, initial Blink layout |
| `02_replace1k` | Replace 1,000 existing rows with 1,000 new rows | **0.56** | Teardown/Owner disposal + GC + 1k fresh row creation |
| `03_update10th1k_x16` | Update label (`+ " !!!"`) on every 10th row × 16 | **0.56** | Reactive propagation speed, string mutation, text node `.data` updates |
| `04_select1k` | Highlight 1 row on click in 1,000-row table | **0.19** | $O(1)$ selection fan-out (`createSelector` vs $O(N)$ scan), single class toggle |
| `05_swap1k` | Swap row 1 and row 998 in 1,000-row table | **0.13** | Keyed diff swap fast-path, `insertBefore` + Blink table reflow |
| `06_remove-one-1k` | Remove 1 row from 1,000-row table | **0.53** | Single-item teardown, `child.remove()`, Blink table reflow |
| `07_create10k` | Create 10,000 rows at once | **0.56** | Sustained throughput, heap allocation rate, GC pauses, massive layout |
| `08_create1k-after1k_x2` | Append 1,000 rows onto 1,000 existing rows × 2 | **0.55** | Prefix-trim fast-path + incremental allocation without wiping existing rows |
| `09_clear1k_x8` | Clear 1,000 rows × 8 | **0.42** | Bulk DOM clear (`tbody.textContent = ""`) vs per-row disposal overhead |

*(Note the weight distribution: `01_run1k`, `02_replace1k`, `03_update10th1k_x16`, `06_remove-one-1k`, `07_create10k`, and `08_create1k-after1k_x2` account for **~82% of the total weighted score**; `04_select1k` and `05_swap1k` carry lower weights of 0.19 and 0.13 due to high browser paint variance.)*

### 2.2 Cross-Framework Performance Comparison (Keyed Implementations, 2025–2026)

Representative ranges aggregated across Chrome 130–150+ official `js-framework-benchmark` runs (M-series reference runner for ms timings; exact ms vary by Chrome minor version and hardware, while relative slowdown ratios are stable):

| Framework | Paradigm / Runtime | Weighted GeoMean (CPU) | `01_run1k` (ms) | `02_replace1k` (ms) | `03_update10th` (ms) | `04_select1k` (ms) | `05_swap1k` (ms) | `07_create10k` (ms) | Memory Profile (`ready` → `run1k` → `repeated clear`) | Startup / Transfer Weight |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- | :--- |
| **`vanillajs` / `vanillajs-1`** | Direct imperative DOM + `cloneNode` | **`1.00–1.02`** | ~28.8 | ~32.0 | ~13–19 | ~3.3 | ~22.6 | ~387 | Lowest baseline (flat after clear; ~1×) | Minimal (~2–4 KB JS; ~1.0× boot) |
| **`solid` (1.x / 2.0)** | AOT template clone + fine-grained signals | **`1.03–1.12`** | ~29.9 | ~34.8 | ~15–21 | ~3.8–4.5 | ~24–27 | ~410–430 | Very lean (~1.05–1.25× vanilla; slight GC bump on 10k) | Tiny (~5–8 KB gz JS; ~1.05× boot) |
| **`vue-vapor` (3.6 RC)** | AOT Vapor DOM + `alien-signals` | **`1.06–1.22`** | ~30.6 | ~34.5 | ~16–22 | ~4.0–4.8 | ~24–28 | ~415–440 | Lean (VDOM eliminated; close to Solid) | Small (~10–15 KB gz JS) |
| **`svelte` (v5 Runes)** | AOT template clone + compiled runes | **`1.10–1.18`** | ~30.9 | ~36.5 | ~18–24 | ~4.2–5.0 | ~25–30 | ~420–450 | Very lean (minimal runtime footprint) | Tiny (~4–8 KB gz JS) |
| **`sledgehammer` (custom DOM bench)** | Rust/WASM + packed `u32` binary batch + bulk string decode | **`~1.03–1.05`** *(DOM-layer bench)* | ~29–31 | ~32–36 | ~15–20 | ~3.5–4.5 | ~23–26 | ~395–420 | Low linear memory overhead; avoids JS object churn | Small WASM + tiny JS decoder (~15–30 KB gz) |
| **`leptos`** | Rust/WASM fine-grained signals + template clone | **`1.10–1.25`** | ~31–35 | ~36–42 | ~20–28 | ~5.0–7.0 | ~28–35 | ~450–520 | Higher baseline than JS (WASM linear memory + arena + JS handles) | Moderate–Large (~50–150+ KB gz WASM+glue) |
| **`dioxus` (Sledgehammer-backed)** | Rust/WASM VDOM + subtree memo + Sledgehammer batch | **`1.20–1.35`** | ~33–38 | ~38–46 | ~22–32 | ~5.5–8.0 | ~29–38 | ~470–560 | Higher baseline (VDOM arenas + WASM heap) | Larger (~80–200+ KB gz WASM+glue) |
| **`sycamore`** | Rust/WASM fine-grained signals | **`1.30–1.55`** | ~36–44 | ~42–55 | ~25–38 | ~6.5–10 | ~32–42 | ~510–620 | Higher baseline (WASM heap + reactive nodes) | Moderate (~50–120 KB gz) |
| **Stock `wasm-bindgen` / `web-sys`** | Rust/WASM per-call WebIDL FFI + per-string `TextDecoder` | **`1.35–1.60+`** | ~40–50+ | ~48–60+ | ~30–45+ | ~7–11 | ~35–48 | ~550–700+ | Elevated (JS externref slab + glue churn) | Moderate (~40–100 KB gz) |

### 2.3 Key Empirical Lessons from the Leaderboard

1. **The Margin Is Razor-Thin (~3%–12% Total Wall-Clock):** SolidJS is already ~1.03×–1.12× of VanillaJS. You cannot beat SolidJS by "being in WASM" or "using a compiled language"; any naive WASM boundary overhead (even 1–2 ms per 1,000 rows) immediately drops a framework from `1.05×` down to `1.25×` (losing to SolidJS).
2. **Sledgehammer Proves WASM *Can* Match/Beat SolidJS—Only Under Strict Batching:** Standalone Sledgehammer benchmarks score `~1.03–1.05×`, proving that a WASM engine *can* tie or beat SolidJS (`1.04–1.12×`) on DOM throughput—**provided** it collapses all per-node FFI calls into a packed binary command buffer and eliminates per-string `TextDecoder.decode()` overhead.
3. **Why Frameworks Like `vanillajs-1` / Zero-Abstraction Micro-Libs Beat SolidJS:** The only entries consistently faster than SolidJS in keyed results eliminate **reactive graph construction, per-row closures, and per-row Owner disposal trees**, mutating cached node references directly and clearing via bulk `tbody.textContent = ""`.
4. **Memory & Startup Are WASM's Traditional Weak Spots:** Rust/WASM frameworks regularly lose to SolidJS on **ready memory**, **startup bootup**, and **bundle size** because of WASM binary compilation time, linear memory page reservation (64 KB pages), allocator overhead, and JS `externref` handle tables. A Lean 4 framework must explicitly engineer for binary size and flat memory reuse to avoid winning CPU while losing the overall experience.

---

## 3. Where SolidJS Still Pays Overhead (Attack Surface for Beating SolidJS)

Why is SolidJS `1.04×–1.12×` instead of `1.00×`? Because even without a VDOM, SolidJS runs a **general-purpose dynamic JS reactive runtime** on every row. Let's quantify the exact per-row cost in Solid's `js-framework-benchmark` (`main.jsx`).

### 3.1 Per-Row Allocation & CPU Anatomy in SolidJS (1,000 and 10,000 Rows)

In SolidJS's keyed benchmark implementation, each row has an `id`, a `[label, setLabel]` signal, a text binding (`{label()}`), a selection class binding (`class={isSelected(row.id) ? "danger" : ""}` via `createSelector`), and two delegated click handlers (`onClick={[select, row.id]}` and `onClick={[remove, row.id]}`).

*Credit where due (avoiding strawmen):* SolidJS **already avoids** per-row closures for `onClick` via `$$click`/`$$clickData` delegation, and **already achieves** $O(1)$ row selection via `createSelector`.

**Where SolidJS *still* pays unavoidable JS runtime overhead:**

1. **Per-Row Reactive Object Explosion (8–12 JS Heap Objects / Row):**
   For *every single row* instantiated in `01_run1k` (1,000×) or `07_create10k` (10,000×), SolidJS must allocate:
   * 1 `Owner` / root scope object (from `createRoot` inside `mapArray`) + 1 `disposer` closure function + `owned` child array.
   * 1 `SignalState` object for `label` + 2 closures (`getter`, `setter` tuple `[label, setLabel]`) + `observers`/`observerSlots` arrays (1.x) or `Link` head/tail pointers (2.0).
   * 2 `Computation` / `RenderEffect` objects (one for the label text node, one for the `danger` class toggle) + 2 effect callback closures + their `sources`/`sourceSlots` arrays (or 2+ `Link` objects in 2.0).
   * 1 `Map` entry + subscriber set/link inside `createSelector` keyed by `row.id`.
   * **Total for 10,000 rows (`07_create10k`):** **~80,000 to 120,000 JS heap objects** allocated on V8's nursery heap *purely for reactive graph metadata*, completely absent in VanillaJS.
2. **Dynamic Dependency Tracking for Static Topologies:**
   In 95%+ of real UI templates (and 100% of a table row's `{label}` and `class={selected}` bindings), the dependency topology is **statically known at compile time**: `row[i].label` *always and only* feeds `row[i].textNode.data`. Yet SolidJS pays runtime dynamic tracking:
   * On mount: pushes global `Listener` stack, executes closure, calls `readSignal`, allocates/links edge (`observers.push` or `new Link`), pops `Listener`.
   * On every update (`03_update10th1k_x16`):
     * In Solid 1.x: `cleanNode` unlinks all sources via swap-pop, re-runs closure, and re-subscribes from scratch on *every* label update.
     * In Solid 2.0 / `alien-signals`: avoids full unlink via `Link.version` / `depsTail`, but *still* executes push-flag propagation (`Dirty`/`Pending`), effect queue scheduling, `Listener` context save/restore, version checks, and indirect function dispatch.
3. **Owner Tree Teardown on `02_replace1k` and `09_clear1k_x8`:**
   When clearing or replacing 1,000 rows, VanillaJS executes `tbody.textContent = ""` and drops its flat row array (`rows.length = 0`) in **< 0.1 ms of JS**. SolidJS must execute 1,000 `disposer()` closures, recursively calling `cleanNode` on 2,000+ computations, removing 1,000 keys from `createSelector`'s `Map`, and nulling out `Owner` graphs before clearing the DOM.
4. **V8 Generational GC Pauses & Pointer Chasing:**
   Creating and discarding 80k–120k short-lived reactive objects across `02_replace1k`, `07_create10k`, and `09_clear1k_x8` triggers V8 Scavenge (minor GC) and occasional Mark-Compact (major GC) pauses *inside the timed click-to-commit window*. Furthermore, JS objects (`SignalState`, `Computation`, `Link`, closures) are heap-scattered, causing L1/L2 cache misses during 10k-row walks.
5. **Polymorphic / Megamorphic Call Sites in V8:**
   Generic runtime helpers (`insert(parent, accessor, marker, current)`, `readSignal`, `writeSignal`, `setAttribute`, `cleanNode`) are invoked with varying value types (strings, numbers, DOM nodes, arrays, `undefined`) and object shapes across an app, degrading V8 inline caches (ICs) from monomorphic to polymorphic/megamorphic.
6. **Per-Element JS→Blink Boundary Calls & String Churn:**
   While `cloneNode(true)` is batched in C++, SolidJS still makes separate JS→Blink property writes per row (`idText.data = id`, `labelText.data = label`, `a.$$click = ...`, `a.$$clickData = ...`, `span.$$click = ...`, `tbody.appendChild(tr)`). On `03_update10th1k_x16`, JS allocates 1,600 new concatenated `ConsString`/flat strings (`label + " !!!"`) and crosses V8→Blink 1,600 times.

### 3.2 Realistic Benchmark Feasibility Matrix: Where Lean 4 → WASM Can vs. Cannot Beat SolidJS

Crucially, in Chrome traces of `js-framework-benchmark`, **Blink C++ rendering (`Recalculate Style` + `Layout` + `Paint` + `Composite`) consumes ~60%–85% of total wall-clock time** for identical DOM trees. That portion is an **immovable browser floor**. Any framework can only compete on the remaining **15%–40% Script/WASM + DOM-mutation slice** (and on avoiding GC pauses that inflate the total).

| Benchmark | Browser Render Floor (Layout/Style/Paint) | SolidJS Overhead Slice (Attack Surface) | Can Lean 4 → WASM Beat SolidJS? | Concrete Mechanism / Hard Constraint |
| :--- | :---: | :---: | :---: | :--- |
| **`07_create10k`** (w=0.56) | ~70–75% (~280–310 ms) | **High** (~25–45 ms over Vanilla: 100k reactive objects + GC) | **YES (Strongest Win)** | Zero per-row closures/Owners; flat SoA row table in WASM; single JS batch loop clones 10k templates + fills text without per-row WASM crossings; no V8 GC pause. |
| **`02_replace1k`** (w=0.56) | ~75–80% (~25–28 ms) | **High** (~3–4 ms over Vanilla: 1k disposers + 1k fresh reactive graphs) | **YES (High Confidence)** | $O(1)$ bulk arena/slot reset in WASM + single `CLEAR_CONTAINER` opcode (`tbody.textContent = ""`) + batched 1k clone-and-fill. |
| **`09_clear1k_x8`** (w=0.42) | ~80–85% | **Medium-High** (1k Owner disposals × 8) | **YES (High Confidence)** | Zero per-row disposers for static-topology rows; $O(1)$ slot-table reset + `tbody.textContent = ""`. |
| **`01_run1k`** (w=0.64) | ~80–85% (~24–26 ms) | **Medium** (~1–2 ms over Vanilla) | **YES (Modest, 1–3% faster)** | Batched `CLONE_ROWS` opcode runs entirely in tight monomorphic JS loop reading flat linear memory; zero reactive graph allocation. |
| **`08_create1k-after1k_x2`** (w=0.55) | ~80% | **Medium** (~2–4 ms over Vanilla) | **YES (Modest)** | Prefix-skip + batched append via `DocumentFragment` or direct `appendChild` inside JS batch interpreter. |
| **`03_update10th1k_x16`** (w=0.56) | ~60–70% | **Medium** (1,600 signal dispatches + `cleanNode`/version checks + JS string allocs) | **YES—ONLY WITH STRING FAST-PATH** | **Danger zone for WASM!** Naive UTF-8→UTF-16 `TextDecoder` on 1,600 strings will *lose* to SolidJS. Wins *only* with compiled static dispatch (zero reactive tracking) + single bulk UTF-8 decode / ASCII fast-path / delta-append or interned string-table opcodes. |
| **`04_select1k`** (w=0.19) | ~85–90% (~3.0 ms) | **Tiny** (~0.5–1.0 ms; `createSelector` is already $O(1)$) | **TIE / TINY WIN** | Direct `prevSelectedRow` → `nextSelectedRow` integer diff emitting 2 `SET_CLASS` ops in 1 WASM→JS flush. No `Map` lookup. |
| **`05_swap1k`** (w=0.13) | ~90–95% (~21–22 ms table reflow) | **Tiny** (~1–3 ms) | **TIE / TINY WIN** | $O(1)$ swap detection emitting 2 `INSERT_BEFORE` ops; Blink table layout completely dominates. |
| **`06_remove-one-1k`** (w=0.53) | ~85–90% | **Small** (single Owner disposal + `remove()`) | **TIE / TINY WIN** | $O(1)$ swap/slot removal in WASM + 1 `REMOVE_NODE` op; zero Owner walk. |
| **Memory (`run` / `clear`)** | Baseline Chrome DOM | Extra ~1–4 MB JS reactive objects | **TIE OR WIN ON CHURN; WATCH BASELINE** | Flat WASM linear memory + Perceus FBIP reuse gives rock-solid zero-leak `repeated clear memory`, *if* initial WASM heap + JS handle table are kept tiny. |
| **Startup / Bundle Size** | Browser parse/compile | Tiny (~5–8 KB gz JS) | **HARDEST TO BEAT** | WASM has fixed runtime + compile overhead. Must keep `.wasm` < 30–50 KB gz and use `WebAssembly.instantiateStreaming` to stay competitive. |
| **Complex Reactive Compute (`js-reactivity-benchmark`)** | 0% (pure compute) | JS graph traversal + boxing | **YES (Massive Win, 2×–10×)** | Static topological unrolling + unboxed Lean scalars + Perceus FBIP in native WASM SIMD/i32 instructions crush JS dynamic signal graphs. |

### 3.3 Hard Floors & Fatal Traps (How WASM Frameworks Lose to SolidJS)

Any of the following architectural mistakes **guarantees** losing to SolidJS regardless of how fast Lean 4 compiles:

1. **Fatal Trap #1: Per-DOM-Operation WASM → JS FFI Calls.** Calling an imported JS function per element/attribute/text node (like stock `wasm-bindgen`/`web-sys`) pays boundary crossing + JS wrapper overhead thousands of times (`1.35×–1.60×`, losing badly to SolidJS).
2. **Fatal Trap #2: Per-String `TextDecoder.decode()` Calls.** UTF-8 (Lean/WASM) → UTF-16 (JS/DOM) transcoding via `TextDecoder.decode` has high fixed call overhead (~100–300 ns per call). Calling it 1,000 times on `01_run1k` or 1,600 times on `03_update10th1k_x16` adds multi-millisecond penalties that erase all WASM gains.
3. **Fatal Trap #3: Virtual DOM Diffing or Boxed Per-Row Closures in Lean.** Allocating Lean `Closure` objects (`lean_alloc_closure`) per row or diffing virtual trees recreates the exact allocation overhead we are trying to beat (and adds Perceus RC `inc`/`dec` traffic on every frame).
4. **Fatal Trap #4: Atomic RC or Heavy `libleanrt` / GMP on Hot Paths.** Browser WASM UI runs single-threaded; atomic refcount instructions (`i32.atomic.rmw`) are pure waste, and arbitrary-precision `Nat` (GMP) for indices/IDs/lengths kills throughput and bloats binary size.
5. **Fatal Trap #5: Mirroring Dynamic JS Signal Graphs 1-for-1 in WASM.** Porting `alien-signals` directly into WASM still pays dynamic link bookkeeping while *adding* WASM↔JS boundary cost—meaning at best you tie SolidJS, never beat it.

---

## 4. Concrete Performance Architecture Requirements (Mandatory Invariants)

To **measurably beat SolidJS** on `js-framework-benchmark` (targeting **`0.99×–1.04×` weighted geometric mean**—beating Solid's `1.04×–1.12×` and matching `vanillajs`/`sledgehammer`—while crushing Solid on compute-heavy reactive graphs), our Lean 4 → WASM framework MUST enforce the following **10 architectural invariants**.

### Invariant 1: Compile-Time Static Dependency Graphs (Eliminate Dynamic Tracking by Default)
* **Requirement:** Lean 4's elaborator/macro compiler must analyze reactive expressions at compile time and classify every binding into **Static Topology** vs. **Dynamic Topology**.
* **Mechanism:**
  * For **Static Topology** (95%+ of bindings, including all element text/attribute/class/style bindings and fixed derived values): emit **zero** runtime `Link` nodes, **zero** subscriber arrays, and **zero** `Listener` context tracking. Instead, compile a direct static fan-out table / specialized update function: mutating `SignalSlot k` directly sets dirty bits in a compact `UInt64` bitset (or directly invokes the inlined static consumer in compile-time topological order).
  * Reserve dynamic subscription graphs (compact arena-indexed doubly-linked lists modeled on `alien-signals`, *never* heap-allocated closures) strictly for genuinely dynamic control-flow boundaries (`Show`, `Switch`, dynamic keyed maps).
* **Why it beats SolidJS:** Completely eliminates Solid's #1 runtime tax—all 8–12 reactive bookkeeping objects per row and all `readSignal`/`cleanNode`/version-check overhead on updates.

### Invariant 2: Flat Struct-of-Arrays (SoA) & Slot-Indexed Arena Storage
* **Requirement:** Store reactive state, keyed list rows, and DOM node handles in contiguous flat typed arrays indexed by unboxed `UInt32` slot IDs—never pointer-rich object graphs.
* **Mechanism:**
  * Represent a keyed list's row state in **SoA layout** (`ids: Array UInt32`, `labels: Array String` or packed UTF-8 byte slab + `(offset, len)` pairs, `domHandles: Array UInt32`), indexed by dense `rowIdx : UInt32`.
  * Track dirty rows/signals with flat `UInt64` bitsets (64 slots per machine word; scanning 1,000 rows for dirty flags takes just **16 `UInt64` iterations** using `ctz`/trailing-zero bit-tricks).
  * Use region/arena bulk ownership instead of per-row `Owner` trees: a `<For>` container owns a contiguous slab of rows; clearing the list resets the slab length to `0` in **$O(1)$** with zero per-row disposer calls (unless a row statically declares an `onCleanup` side effect, tracked via a compile-time flag `hasCleanup : Bool`).
* **Why it beats SolidJS:** Eliminates per-row `Owner` objects, `disposer` closures, V8 pointer chasing, and `02_replace1k`/`09_clear1k_x8` teardown spikes.

### Invariant 3: Zero-Closure Row Creation & Defunctionalized Update Dispatch
* **Requirement:** Creating or updating a list row must perform **zero closure allocations** in both Lean WASM and JS.
* **Mechanism:**
  * Each compiled template `T` has a static compile-time descriptor (`templateId : UInt16`, static HTML string registered once at boot, fixed number of dynamic binding slots `K`).
  * Event handlers are **defunctionalized** at compile time into `(handlerId : UInt16, payload : UInt32)` pairs (e.g., `(CLICK_SELECT, rowId)` and `(CLICK_REMOVE, rowId)`), matching Solid's `$$clickData` zero-closure property without storing JS function objects on DOM nodes.
  * Row updates dispatch via static `match` tables over `UInt16` binding IDs, fully inlined and monomorphized by Lean 4 (`@[inline]`, `@[specialize]`) into direct WASM `br_table` jumps.
  * Use Lean 4's **Perceus FBIP (Functional But In-Place)** (`reset`/`reuse`) and unboxed `UInt32`/`Float` primitives (`USize` / `UInt32`, never `Nat`) so state transitions mutate uniquely owned arrays in-place with zero heap churn.

### Invariant 4: Sledgehammer-Class Batched Binary DOM Command Buffer over Shared Linear Memory
* **Requirement:** **Zero** per-DOM-operation WASM → JS calls. Every frame/event flush crosses the WASM → JS boundary **exactly once**, passing `(opBufPtr, opWordCount, strBufPtr, strByteLen)`.
* **Mechanism:**
  * **Packed 4-Opcode `u32` Stream:** Follow Sledgehammer's `u32` chunking trick—pack four 8-bit opcodes into each `Uint32` word so the JS interpreter reads `Uint32Array[i]` once per 4 ops and unpacks via bitwise shifts (`op & 0xFF`, `(op >>> 8) & 0xFF`, ...), minimizing typed-array boundary reads.
  * **Monomorphic JS Handle Slab:** Maintain a flat JS `nodes: Node[]` array indexed by `u32` handle ID (with a free-list stack for handle recycling). WASM allocates handle IDs deterministically (`u32` bump + free-list) so WASM never needs synchronous return values from JS during DOM creation!
  * **Single-Byte Tag & Attribute Enums:** Standard HTML tags, attributes, and class names compile to 1-byte enum IDs mapped to pre-allocated JS string constants—never transmitted as UTF-8 strings.

### Invariant 5: High-Speed String Bridge (Shared String Table + Bulk Decode + ASCII Fast-Path + Mutation Opcodes)
* **Requirement:** Eliminate the UTF-8 → UTF-16 WASM boundary penalty that cripples `01_run1k`, `07_create10k`, and `03_update10th1k_x16`.
* **Mechanism (4-Layer String Strategy):**
  1. **Static Interned String Table (0 bytes transmitted):** All string literals known at compile time (CSS classes like `"danger"`, static labels, punctuation like `" !!!"`) are emitted into a JS-side static string table `STR[id]` at module init. WASM references them by `u16` index.
  2. **Single Bulk `TextDecoder.decode()` per Batch:** For dynamic UTF-8 strings emitted in a flush, WASM writes all bytes contiguously into a single `strBuf` and writes `(charLen)` into the op stream. The JS interpreter decodes the entire batch in **one** `textDecoder.decode(mem.subarray(ptr, ptr + totalBytes))` call and slices substrings (`batchStr.slice(pos, pos + len)`).
  3. **ASCII `String.fromCharCode` Fast-Path for Small Batches:** When `totalBytes < ~128` and pure ASCII (flagged by a 1-bit header flag set in WASM), bypass `TextDecoder` entirely via an unrolled `String.fromCharCode(...)` loop to avoid `TextDecoder`'s constant invocation tax (crucial for single-row updates).
  4. **Specialized Text-Mutation & Integer Opcodes:**
     * `SET_TEXT_INT(nodeId, i32Val)`: Formats integer IDs (e.g., row `id` column `1..10000`) directly on the JS side (`node.data = "" + val` or `node.data = val`), completely avoiding `Int -> UTF-8` formatting in WASM *and* UTF-8 → UTF-16 decoding in JS!
     * `APPEND_STATIC_TEXT(nodeId, staticStrId)` / `SET_TEXT_PARTS(nodeId, strIdA, strIdB, ...)`: Allows patterns like `label := label ++ " !!!"` (or dictionary-composed strings) to mutate or assemble strings without re-transcoding unchanged bytes across WASM → JS. *(Note: must remain general-purpose framework primitives like `Rope`/string-builder text bindings, never benchmark-specific cheats!)*

### Invariant 6: Compiled JS-Side Template Cloning & Row-Batch Instantiation
* **Requirement:** Combine SolidJS's `<template>` + `cloneNode(true)` + static `firstChild`/`nextSibling` walker with Sledgehammer's batch interpreter so creating 1,000 or 10,000 rows executes inside a tight monomorphic JS loop.
* **Mechanism:**
  * At compile time, Lean 4 emits a tiny template registry in the generated JS shim: for each template `T`, a pre-compiled JS factory function that calls `tmpl.cloneNode(true)`, walks the static `firstChild`/`nextSibling` path to extract the `K` dynamic node handles into `nodes[baseHandle .. baseHandle + K]`, sets integer event data attributes (e.g., `el.__ev = rowId`), and writes initial text/class bindings directly from the packed linear-memory buffer.
  * A single WASM opcode `MOUNT_LIST_BATCH(parentHandle, templateId, count, dataPtr)` lets JS clone, wire, populate, and append `count` rows into a `DocumentFragment` (or directly into `tbody`) in **one tight monomorphic V8 loop** with zero per-row WASM calls and zero per-row JS object/closure allocations!
  * **Impact:** This directly matches `vanillajs-1`'s inner loop speed on `01_run1k`, `02_replace1k`, `07_create10k`, and `08_create1k-after1k_x2`, beating SolidJS by the entire cost of Solid's reactive graph setup and V8 GC pauses.

### Invariant 7: Single-Listener Delegated Events with 3-Integer WASM Dispatch
* **Requirement:** Zero `addEventListener` calls per row and zero JS closure allocations per event binding.
* **Mechanism:**
  * One delegated listener on `document` per used event type (tree-shaken at compile time).
  * Instead of `el.$$click = fn; el.$$clickData = id`, stamp a single packed 32-bit integer (or two `u32` fields: `el.__h = handlerId; el.__d = payload`)—or store the event target's `(handlerId, payload)` in a parallel typed array indexed by DOM node handle.
  * On event, JS invokes a single WASM export: `wasm_dispatch_event(handlerId: i32, payload: i32, eventKind: i32)`. WASM mutates flat SoA state, fills the binary op-buffer, and JS immediately flushes the DOM buffer in the same turn (synchronous flush at end of event handler, matching Chrome's single-frame click-to-commit window without extra microtask hops when unnecessary).

### Invariant 8: $O(1)$ Keyed Selection, $O(1)$ Swap Fast-Path, LIS Diff, and $O(1)$ Bulk Clear
* **Requirement:** Never lose on keyed list micro-benchmarks (`04_select1k`, `05_swap1k`, `06_remove-one-1k`, `09_clear1k_x8`).
* **Mechanism:**
  * **Built-in Indexed Selection Primitive (`Selector`):** Instead of a JS `Map` like Solid's `createSelector`, compile keyed equality checks (`selected == row.id`) against a flat `key -> rowSlot` lookup (or direct `prevSelectedSlot : UInt32`, `currSelectedSlot : UInt32` when tracking single selection). Changing selection emits exactly 2 `SET_CLASS` opcodes in **~10 nanoseconds** of WASM.
  * **Keyed List Reconciler in WASM:** Implement the full 3-tier `reconcileArrays` in Lean/WASM using flat `UInt32` arrays (prefix trim → suffix trim → 2-row swap fast-path → open-addressed hash table + LIS move minimization), emitting minimal `MOVE_BEFORE` / `REMOVE_NODE` / `MOUNT_LIST_BATCH` opcodes.
  * **Bulk Clear Fast-Path:** When new list length is `0` (or full replacement with 0 surviving keys), emit a single `CLEAR_CHILDREN(parentHandle)` opcode executing `parent.textContent = ""` and recycling the handle range in $O(1)$, bypassing per-node `removeChild` and per-row disposal.

### Invariant 9: Zero-Glitch Batched Scheduling without Unnecessary Microtask Latency
* **Requirement:** Guarantee glitch-free topological execution per event turn with minimal scheduler overhead.
* **Mechanism:**
  * Inside an event callback (`wasm_dispatch_event`), multiple state writes accumulate dirty bits in flat bitsets and flush **once synchronously** right before returning to JS (which then immediately executes the binary DOM op-buffer within the same event task).
  * Static dependency edges are topologically sorted **at compile time** (an acyclic DAG guaranteed by Lean's type/elaborator pass, or statically layered by depth), so flushing is a linear scan over dirty layers—zero runtime cycle-check overhead, zero recursive `checkDirty`, zero glitches.

### Invariant 10: Lean WASM Binary Size, Startup Budget, and Flat Memory Discipline
* **Requirement:** Keep startup and memory metrics competitive with JS frameworks so CPU wins aren't negated by WASM boot latency or memory bloat.
* **Target Budgets (for `js-framework-benchmark` app):**
  * **Stripped WASM binary:** Target **< 30–50 KB gzipped** (compiled with `-Os`/`-Oz`, LTO, `wasm-opt -Oz`, dead-code elimination, **no `libgmp`**, **no `libuv`**, **no pthreads/atomics**, minimal bump/freelist C allocator replacing `mimalloc`).
  * **JS shim:** Target **< 2–3 KB gzipped** (monomorphic op-buffer decoder, template registry, handle slab, delegated event router).
  * **Single-Threaded Non-Atomic Perceus RC:** Compile Lean's runtime with `LEAN_SINGLE_THREADED` so `lean_inc`/`lean_dec` compile to plain non-atomic `i32.add` (and exploit Lean's borrow inference + unboxed structs to eliminate RC traffic on hot UI loops altogether).
  * **Streaming Instantiation:** Load via `WebAssembly.instantiateStreaming(fetch(...))` so V8 Liftoff compiles WASM while bytes stream over the network.
  * **Flat Memory Under Churn:** Recycle both WASM slot-arena entries and JS DOM handle slab indices (nulling removed DOM references in `nodes[id] = null` so Blink immediately frees detached DOM trees), guaranteeing flat `repeated clear memory` and `replace memory`.

---

## 5. Summary Scorecard: Architectural Blueprint to Beat SolidJS

| Dimension | SolidJS (1.x / 2.0) | Lean 4 → WASM Target Architecture | Expected Advantage |
| :--- | :--- | :--- | :--- |
| **DOM Creation** | `cloneNode(true)` + `firstChild`/`nextSibling` | Same `cloneNode(true)` + path walkers, batched inside JS loop via `MOUNT_LIST_BATCH` | **Matches Vanilla; beats Solid** (zero per-row reactive setup) |
| **Dependency Tracking** | Dynamic runtime arrays (`1.x`) or 7-field `Link` lists (`2.0`) | **Compile-time static DAG** + flat `UInt64` dirty bitsets (dynamic arena only for dynamic branches) | **Eliminates 100% of static tracking cost** |
| **Per-Row Allocations** | 8–12 JS heap objects/row (`Owner`, signals, effects, closures) | **0 closures, 0 Owners**; flat SoA `UInt32` slot rows in WASM linear memory | **Eliminates 80k–120k GC objects on 10k rows** |
| **DOM Interop / Strings** | Native JS direct property writes | Packed `u32` op-buffer (1 flush/frame) + static string table + single bulk `TextDecoder` / ASCII fast-path + `SET_TEXT_INT` | **Neutralizes WASM boundary tax** (Sledgehammer-class) |
| **Teardown / Clear** | Per-row `disposer()` walking `Owner` tree + `Map` deletes | $O(1)$ arena reset + single `CLEAR_CHILDREN` (`tbody.textContent = ""`) | **Beats Solid cleanly on `replace1k` & `clear1k`** |
| **Events & Selection** | `delegateEvents` + `$$clickData`; `createSelector` (`Map`) | `delegateEvents` + packed integer `(handlerId, payload)`; direct `prevSlot`/`currSlot` $O(1)$ diff | **Matches/beats Solid with zero `Map` overhead** |
| **Target Benchmark Score** | `1.03×–1.12×` weighted GeoMean | **`1.00×–1.04×` weighted GeoMean** (measurable win on `create10k`, `replace1k`, `clear1k`, `run1k`, and reactive compute) | **Measurably faster than SolidJS in real Chrome** |
