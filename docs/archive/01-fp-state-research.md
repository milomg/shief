# Modern Functional Programming Web/UI State Architectures: Research & Synthesis for a High-Performance Lean 4 → WASM Web Framework

> **Scope**: Survey of OCaml, Haskell, PureScript, and Rust/WASM reactive & state-management architectures (verified against 2025–2026 library designs), followed by a deep architectural synthesis tailored to **Lean 4 compiled to WebAssembly** with the explicit goal of being **cleaner than mainstream FP UI frameworks and measurably faster than SolidJS**.

---

## Executive Summary

Across modern functional UI frameworks—OCaml's **Bonsai/Incremental**, **Lwd**, and **Note/Brr**; Haskell's **Reflex-DOM**, **Miso**, **Shpadoinkle**, **Concur**, and **Hyperbole**; PureScript's **Halogen**; and Rust's WASM leaders (**Leptos**, **Sycamore**, **Dioxus**)—one convergence stands out clearly:

1. **Setup-once topology + fine-grained dataflow beats whole-tree VDOM diffing.** Every framework that achieves sub-millisecond updates separates *graph construction* (building the reactive topology once per component mount) from *steady-state propagation* (updating only the affected values/sinks). Where Jane Street's `Bonsai_web` still pays a VDOM diff at the sink, `Note_brr.Elr`, `Reflex-DOM`, `SolidJS`, and `Leptos Tachys` wire reactive nodes directly to DOM mutations.
2. **Push-pull (or 3-state dirty/check/clean) with early cutoff is the winning propagation algorithm.** Pure push causes redundant recomputations and glitches; pure pull lacks change-skipping on deep trees. Both Jane Street's `Incremental` (height-indexed heap + early cutoff) and `Leptos reactive_graph` (Reactively-inspired 3-state push-pull + early cutoff) achieve glitch-freedom and minimal recomputation.
3. **Strict-language ergonomics have solved the monadic FRP boilerplate problem.** Jane Street's 2024–2026 **`Bonsai.Cont` / `local_ Bonsai.graph`** rewrite eliminated the split between `Value.t` and `Computation.t` (and `let%sub` ceremonies) by passing a scoped graph token, while **Leptos 0.7/0.8 `reactive_stores`** and **Dioxus 0.7 Stores** solved the "signal-of-struct vs. struct-of-signals" dilemma via macro-derived per-field reactive paths.
4. **Lean 4's Perceus RC + FBIP + Metaprogramming create a unique opportunity to beat SolidJS.**
   - Because Perceus RC has **no cycle collector**, storing reactive nodes as heap closures with cyclic parent/child pointers is a fatal anti-pattern. Instead, a **flat, integer-indexed Struct-of-Arrays (SoA) arena** (`SignalId := UInt32`, `NodeId := UInt32`) uniquely owned via `ST`/linear discipline eliminates RC cycles *and* triggers Lean 4's **FBIP (`reset`/`reuse`) in-place mutation** with zero allocation on steady-state updates.
   - Because Lean 4 has **full `MetaM` elaboration and macros**, the compiler can extract **static dependency graphs at compile time**—pre-sorting static bindings topologically and generating specialized unboxed update closures (`@[inline]`, `@[specialize]`). This eliminates SolidJS's runtime dynamic dependency tracking sets, closure-per-row allocations, and polymorphic JS dispatch.

**Top Recommended Architecture**: **Staged Static-First Arena Signals + Path-Indexed Reactive Stores** (combining Bonsai's statically-scoped graph topology, Leptos `reactive_graph` + `reactive_stores`, Reflex's `PatchMapWithMove` keyed collection diffs, and Lean 4 compile-time static DAG specialization).

---

## 1. OCaml UI & Incremental/Reactive Libraries

### 1.1 Jane Street's Bonsai + Incremental

**Bonsai** (built atop Jane Street's **Incremental** self-adjusting computation engine) is arguably the most battle-tested large-scale FP UI architecture in production (powering dense, high-frequency trading UIs via `bonsai_web` and terminal apps via `bonsai_term`).

#### Underlying Engine: `Incremental` Stabilization DAG
- **Two-phase execution**: Mutations to input variables (`Var.t`) do *not* immediately propagate. Changes accumulate until an explicit `stabilize()` pass runs (naturally batching multiple mutations per frame).
- **Pseudo-topological height & Recompute Heap**:
  - Every node in the DAG maintains a `height` strictly greater than all its inputs (`height(node) > max(height(inputs))`).
  - During `stabilize()`, dirty nodes are placed in a **height-indexed priority queue (`recompute_heap`)** (implemented as an array of linked lists indexed by integer height for $O(1)$ amortized push/pop rather than a binary heap!).
  - Nodes are popped in strictly increasing height order, guaranteeing **glitch freedom** (every dependency is finalized before any dependent evaluates).
  - Dynamic graph changes via `bind` (monadic dependency where a node's value chooses a new subgraph) are handled by adjusting heights of newly attached nodes—potentially lazily/conservatively ("pseudo-topological") to avoid global re-sorts.
- **Early Cutoff (`cutoff`)**: Each node compares its newly computed value against its previous value (default `phys_equal`, customizable via `Cutoff.t`). If equal, propagation stops immediately along that outgoing edge—critical for pruning unchanged subtrees.
- **Liveness tracking (`necessary` nodes)**: Only nodes reachable from an active `Observer.t` are marked *necessary* and kept in the stabilization graph. Unobserved subgraphs do zero work.

#### Bonsai's Evolution: From `Value.t`/`Computation.t` (`Proc`) to `Bonsai.Cont` (`local_ Bonsai.graph`)
Historically (the `Bonsai.Proc` API), Bonsai separated two types:
- **`'a Value.t`**: A time-varying reactive value (applicative only: `let%arr`, no state, no dynamic structure).
- **`'a Computation.t`**: A blueprint for a stateful, incremental component/state-machine (instantiated via `let%sub`).

While clean semantically, `Proc` forced heavy `let%sub` boilerplate and awkward conversions between `Value.t` and `Computation.t`. In **2024–2026 (`Bonsai.Cont` / Local Graph API)**, Jane Street unified the API using OCaml's **local mode (`local_` / `@ local`)**:
- There is now a single reactive value type **`'a Bonsai.t`** (equivalent to the old `Value.t`) and a scoped graph builder token **`Bonsai.graph @ local`**.
- Stateful components are ordinary OCaml functions taking `local_ Bonsai.graph`:
  ```ocaml
  let counter (graph @ local) =
    let count, set_count = Bonsai.state 0 graph in
    let%arr count and set_count in
    Vdom.Node.button [ Vdom.Attr.on_click (fun _ -> set_count (count + 1)) ]
      [ Vdom.Node.text (Int.to_string count) ]
  ```
- **Compile-time escape prevention**: Because `graph` is `local_`, OCaml's mode checker statically forbids capturing `graph` inside heap closures (such as `on_click` handlers or `let%arr` bodies). Graph topology is strictly constructed during initialization/structural transitions and cannot be accidentally mutated during dataflow evaluation.

#### Key Bonsai State & Modularity Primitives
- **Local State (`Bonsai.state`, `Bonsai.state_machine`)**: Component-local state is encapsulated inside the computation graph and automatically scoped to its call-site identity (no string keys or global model plumbing like raw TEA). State transitions return pure `Effect.t` values scheduled outside stabilization.
- **Keyed Collections (`Bonsai.assoc`)**: Maps a `('k, 'v, 'cmp) Map.t Bonsai.t` to a `('k, 'res, 'cmp) Map.t Bonsai.t` by creating an isolated stateful sub-computation per key. Uses `Incr_map` (`Map.symmetric_diff` with physical-equality short-circuiting on balanced trees) so modifying 1 key in a 10,000-entry map costs **$O(\log N)$** rather than $O(N)$—and preserves per-key local state across updates.
- **Scoped Lifecycles (`Bonsai.scope_model`)**: Isolates a subtree's internal state by a dynamic key (e.g., active tab or route ID); switching keys swaps/resets state cleanly.
- **Implicit Context (`Bonsai.Dynamic_scope`)**: Dynamically scoped read-only context (like React Context) threaded down the computation graph without prop drilling, while still participating in incremental cutoff.
- **Cycles (`Bonsai.fix`)**: Because OCaml is strict, recursive components or mutual state dependencies use an explicit `Bonsai.fix` combinator (or feed `Effect.t` actions back into a `state_machine`), preventing infinite recursion during graph construction.

#### `Incr_dom` vs. `Bonsai_web` & The VDOM Bottleneck
- `Incr_dom` was Jane Street's predecessor: a single global TEA model lifted into `Incremental`, with incremental view functions (`Incr_map`). It lacked composable local state, leading directly to Bonsai.
- **Crucial performance takeaway for Lean 4**: Despite `Incremental`'s sophistication, **`Bonsai_web` still outputs `Virtual_dom.Vdom.Node.t`** at the leaves of the computation graph and diffs the resulting VDOM tree against the previous VDOM tree (relying heavily on `Vdom.Node.lazy_` / thunk physical equality to skip unchanged subtrees). While far faster than naive React, producing and diffing `Vdom.Node.t` objects still allocates virtual nodes on every dirty component and cannot match SolidJS's direct surgical DOM mutations without replacing the VDOM sink.

---

### 1.2 Lwd (Lightweight Reactive Documents) & Nottui

Created by Frédéric Bour, **Lwd** is a minimalist (~500 LOC core) OCaml incremental computation library originally built for **Nottui** (terminal UIs) and also bridged to the browser via `brr-lwd` / `tyxml-lwd`.

#### Architecture: Push-Invalidation + Lazy Pull DAG
Unlike Jane Street's `Incremental` (which maintains a height-ordered recompute heap and eagerly stabilizes all dirty necessary nodes), **Lwd** uses an ultra-lightweight **invalidation-push / evaluation-pull** model:
- **Graph nodes (`'a Lwd.t`)**: Built from `Lwd.var`, `Lwd.pure`, `Lwd.map`, `Lwd.map2`, and monadic `Lwd.join` (`'a Lwd.t Lwd.t -> 'a Lwd.t`).
- **Parent pointers for push invalidation**: Active nodes maintain a compact set/list of parent pointers (subscribers). When `Lwd.set` mutates an `Lwd.var`, Lwd recursively walks *up* parent pointers marking ancestors as `invalid` (dirty), stopping immediately if a node is already marked invalid. **Zero recomputation happens during `set`.**
- **Lazy pull from `Lwd.Root`**: When the UI loop samples an observed root (`Lwd.quick_sample`), Lwd walks *down* only through invalidated branches, recomputing and caching results on demand.
- **Reference-counted liveness (`Lwd.Root` / `acquire` / `release`)**: Lwd tracks how many active roots depend on each node. When a branch of `Lwd.join` switches away, the old sub-DAG's refcount drops to 0 and its parent links are immediately detached—**deterministic resource/subscription cleanup** without weak references or GC finalizers!
- **Glitch freedom**: Because recomputation only happens during a top-down pull after all invalidations have finished, a diamond node is evaluated at most once per sample—glitch-free without needing a height heap!
  - *Caveat*: Lwd's basic invalidation does **not** perform early cutoff during push; if a leaf changes from `2` to `2` (or `x % 2` stays `0`), all ancestors are marked invalid and re-pulled unless manually guarded with equality checks.

#### Incremental Collections: `Lwd_seq` & `Lwd_table`
Lwd's collection design is unusually clean and directly relevant to Lean 4:
- **`Lwd_seq.t`**: An incremental balanced binary tree of sequences supporting $O(\log N)$ concatenation, mapping, and monoidal reduction (`Lwd_seq.Balanced` / `Lwd_seq.Reducer`). Changes to a single element only invalidate the $O(\log N)$ spine to the root, allowing UIs to maintain large ordered lists without $O(N)$ list reconstruction.
- **`Lwd_table.t`**: An imperative doubly-linked/mutable table where each row returns a typed `row` handle (`Lwd_table.append`, `Lwd_table.set`, `Lwd_table.remove`). Mutating a single row in-place is **$O(1)$**, and `Lwd_table.reduce` feeds directly into `Lwd_seq` for incremental rendering.

---

### 1.3 Note & Brr (OCaml FRP without VDOM)

Designed by Daniel Bünzli (*Erratique*), **Note** is the modern successor to OCaml's classic `React` FRP library, paired with **Brr** (idiomatic `js_of_ocaml` browser API bindings) and **`Note_brr`** (`Elr` / `Evr`).

#### Core Design Highlights
- **Discrete Events (`'a E.t`) & Continuous Signals (`'a S.t`)**: Synchronous, step-based FRP. Each external event runs inside an atomic `Step.t`, propagating through the DAG in topological order for **glitch freedom**.
- **Explicit Observer Lifetimes (`Note.Logr`)**: Bünzli's earlier `React` library used OCaml weak pointers to GC unused reactive nodes—which notoriously caused subtle bugs where unreferenced intermediate signals were silently garbage-collected mid-app! `Note` replaces weak pointers with explicit **`Logr.t`** observer handles (`Logr.hold`, `Logr.destroy`). Nodes live as long as a `Logr.t` observes them, and disposal is deterministic.
- **Delayed Recursion (`E.fix`, `S.fix`)**: Cyclic state graphs (e.g., a counter depending on its own previous value + increment events) use explicit delayed fixed-point combinators (`S.fix init (fun self -> ...)`), avoiding both lazy thunks and runtime infinite loops.
- **Direct-to-DOM Sinks (`Note_brr.Elr`) — Zero VDOM**:
  - Rather than building a Virtual DOM, `Note_brr.Elr` attaches `Note` signals directly to real browser `El.t` nodes: `Elr.def_children`, `Elr.def_at` (attributes), `Elr.def_class`, `Elr.def_txt`.
  - **Limitation**: `Elr.def_children : El.t -> El.t list S.t -> unit` replaces/reconciles child lists coarsely unless carefully structured; `Note` lacks a built-in keyed move-patch primitive as sophisticated as Reflex's `PatchMapWithMove` or SolidJS's `<For>`.

---

### 1.4 Melange & ReasonReact Patterns

**Melange** compiles OCaml/ReasonML directly to idiomatic, tree-shakeable ES6 JavaScript (integrated with Dune), and **ReasonReact** provides type-safe bindings to React 18/19.
- **State Model**: Standard React hooks (`React.useState`, `React.useReducer`, `React.useContext`, `React.useMemo`) typed with OCaml ADTs and exhaustive pattern matching.
- **Lessons for Lean 4**:
  - ReasonReact proves that **ergonomic JSX-like syntax + exhaustive ADT reducers** make UI code joyful to write.
  - However, it inherits **React Fiber's full VDOM reconciliation overhead**, hook-ordering rules, closure recreation on every render, and JS GC pressure—putting it far behind SolidJS on benchmarks. It is a useful benchmark for *ergonomics*, not *runtime architecture*.

---

## 2. Haskell, PureScript, and Rust/WASM UI & State Architectures

### 2.1 Reflex & Reflex-DOM (Haskell Push-Pull FRP)

**Reflex** (and `reflex-dom`, built by Obsidian Systems) is the most mature pure-FP push-pull FRP engine, recently gaining momentum on GHC's official **`wasm32-wasi`** backend via `ghc-wasm-reflex` / `jsaddle-wasm`.

#### Core Abstractions & Propagation Mechanics
- **Three Primitives**:
  - **`Event t a`**: Discrete occurrences at specific logical instants (timeline `t`, typically `SpiderTimeline`).
  - **`Behavior t a`**: Time-varying value with *pull-only* semantics (can be sampled at any instant via `sample`, emits no change notifications).
  - **`Dynamic t a`**: Conceptually `(Behavior t a, Event t a)` — always has a current value *and* notifies when it changes.
- **Push-Pull `SpiderTimeline` Engine**:
  - Events are **pushed** through a height-ordered propagation queue (ensuring **glitch freedom** across diamonds—every event fires at most once per logical frame, and `Behavior` pulls always observe pre-frame consistent values).
  - Behaviors are **pulled** lazily only when an active event or DOM subscriber demands them, avoiding wasted recomputation on unobserved derived values.
- **Cyclic State Graphs via `MonadFix` (`RecursiveDo` / `mdo` / `rec`)**:
  - Reflex famously allows widgets to wire future UI events back into the state that produced the UI:
    ```haskell
    rec
      countDyn <- foldDyn (+) 0 (leftmost [1 <$ incEv, (-1) <$ decEv])
      dynText (tshow <$> countDyn)
      incEv <- button "+"
      decEv <- button "-"
    ```
  - This looks magical for small widgets, **but relies heavily on Haskell's non-strict (lazy) evaluation**.
- **Dynamic Structure (`Adjustable`) & Keyed Collections (`listHoldWithKey`, `PatchMapWithMove`)**:
  - The **`Adjustable`** typeclass (`runWithReplace`, `traverseIntMapWithKeyWithAdjust`) allows dynamically swapping sub-networks and patching DOM fragments in place.
  - **`listHoldWithKey` / `listWithKey`** operate on `Dynamic t (Map k v)` or incremental **`PatchMap` / `PatchMapWithMove`** (inserts, deletes, updates, *and* moves without destroying DOM nodes or losing input focus!).

#### Known Memory, Ergonomic, and WASM Performance Pitfalls
1. **`MonadFix` / `rec` Strictness & Thrashing Traps**: Accidentally forcing a value inside a `rec` block causes a runtime **blackhole / infinite loop** (`<<loop>>`). Worse, large `rec` blocks force complex cyclic allocation and can cause graph thrashing on rebuilds. (And in a **strict** language like Lean 4, lazy `MonadFix` is fundamentally unnatural.)
2. **Oversubscription Storms in `listHoldWithKey`**: Every list row instantiates its own FRP sub-network. If 1,000 rows subscribe to a shared `Dynamic` (e.g., `selectedRowId`), changing selection wakes all 1,000 rows ($O(N)$) unless developers manually use **`EventSelector`** (fan-out hash map dispatching in $O(1)$ per fired key!).
3. **Thunk & Closure Allocation Overhead**: Reflex's FRP combinators allocate heavily in GHC's heap; under WASM, GHC's GC + `jsaddle-wasm` per-call DOM FFI boundary crossings create substantial latency on bulk row creation/updates.
4. **Steep Typeclass Stack**: `MonadWidget t m` / `DomBuilder t m` / `MonadHold t m` / `MonadFix m` / `PostBuild t m` produce intimidating type errors for newcomers.

---

### 2.2 Miso, Hyperbole, Shpadoinkle, and Concur (Haskell)

#### **Miso** (The Elm Architecture + GHC WASM Backend)
- **Status (2025–2026)**: The most actively maintained Haskell SPA framework. Fully embraces GHC's native **`wasm32-wasi` backend + JSFFI** (as well as lightweight MicroHs builds and native mobile via LynxJS).
- **Architecture**: Pure **Model-View-Update (MVU / TEA)** with lens-based state updates (`Effect parent model action`), SSR + hydration, event delegation, and a Virtual DOM diff engine.
- **Trade-offs**: Crystal-clear mental model, trivial time-travel debugging, zero subscription leaks, zero glitches (single atomic `update` → `view` cycle). **Fatal weakness vs. SolidJS**: Every small state change rebuilds and diffs the virtual DOM tree (or sub-components), incurring $O(\text{view size})$ allocations and diff walks unless manually chunked into isolated sub-components.

#### **Shpadoinkle**
- **Architecture**: A Haskell UI framework positioning itself between Elm/Miso and Reflex. Uses `TVar`-backed continuous state (`Continuous`), **lenses** for zooming parent state into child components (`Html m a`), and pluggable VDOM/Snabbdom-style backends over `MonadJSM`.
- **Lesson for Lean 4**: Lenses/optics make component state scoping far cleaner than TEA's manual message-wrapping boilerplate—a lesson directly applicable to Lean 4's reactive Stores.

#### **Concur**
- **Architecture**: Direct-style **concurrent UI widgets (`Widget HTML a`)** combining `Monad` (sequential transitions: show login form → *then* show dashboard) and `Alternative` (`<|>` runs two widgets in parallel, returning whichever produces an event first).
- **Lesson for Lean 4**: Phenomenal for wizards, modals, and multi-step async workflows (zero manual state-machine enums for control flow), **but** poor fit as the sole foundation for high-frequency data tables/dashboards (since every event tears down and rebuilds the concurrent widget continuation tree via VDOM). Best treated as an *optional higher-level async workflow layer* atop fine-grained signals.

#### **Hyperbole**
- **Architecture**: Modern (2024–2026) Haskell **server-driven hypermedia** framework inspired by HTMX and Phoenix LiveView, built on `effectful`. Pages are partitioned into strongly-typed `HyperView` islands (`ViewId` + `Action`); interactions post back to the server, which returns HTML fragments to morph into the DOM.
- **Lesson for Lean 4**: Demonstrates how strongly-typed island boundaries and server/client RPC contracts eliminate glue code—relevant for SSR/hydration later, though orthogonal to beating SolidJS on client-side WASM DOM performance.

---

### 2.3 PureScript Halogen & Rust WASM Frameworks (Leptos, Sycamore, Dioxus)

#### **PureScript Halogen** (Component Query Algebras)
- **Architecture**: Strongly-typed encapsulated MVU components communicating across a strict 3-channel boundary:
  1. **Inputs** (parent → child data on render),
  2. **Outputs** (child → parent messages raised via `H.raise`),
  3. **Query Algebra (`Query a`)**: A GADT/functor defining imperative *requests* a parent can send to a specific child **`Slot`** (e.g., `GetValue (String -> a)` or `Reset a`), executed inside `HalogenM` (which bundles `MonadState`, `MonadAff`, child queries, and forked subscriptions).
- **Strength**: Best-in-class component encapsulation and type-safe parent-child RPC in all of FP.
- **Weakness**: Heavy Free-monad (`HalogenM`) interpretation + VDOM diffing + substantial boilerplate (Slots, Proxies, Query types) for simple UIs. Not competitive with SolidJS on raw throughput, though its typed **Handle/Query** pattern is worth borrowing lightly for imperative widget control (e.g., `focus()`, `scrollTo()`).

#### **Rust Leptos (0.7 / 0.8), Sycamore (0.9), and Dioxus (0.6 / 0.7)** — The WASM Transfer Benchmark
Rust's WASM UI ecosystem directly solves the exact problem Lean 4 faces: **bringing ML/FP-style strong types and zero-GC memory management to browser WASM at near-SolidJS speed.**

1. **Leptos 0.7 / 0.8 (`reactive_graph` + `Tachys` + `reactive_stores`)**:
   - **`reactive_graph`**: Decoupled fine-grained push-pull engine modeled on Milo Mighdoll's **Reactively** algorithm (3-state nodes: `Clean`, `Check`, `Dirty` + early cutoff). Glitch-free, lazy pull on `Check`, minimal allocations.
   - **Arena `Copy` Signals vs. `Arc` Signals**: Arena-allocated signals (`RwSignal`, `ReadSignal`) are tiny `Copy` integer handles (index + arena slot) scoped to an `Owner` tree—making closures effortless to share without cloning! Leptos 0.7/0.8 also added `ArcRwSignal` for reference-counted signals that outlive a single owner.
   - **`reactive_stores` (`#[derive(Store, Patch)]`)**: Solves the classic fine-grained reactivity headache. Instead of wrapping every field of a struct in `RwSignal<T>`, you hold a single `Store<AppState>` and project subfields (`store.user().name()`). Each field path hashes/maps to a fine-grained trigger; mutating `name` notifies *only* subscribers of `name` (and ancestors if subscribed), leaving sibling fields untouched!
   - **`Tachys` renderer**: Compiles `view!` macros into statically typed nested tuples of DOM nodes/templates (zero `Box<dyn View>` erasure on static trees!), matching SolidJS's `<template>` cloning + static DOM traversal.
2. **Sycamore 0.9**:
   - Pioneered arena-scoped `Copy` signals in Rust WASM (`Scope` / `Signal`), proving that tying reactive node lifetimes to a lexical/dynamic arena scope eliminates both GC overhead and manual unsubscribe leaks.
3. **Dioxus 0.6 / 0.7**:
   - Originally pure VDOM + hooks, Dioxus evolved toward **fine-grained `Copy` signals (`use_signal`)** that subscribe at component granularity (skipping parent re-renders) and in **Dioxus 0.7 added `#[derive(Store)]`** for nested field-level reactivity—confirming that **arena-backed signals + derived structural stores** are now the consensus pattern in high-performance WASM UIs.

---

## 3. Cross-Model Comparison Matrix

| Dimension | Bonsai + Incremental (OCaml) | Lwd + `Lwd_seq` (OCaml) | Note + Brr (OCaml) | Reflex-DOM (Haskell) | Miso / TEA (Haskell) | Halogen (PureScript) | Leptos 0.8 (`reactive_graph` + `Store`) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **Core Paradigm** | Staged Incremental DAG + VDOM | Lazy Pull / Push-Invalidation DAG | Step-based FRP + Direct DOM | Push-Pull FRP (`Dynamic`/`Event`/`Behavior`) | Pure MVU + VDOM | Encapsulated Component MVU + Query Algebra | Fine-grained 3-state Push-Pull Signals + Direct Templates |
| **Local State** | `Bonsai.state` / `state_machine` (auto-scoped via `graph @ local`) | `Lwd.var` (manual scoping) | `S.create` / `S.accum` | `holdDyn` / `foldDyn` inside `MonadHold` | Global `Model` (or nested `Component`) | Encapsulated per-component `State` in `HalogenM` | `RwSignal` / `Store` scoped to `Owner` arena |
| **Shared / Derived State** | `Dynamic_scope` + `let%arr` with `cutoff` | `Lwd.map` / `map2` / `join` | `S.map` / `S.l2` | `fmap` / `Applicative` on `Dynamic` / `Behavior` | Derived in `view` (recomputed unless memoized) | Passed as `Input` or queried via `Slot` | `Memo` (early cutoff) + `provide_context` + `Store` field optics |
| **Async & Effects** | Pure `Effect.t` scheduled outside `stabilize` | External callbacks mutating `Lwd.var` | External callbacks stepping `E.send` | `PerformEvent` (`performEventAsync`) | `Effect` monad returning `Action`s | `MonadAff` + `H.fork` + `Subscription` | `Resource` / `Action` / `spawn_local` |
| **Glitch Freedom** | **Strict** (height-ordered heap) | **Strict** (invalidate-all then top-down pull) | **Strict** (topological `Step.t`) | **Strict** (height-ordered `SpiderTimeline`) | **Trivial** (single atomic `update`) | **Trivial** (single atomic `eval`) | **Strict** (3-state push-pull `Check`/`Dirty`) |
| **Cycle Handling** | Explicit `Bonsai.fix` or `state_machine` + `Effect.t` | Manual break via `Lwd.var` mutation | Explicit delayed `E.fix` / `S.fix` | Lazy `MonadFix` (`rec`) — ergonomic but blackhole-prone | Native via `Action` feedback loop | Native via `Action` / `Query` loop | Native via event handlers mutating signals (untracked) |
| **Keyed Collections** | `Bonsai.assoc` ($O(k \log N)$ via `Incr_map` diff) | `Lwd_seq` ($O(\log N)$ tree) + `Lwd_table` ($O(1)$ row handle) | Coarse `Elr.def_children` (list replacement) | `listHoldWithKey` + `PatchMapWithMove` (O(1) fan-out via `EventSelector`) | Keyed VDOM list diff ($O(N)$ walk) | Keyed VDOM + `Slot` map ($O(N)$ walk) | `<For>` keyed reconciliation + `Store` keyed fields |
| **DOM Sink** | **VDOM diff** (`Virtual_dom` + `lazy_`) | Direct or VDOM (`Nottui` / `Brr_lwd`) | **Direct DOM** (`Elr.def_*`) | **Direct DOM** (`Adjustable` placeholders) | **VDOM diff** | **VDOM diff** | **Direct DOM** (`Tachys` `<template>` cloning) |
| **Allocation / GC / RC Profile** | OCaml minor-heap GC; allocates `Vdom.Node.t` on dirty branches + `Incremental` nodes | Very low node overhead; deterministic `Root` release | Low overhead; explicit `Logr` lifecycle | Heavy GHC heap thunks/closures + WASM FFI chatter | High VDOM allocation per update | High Free-monad + VDOM allocation | **Arena integer slots (`Copy`)**; near-zero steady-state allocs |

### Deep-Dive Across the Four Evaluation Axes

#### (a) State Scoping & Modularity (Local, Shared, Derived, Async/Effects)
- **Why pure TEA (Miso/Elm) breaks down at scale**: Putting every modal's open/closed bit and input buffer into one global `Model` creates massive boilerplate and coupling; splitting into sub-components (Halogen) requires explicit `Slot` + `Query` + `Output` plumbing.
- **Why Bonsai's `local_ graph` + Leptos's `Owner` + `Store` win**:
  - **Local state** lives naturally next to the component that uses it, with automatic lifetime cleanup when its enclosing branch (`when`/`match`/list row) unmounts.
  - **Shared state** works cleanly via typed scoped context (Bonsai `Dynamic_scope` / Leptos `provide_context`) *or* passing reactive handles (`Signal`/`Store`) explicitly as function arguments—no magic global singleton required.
  - **Derived state** must support **early cutoff** (like `Incremental` and `Leptos Memo`) so changing `count` from `2` to `4` does *not* re-run downstream DOM effects bound to `count % 2 == 0`.
  - **Async & Effects**: Bonsai's discipline—keeping stabilization 100% pure and queuing side effects (`Effect.t`) to run *after* the reactive graph settles—is cleaner and easier to reason about (and formally verify in Lean 4!) than ad-hoc impure effects firing mid-propagation.

#### (b) Glitch Freedom & Cycle Handling
- **Glitch Freedom**: Mandatory for correctness and DOM efficiency (especially across the WASM↔JS boundary, where flushing a glitched intermediate DOM state wastes precious FFI/buffer bandwidth). Both **height-ordered push** (`Incremental`, `Reflex`) and **3-state push-pull** (`Leptos reactive_graph`, `SolidJS`) guarantee glitch freedom.
  - **Key difference**: Height-ordered heaps require maintaining topological heights across dynamic edges; **3-state push-pull (`Clean` / `Check` / `Dirty`)** requires *no* priority queue or height maintenance at all, handles dynamic edges naturally, and supports early cutoff!
- **Cycle Handling in a Strict Language**:
  - Haskell's `MonadFix` (`rec`) relies on lazy thunks and causes notorious runtime blackholes (`<<loop>>`) if evaluated too strictly.
  - **Lean 4 is strict (call-by-value)**. Attempting to emulate `MonadFix` via lazy thunks would be slow, unidiomatic, and unsafe.
  - Instead, strict FP frameworks (**Bonsai**, **Note**, **Leptos**) break cycles cleanly in one of two ways:
    1. **Action/Event-handler feedback** (DOM events mutate signals or dispatch `Action`s *between* stabilization ticks—95% of UI feedback loops, zero cycles in the dataflow DAG!).
    2. **Explicit state-machine / delayed fixpoint** (`stateMachine init step` or `Bonsai.fix`), where the dependency on previous state is explicitly delayed by one tick.

#### (c) Dynamic Collections & Keyed List Reconciliation
This is where benchmarks (like `js-framework-benchmark`: create 1k/10k rows, swap 2 rows, update every 10th row, select 1 row, remove 1 row) are won or lost:
- **Naive VDOM (Miso, Halogen)** and **naive `Elr.def_children` (Note)** scan $O(N)$ virtual nodes on any list mutation.
- **Reflex `listHoldWithKey`** avoids tearing down DOM nodes, *but* suffers $O(N)$ oversubscription storms when rows read shared state like `selectedId` unless paired with an $O(1)$ `EventSelector` (SolidJS solves this exact problem with `createSelector`!).
- **Bonsai `assoc` ($O(k \log N)$)** and **`Lwd_table` ($O(1)$ row handles) + `PatchMapWithMove`** reveal the optimal combination:
  1. Store row data in a **keyed collection / reactive Store** with **$O(1)$ row-level signals/fields** (updating every 10th row mutates only those 100 row signals—zero list diffing!).
  2. Emit **explicit structural patches** (`Insert`, `Remove`, `Swap`, `Move`, `Replace`, `Clear`)—like Reflex's `PatchMapWithMove`—so swapping 2 rows in a 1,000-row table is **$O(1)$** (emitting 2 DOM move ops without scanning 1,000 keys!).
  3. Provide an **$O(1)$ `Selector` primitive** (SolidJS `createSelector` / Reflex `EventSelector`) so selecting a row notifies *only* the previously-selected row and the newly-selected row (2 updates instead of 1,000!).

#### (d) Runtime Allocation & GC / Reference Counting Overhead
- **JS/OCaml/Haskell GC** excels at short-lived nursery allocations (VDOM nodes, transient closures) but suffers GC pause spikes under 10k-row churn and pays boxed pointer-chasing costs.
- **Rust Arenas** eliminate GC entirely by storing reactive nodes in contiguous `Vec`/slotmaps indexed by `u32`, giving L1/L2 cache locality and $O(1)$ bulk disposal.
- **Lean 4's Perceus RC + FBIP** sits in a fascinating middle ground that demands careful architectural alignment (see Section 4).

---

## 4. Synthesis for Lean 4: Exploiting Lean 4's Specific Strengths

To beat SolidJS from WebAssembly, we cannot simply port Bonsai, Reflex, or Miso verbatim. We must design the state/reactivity runtime **around Lean 4's exact compiler, runtime, and type-system mechanics**.

### 4.1 Perceus RC + FBIP: Why Flat Integer-Indexed Arenas Are Mandatory

Lean 4 compiles to C/LLVM with **Perceus reference counting** and **FBIP (Functional But In-Place)** reuse analysis (`reset`/`reuse`), plus borrow inference (`@&`). On **single-threaded WebAssembly**, RC operations can avoid atomic instructions entirely. However, Perceus RC has **two critical architectural implications** for a reactive graph:

1. **No Cycle Collector → Zero Reference-Counted Graph Pointers!**
   - In a naive push-pull reactive graph (like SolidJS or Lwd), parents point to children (`sources`) and children point back to parents (`observers`).
   - If implemented in Lean 4 with heap-allocated mutual references (`IO.Ref` holding closures/nodes pointing back to each other), **every reactive edge forms a reference-count cycle that leaks memory permanently** unless manually broken.
   - **Solution**: Store the entire reactive graph in **flat Struct-of-Arrays (SoA) `Array`s inside a single runtime arena**, where all edges are plain unboxed **`UInt32` indices** (`SignalId`, `MemoId`, `EffectId`, `OwnerId`):
     ```lean
     structure SignalId (α : Type) where
       idx : UInt32
       deriving BEq, Hashable, Inhabited

     structure ReactiveArena where
       states    : Array UInt8           -- 0 = Clean, 1 = Check, 2 = Dirty (dense, cache-hot!)
       versions  : Array UInt32          -- monotonic version counter per node
       subsHead  : Array UInt32          -- intrusive linked-list head into edge pool (zero per-node Array alloc!)
       values    : Array NonScalarBox    -- or typed pools / unboxed UInt64/Float/String pools!
       owners    : Array OwnerNode       -- hierarchical disposal tree (OwnerId -> owned NodeIds)
     ```
   - **Why this beats both GC and naive RC**:
     - **Zero RC cycles** (indices are unboxed `UInt32` scalars—`lean_inc`/`lean_dec` are completely elided!).
     - **Zero-allocation FBIP mutation**: When the `ReactiveArena` is held uniquely (`rc == 1`, e.g., threaded through `StateM` during `stabilize()` or taken/put back via `ST.Ref` / `IO.Ref` with `ref.take` / `ref.set`), every `Array.set` on `states`, `versions`, and `values` compiles to a **direct in-place C array write (`a[i] = v`)** with **zero `malloc`/`free`**!
     - **O(1) deterministic scope disposal**: Disposing an `OwnerId` (e.g., removing a table row) walks its flat integer list of owned node IDs and returns them to a free-list in linear time—no GC pauses, no weak refs, no dangling subscriptions.

2. **Avoid Closure-Per-Row Allocations**:
   - SolidJS allocates multiple JS closures and reactive computation objects *per row* in a 10k-row list.
   - In Lean 4, closures are heap-allocated `lean_closure` objects with RC headers. If our keyed list primitive (`ForKeyed`) uses a **shared, `@[specialize]`d row-update function pointer** parameterized by `(rowIdx : UInt32)` and reads from a **Struct-of-Arrays (SoA) table store** (inspired by `Lwd_table` + ECS/Data-Oriented Design), then **creating 10,000 rows allocates ZERO closures per row**!

### 4.2 Dependent Types & Phantom Region Scoping (Bonsai `local_ graph` in Pure Lean 4)

OCaml needed a brand-new compiler mode extension (`local_`) to make `Bonsai.graph @ local` escape-proof. Lean 4 already has **universe-polymorphic dependent types and higher-rank polymorphism** (just like Haskell's `ST s`):
- A component's setup phase can run in a region-indexed monad `BuildM σ α` (or take `g : Graph σ`), where reactive handles created within a dynamic branch (`when`, `forEach`) can optionally carry a scope parameter `σ`—or be guaranteed to be owned by the active `OwnerId` on the builder stack.
- Even stronger: **Typed DOM & Attribute safety** (preventing invalid attributes on wrong HTML tags, or ensuring every dynamic binding's type matches its DOM sink—`String`, `Bool`, `Int`, CSS class) comes for free via Lean 4 typeclasses (`class ToDomText α`, `class AttrValue tag attr α`) with zero runtime overhead when `@[inline]`d.
- **Phantom-typed `SignalId α`**: At runtime, a `SignalId α` is a single unboxed `UInt32` (4 bytes, zero RC!). At compile time, Lean 4 enforces full type safety when reading, writing, and projecting through `Store` paths.

### 4.3 Lean 4 Macros & `MetaM` Elaborators as a Compile-Time Static DAG Compiler

This is Lean 4's **single biggest unfair advantage over SolidJS, Bonsai, and Reflex**:

- SolidJS uses a Babel transform to compile JSX into `<template>` strings and DOM tree walkers, **but its reactive dependency graph is still 100% dynamic at runtime** (every signal read pushes onto a global `Listener` stack, allocates/updates bidirectional `Link` nodes, and runs dynamic tracking on every effect re-execution).
- In Lean 4, our UI DSL (`view! ...` or custom `syntax` + `elab` in `MetaM`) has **full access to the typed AST and local context at compile time**:
  1. **Static Dependency Extraction**: When a template contains `span [class := if selected then "danger" else ""] (text label)` where `selected : Signal Bool` and `label : Signal String` are static variables in scope, the elaborator *already knows at compile time* the exact dependency edges (`selected -> classSlot_0`, `label -> textSlot_1`)!
  2. **Compile-Time Topological Ordering & Static Dispatch Tables**: For static component subgraphs (no dynamic branching inside the expression), the elaborator can:
     - **Eliminate runtime dependency tracking completely** (no `currentObserver` stack push/pop, no dynamic `Set`/linked-list rewiring on every update!).
     - **Pre-sort derived computations topologically at compile time** into a static integer bitmask/dirty-flag update function (similar to Svelte 5's compiled dirty bitmasks, but strictly typed and unboxed in WASM!).
     - **Specialize and inline (`@[inline]`, `@[specialize]`)** every binding directly into a tight C/LLVM function that writes straight into the WASM↔JS binary DOM command buffer!
  3. **Reserve Dynamic Graph Nodes Only for True Dynamic Topology**: Dynamic tracking / `Owner` sub-arenas are only instantiated at explicit structural boundaries (`ifDyn`, `matchDyn`, `forKeyed`), exactly mirroring Bonsai's separation of static `let%arr` from dynamic `match%sub`/`assoc`.

### 4.4 Ergonomics: `do`-Notation, `MonadLift`, and `deriving Store` Optics

How do we keep the developer experience as clean as SolidJS/Bonsai without Haskell Reflex's typeclass horror?
- **`do`-Notation + `MonadLift`**: Component construction uses standard Lean 4 `do`-notation (`UI` monad), with `let count ← Signal.mk 0`, `let doubled ← Memo.mk (count.get * 2)`, and automatic lifting of pure/read operations.
- **`deriving Store` (Leptos/Dioxus-style Per-Field Optics)**:
  - Developers model domain state as clean, idiomatic Lean 4 `structure`s and `inductive`s:
    ```lean
    structure Row where
      id    : UInt32
      label : String
      deriving Store

    structure AppState where
      rows     : KeyedTable UInt32 Row
      selected : Option UInt32
      deriving Store
    ```
  - The `deriving Store` macro generates compile-time **field path projections** (`state.selected`, `row.label`) backed by flat arena slot indices.
  - Developers can write **pure TEA-style update functions** *or* targeted field updates (`row.label.modify (· ++ " !!!")`), and only the exact DOM text node bound to `row.label` updates—**combining TEA's pure domain modeling with SolidJS's surgical granularity**.

---

## 5. Top 3 Recommended State/Reactivity Paradigms to Evaluate for Lean 4

Below are the top 3 concrete paradigms worthy of prototyping and benchmarking in Lean 4 → WASM, ranked by their ability to beat SolidJS while preserving clean FP ergonomics.

---

### Paradigm 1 (Primary Recommendation): Staged Static-First Arena Signals + Path-Indexed Reactive Stores
*Lineage: Bonsai's staged topology (`local_ graph`) + Leptos `reactive_graph` (3-state push-pull) + Leptos/Dioxus `Store` + Lean 4 compile-time static DAG specialization.*

#### How It Works
- **Two-Stage Execution**:
  - *Build phase (`UI` / `BuildM`)*: Runs once per mounted component/branch. Allocates unboxed `UInt32` signal/memo/effect slots in a flat SoA `ReactiveArena`, registers static `<template>` clones, and wires DOM sinks directly to the binary command buffer.
  - *Update phase (`stabilize`)*: Triggered at the end of an event handler (automatic batching). Runs a **3-state (`Clean` / `Check` / `Dirty`) push-pull pass with early cutoff** over the flat integer arena, flushing all resulting DOM mutations in a single batched WASM→JS buffer commit.
- **Compile-Time Fast Path**: Lean 4 macros analyze static bindings inside `view!` and emit **static dependency wiring + unboxed specialized sink updaters**, bypassing dynamic runtime tracking wherever control flow is static.
- **Collections**: `KeyedTable K V` (inspired by `Lwd_table` + Reflex `PatchMapWithMove`) with:
  - SoA/row-indexed storage (zero closures per row),
  - Structural patch ops (`Insert`, `Remove`, `Swap`, `Clear`, `ReplaceAll`) for $O(1)$ swaps and bulk creates,
  - Built-in $O(1)$ `Selector` primitive (SolidJS `createSelector` / Reflex `EventSelector`) for selection highlighting.
- **Effects**: Pure `Effect` queue flushed post-stabilization (Bonsai discipline), keeping stabilization glitch-free and deterministic.

#### Trade-offs
- **Pros**:
  - **Highest performance ceiling**: Eliminates VDOM, eliminates JS GC, eliminates RC cycles, eliminates runtime tracking on static bindings, and eliminates per-row closures. Directly attacks every known SolidJS overhead.
  - **Best modularity**: Local state (`Signal.mk`), shared stores (`deriving Store`), dynamic context (`Context`), and `Owner`-scoped cleanup work seamlessly without global model plumbing.
  - **Clean strict-FP ergonomics**: No `MonadFix` blackholes, no `let%sub` boilerplate.
- **Cons**:
  - **Highest compiler/elaborator engineering cost**: Requires building the `view!` static dependency analyzer and `deriving Store` macro cleanly.
  - **Implicit reactivity debugging**: Slightly less "single immutable snapshot" inspectable than pure TEA (mitigated because the entire `ReactiveArena` is a single inspectable Lean value!).

---

### Paradigm 2 (Strong Runner-Up / Ergonomic Alternative): Incrementalized TEA with Derived Field-Stores & Patch Streams
*Lineage: Miso/Elm (pure MVU) + Jane Street `Incr_dom`/`Bonsai.assoc` + Reflex `PatchMapWithMove` — **without** a VDOM sink.*

#### How It Works
- **Pure State Transition**: Each component (or the app) exposes a pure `Model`, `Action`, and `update : Action → Model → Model × Array Effect` (exploiting Lean 4's **FBIP** so updating fields of `Model` mutates in-place when `rc == 1`!).
- **Incremental Diff Bridge (No VDOM!)**: Instead of re-rendering a VDOM from `Model`, `Model` is stored inside a macro-generated **Incremental Store** (or `update` runs inside a `StoreM Model` monad that records a **dirty-field bitmask + collection `Patch` log** as side-channel metadata while keeping pure functional semantics!).
- **Direct Fine-Grained Sinks**: The view layer binds directly to `FieldPath`s and `PatchStream`s derived from `Model`, updating only the DOM sinks whose dirty bits or keyed patches fired.

#### Trade-offs
- **Pros**:
  - **Unmatched FP purity & verifiability**: Entire application logic is a pure `Model → Action → Model` state machine—trivial to unit-test, serialize, time-travel debug, and **formally prove invariants about in Lean 4**!
  - **Zero reactive graph complexity for users**: Users never think about signals, memos, or glitchy subscriptions.
  - **Fast**: With compile-time dirty-field bitmasks + `Patch` logging + direct DOM sinks, it avoids VDOM overhead completely.
- **Cons**:
  - **Component local state & encapsulation friction**: Still requires either lens/Store zooming (Shpadoinkle style) or `Slot`/sub-component composition (Halogen/Bonsai style) to avoid a monolithic global `Model`.
  - **Coarser derived-computation caching**: Complex multi-step derived graphs (e.g., filtered + sorted + aggregated views) still need an incremental DAG layer (`Memo` / `Incremental`) underneath—at which point it converges toward Paradigm 1!

> **Architectural Insight**: Paradigm 2 can actually be offered as a **zero-cost first-class layer *on top of* Paradigm 1** (just as Bonsai offers `Bonsai.state_machine` on top of its incremental graph!). Providing `Store.stateMachine` gives users full TEA purity and Lean 4 formal-verification ergonomics *inside* a fine-grained signal/store runtime.

---

### Paradigm 3 (Minimalist Alternative): Lwd-Style Push-Invalidation / Lazy-Pull DAG with Incremental Balanced Trees
*Lineage: OCaml `Lwd` + `Lwd_seq` + `Lwd_table`.*

#### How It Works
- **Ultra-simple runtime (~300–500 LOC)**: Every reactive node is an arena slot with a `dirty : Bool` flag, cached value, and intrusive parent-pointer list.
- **Push invalidation**: Mutating a `Var` flips `dirty := true` up to the root (stopping at already-dirty nodes).
- **Lazy pull on `requestAnimationFrame`**: The renderer pulls only invalidated DOM sink roots, recomputing needed nodes once (glitch-free) and writing dirty DOM commands to the buffer.
- **Collections**: `Lwd_seq`-style incremental balanced trees + `Lwd_table` handles for $O(\log N)$ structural updates and $O(1)$ row edits.

#### Trade-offs
- **Pros**:
  - **Tiny WASM binary size & dead-simple implementation**: No 3-state `Check` verification logic, no height heaps, trivial to prove glitch-free and leak-free in Lean 4.
  - **Automatic frame coalescing**: Multiple mutations before `rAF` do zero recomputation until the frame pull.
- **Cons**:
  - **Missing early cutoff on push**: If an intermediate derived value (e.g., `isEven`) doesn't actually change, naive Lwd still invalidates and re-pulls downstream sinks unless extended with a `Check`/version verification step—which effectively turns it into Paradigm 1's 3-state push-pull algorithm!
  - **Higher pull traversal cost on deep static chains**: Walking down from every dirty root to check cached children is slower than a flat pre-sorted dirty array or compile-time specialized subscriber list.

---

## 6. Explicit Anti-Patterns ("What NOT to Copy")

To avoid traps that have slowed down other FP and WASM UI frameworks:

1. **DO NOT use a Virtual DOM at the sink** (unlike `Bonsai_web`, `Miso`, `Halogen`, `ReasonReact`). Even an incrementally-pruned VDOM allocates tree nodes and performs structural diffs that make beating SolidJS mathematically impossible on partial updates and row swaps.
2. **DO NOT allocate heap-pointer cycles or weak-reference listeners** (unlike `React` OCaml or naive JS Signals). Lean 4's Perceus RC has no cycle collector; reactive topology *must* live in integer-indexed flat arenas (`UInt32` IDs) with `Owner`-tree deterministic disposal.
3. **DO NOT copy Haskell's `MonadFix` / `rec` cyclic wiring** (from `Reflex`). Lean 4 is strict; break cycles via post-stabilization event/action feedback or explicit `stateMachine` primitives.
4. **DO NOT allocate closures per collection row or run dynamic tracking on static templates** (the two places where SolidJS itself pays measurable overhead!). Use SoA row stores + shared `@[specialize]`d row updaters + compile-time static dependency tables.
5. **DO NOT flush individual DOM mutations across the WASM↔JS boundary** (the `jsaddle-wasm` / Reflex-WASM trap). All reactive sink updates during a `stabilize()` pass must append to a shared linear-memory command buffer flushed once per frame/tick.

---

## 7. Open Interfaces & Handoff Questions for Parallel Research Tracks

To finalize the unified architecture across the swarm, the state layer interfaces directly with findings from `@lean4-wasm` and `@solidjs-perf`:

1. **For `@lean4-wasm`**:
   - How cleanly can Lean 4's `ST` / `IO.Ref` (using `take` + `set` or linear-style `StateM`) guarantee `rc == 1` uniqueness for our `ReactiveArena` `Array`s so FBIP mutates them strictly in place with zero copies?
   - Can Lean 4's `MetaM` elaborator cleanly generate unboxed struct-of-arrays field indices (`deriving Store`) and static dependency tables without ballooning C compilation times or WASM code size?
   - What is the exact cost of `NonScalarBox` (boxed `lean_object*`) vs. typed unboxed pools (`Array UInt32`, `Array Float`, `Array String`) inside `ReactiveArena`?
2. **For `@solidjs-perf`**:
   - On `js-framework-benchmark` (specifically *create 1k/10k*, *update every 10th*, *select row*, *swap rows*, *clear*), how much of SolidJS's time is spent in reactive bookkeeping/closures vs. DOM/browser work, and does our **Paradigm 1 (Static-First Arena Signals + SoA `KeyedTable` + `Selector`)** satisfy every mandatory invariant needed to beat SolidJS measurably?
