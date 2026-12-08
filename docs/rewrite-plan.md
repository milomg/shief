# Plan: Shief core from ~5,800 to ~3,000 lines

Drafted before the comment trim (line numbers refer to the pre-trim tree). Estimate: 3,050–3,400
lines with every feature kept; exactly 3,000 needs one of the optional cuts.

## 1. Where the lines go

| Concern | Lines | Verdict |
|---|---|---|
| Quotation codegen of per-component declarations (`Component.lean` 1242–1957) | ~715 | mostly accidental: library logic written as syntax |
| Spec analysis: contexts, bits, memo order, list props, tags | ~215 | essential, compressible |
| Lifting view bodies into components (list props, inline `<For>`, each/Show, scoped-slot content) | ~560 | the same lift written three times |
| Stateless-row second code path (`shiefRecordP`/`shiefPatch`/`shiefUnmountBase` + branches) | ~120 | duplication of a real optimisation |
| Recursion: erased interface + self-render planner | ~320 | planner re-derives what elaboration computes |
| Templates proper | ~200 | essential |
| Multi-word dirty bits | ~90 | serves only `Examples/Wide.lean` |
| `Collection.lean` | 843 | ~150 are a 15-field destructure/rebuild repeated per op; 55 a second reconciler; 60 copy-paste `Columnar` instances |
| `ViewAst.lean` | 842 | five near-identical attribute arms, duplicated prop collection, three "wrap nodes" copies |
| Manifest, host codec, runtime, Std, store, context | ~1,580 | mostly essential |

## 2. Target architecture

Extend the pattern `Table` already uses (an `@[inline]` structure of hooks consumed by
`@[specialize]` loops, which compiles to specialised, unboxed IR) to everything, so the
elaborator emits data plus expressions.

- **Runtime `Shief/Component.lean` (~200):** `Comp S P O` dictionary per component (link, stride,
  init, setProps, record, rest, flush, dispatch, unmount, dirty, takeOut); accessor structures
  `Sig`/`Var`/`Ev`/`Ctx` with library `.get/.set/.modify/.emit`; `Part` lens for a static child
  or a list with library `mount/flush/dispatch/unmount`; `runInit`/`runDispatch` app entry.
- **The elaborator still emits:** `Props`, `State`, `Out`, accessor values, user actions,
  `init`, `render` (binding writes for both mount record and patches), `flush`, the own-handler
  `dispatch` match, one `Part` literal per child/list (with `propsOf` and `deliver`), the `Comp`
  dictionary. Hooks are named top-level defs so specialisation keys match across call sites.
- **One list mechanism:** every list has an optional source; `<Show>` is
  `if c then #[{}] else #[]`; unkeyed arrays are keyed by position (`reconcileIndexed` and
  `toggle` go). Stateless rows keep the optimisation but store `Unit` and rebuild a transient
  `State` for flush/dispatch (as dispatch already does). Keyed selectors move into the list.
  Static children unify at codegen (`Part`), not at runtime.
- **One lift:** `rowComponent`, `contentComponent` and Show wrapping become one `liftBody`
  in `Compiler/Lift.lean`, plus a shared `ViewNode.mapTerms`.
- **Dirty bits:** one `UInt64`; reactives beyond 62 share bit 62, bit 63 stays "something below".
- **Recursion:** delete the planner (~170 lines). Elaborate normally; if the resolver is asked
  for the component being defined, roll back and restart in erased mode, where one discarded
  trial pass yields contexts and handler count.

## 3. Kept, and the cost of what changes

Kept: every README clause and view feature, templates, scoped slots, self-recursion, LIS keyed
reconcile, columnar unboxed stores, batched mount, stateless rows, keyed selectors, binary-search
dispatch, the op format and `web/shief-host.js`.

| Change | Expected cost |
|---|---|
| `setProps` compares all props instead of per-prop setters | 0–3% script on create-1k if `Props` literals inline away |
| Transient `State` for stateless rows | ≤3% create, ≤4% whiteboard drag-all if `init/record/flush` inline |
| Parent-signal pass recomputes all props of a stateful row | rare path, O(props) per row |
| Positional key for unkeyed arrays | that path 2–3× slower (hot lists should use `table`) |
| Shared overflow dirty bit | redundant patches among reactives ≥ 62, `Wide`-like only |

Must survive (checked in IR): no closures over state, take-out/put-back for exclusivity,
`shiefNone` in `Out`, unboxed seed threading in `append`, `tagSearch`.

Optional cuts (~80–120 lines each): pass-on slots; scoped-slot content inside a template's
`<For>`; unkeyed array `<For>`; one tag per static child (needs a host change).

## 4. Line budget

| File | Lines |
|---|---|
| `Runtime/{Types,OpBuf,Text,Host}.lean` | 300 |
| `Std.lean` | 100 |
| `Compiler/Host.lean` | 220 |
| `Compiler/Store.lean` + `Context.lean` | 150 |
| `Compiler/ManifestEmit.lean` | 330 |
| `List.lean` (was `Collection.lean`) | 400 |
| `Component.lean` (runtime) | 200 |
| `Compiler/View.lean` | 450 |
| `Compiler/Lift.lean` | 230 |
| `Compiler/Elab.lean` | 480 |
| `Compiler/Template.lean` | 180 |
| `Compiler.lean` | 10 |
| **Total** | **3,050 (±300)** |

## 5. Stages (each one commit, 75 tests green)

0. **Baseline:** wasm raw/gzip sizes, boxing audit, IR `.c` sizes and `lean_alloc_closure` /
   `lean_apply_` counts, `lake build Examples` time; add `web/bench.mjs` (bench ops + whiteboard
   on the mock DOM: median WASM time and op-buffer bytes per op). Op bytes must stay identical
   except at stage 2.
1. Mechanical cleanups (−350).
2. Single-word dirty bits (−80).
3. Runtime `Component.lean`: accessors, `Comp`, app entry (−60).
4. `Props` / `setProps`, fixed-shape erased interface (−120). Benchmark gate.
5. Static children through `Part` (−80).
6. Lists through `Part` / `propsOf`, library selectors, transient stateless rows (−300). Main
   benchmark gate; fallback keeps a generated stateless `patch` (+35).
7. Single source and `sync`; delete `reconcileIndexed` and `toggle` (−100).
8. `liftBody` unification (−250).
9. Recursion by restart; delete the planner (−200).
10. File split, README, docs.

## 6. Risks

- Specialiser fragility: gate every stage on closure/`lean_apply` counts and the boxing audit.
- `Props` / transient `State` allocations if inlining doesn't remove them: check the Bench
  append IR at stage 4 before building on it.
- WASM size may move either way.
- Restart-based recursion must roll back command state, `shiefPendingRef`,
  `shiefInstantiatingRef` and template instances; instance hashes must stay deterministic.
- Tests that assert op counts may notice the shared overflow bit or positional reconcile.
