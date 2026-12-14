# Row state in columns

A list's rows live in columns (`TableData`). A row's *instance* does not: a stateful row is one
`State` object per row in `TableDom.states`, and a stateless row (props only) takes a second path
(`Kid.recordP`/`patch`/`release`, `ViewTable.stateless`) that keeps no object at all. This note
measures where list time goes and proposes storing instance state in columns too, so that a
stateless row is just the zero-column case and the second path goes.

## What the time is spent on

Measured on the bench (`Examples/Bench.lean`), mock DOM, node 26.

**Wire bandwidth is already small.** Create 1k is one `OP_MOUNT` and 38 KB: 20 B of u32s per row
(slot, selected, id, label offset, label length) and 18 B of label text. Update every 10th is 100
`OP_PATCH` ops, 3.9 KB. Of the 20 B a row, 8 B could be derived on the JS side (the slot is
`slot0 + j`; string offsets are always read in the order they were written), but that is about
2 µs per 1k rows, under 0.2% of create time. Not worth a protocol change on its own.

**WASM is a small share of create and most of update.** With the host's op loop skipped, WASM
takes ~80 µs of create 1k's ~3.5 ms (the rest is template cloning and DOM), but ~27 of update
every 10th's ~45 µs. So per-row WASM work is what matters for updates, and DOM work for creates.

**Per-row WASM overheads found by reading the generated C and wasm** (all fixed):

| overhead | fix | effect (WASM-only) |
|---|---|---|
| V8 runs `memory.copy` as a runtime call, ~5 ns however short; strings copied 3–4 times a row | `shief_copy`: 8-byte moves up to 64 B (`c/src/shief_rc.h`) | ~1.5 ns a copy |
| A `Props` object built and freed per row per mount/patch | `@[inline]` on the stateless `shiefRecordP`/`shiefPatch` and the list's `props` | create 1k 125 → 83 µs |
| Mount, update and flush loops took the 9-field `TableDom` apart and rebuilt it every row | loops take `states`/`bases`/queue arrays as arguments (`mountLoop`, `updateLoop`, `flushLoop`) | update 33 → 26 µs, create 10k 650 → 565 µs |
| `modifyField` read the string with an extra reference, so `++` always copied | `Columnar.modify` takes the value out first | strings grow in place |

Against the build before the list-engine merge: create 1k 108 → 81 µs, append 79 → 67 µs,
create 10k 686 → 567 µs, update 30 → 27 µs.

To repeat this: `SHIEF_NAMES=1 lake exe shief-wasm --app Examples.Bench --out <dir>/shief_bench.wasm`
keeps the function names, so `node --cpu-prof` shows WASM functions by name. The mock-DOM
benchmark varies ±20% run to run, so judge WASM changes by timing with the host's op loop skipped.

## Where stateful rows stand

Every row in the benchmarks is stateless (the bench row, todo items, the whiteboard's
`ShapeView`). A row is stateful when it has its own signals, memos, vars, refs, children, lists or
`<Match>`; Nested, Tree and Catalog have such rows. Forcing the bench row stateful cost +40% on
update every 10th, 2× on clear and +30% on whiteboard add 5k: a heap object allocated and
initialised per row, rebuilt on each flush (`S → BaseIO S`), and freed one by one on clear. That
gap is what the stateless path exists for, and it bounds what column state can win.

## Design

`State` is a structure of scalars (`pBase`, `dirty`, signal and memo values, `selPrev_k`,
`edge_k`) and boxed fields (`model` parts, `outbox`, nested `TableData`/`TableDom`, child and match
states, effect handles). Store a list's instances as one column per field, with the same
`Columnar` instances `TableData` uses: scalars in `UInt32Array`/`FloatArray`/..., boxed fields in
`Array α`. An instance is then just its index.

The generated code reads and writes state only as `st.f` and `{ st with f := v }`. Route both
through two emitters, `readField st f` and `writeField st f v`. For a top-level component they
emit exactly what they do now. For a list's row they take `(cols, i)` and emit
`Columnar.get cols.f i` and `{ cols with f := Columnar.set cols.f i v }`, with boxed fields taken
out while they change, as `modifyField` now does. `Cell.ofState` takes the same read/write pair,
so the accessors need nothing new.

Then:
- mount pushes one value per column; there is no per-row object
- flush, dispatch and touch write the columns in place, so a row update allocates nothing
- clear empties each column (`clearArray` only has to walk the boxed ones)
- a stateless row has zero columns, so `Kid.recordP`/`patch`/`release`, `ViewTable.stateless`
  and the generated `shiefRecordP`/`shiefPatch` (about 80 lines) go

Risks:
- every state access in `Compiler/Component.lean` changes
- indexed access adds a bounds check per field, so WASM may grow
- rows with nested lists keep one boxed `TableDom` per row, so they gain less

## Steps

1. Route all state access through `readField`/`writeField`. No behaviour change; the generated C
   should be byte-identical.
2. Column mode for rows whose state is all scalars (signals, memos, `selPrev`, `edge`). Add a bench
   row with a local signal and compare it with the stateless numbers above, and check WASM size.
3. If (2) matches the stateless path, delete the stateless path.
4. Boxed columns for rows with children, nested lists and matches.
