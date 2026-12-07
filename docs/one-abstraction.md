# Building on fewer abstractions

Status: implemented, 2026-12-07

The library aims to be generic (whatever can be built on a core abstraction is), simple
(building on it makes the code shorter), and fast (beat SolidJS). This round removed the
places where the code had a special case instead of an abstraction.

## 1. One value model

`ValKind` (the store's field kinds) and `Shape` / `HostRepr` (the host codec) described
the same thing twice. Now `HostRepr` is the only one:

- A binding's value has a `Shape` (`wireValue`): a scalar, an `Option` of one, or
  `toString` of anything else. `UInt64` gained a shape (two `u32` words, a `BigInt` in JS).
- A store field is any type. Its column is `Columnar.Col α`: an unboxed array for
  `UInt32`, `Int32`, `UInt64`, `Bool`, `SlotId` and `Float`, an `Array α` otherwise.
- Interned strings (`StrId`, `STRINGS`) are gone. A static string in a binding lives in
  the generated JS.

## 2. Bindings are a sink and a value

A binding was one of a dozen opcodes, such as `setTextU32`, `setAttrStr`, `toggleClass`,
`setFmtHead` and `setPropBool`, each with its own Lean writer and JS case. Now:

- `Sink`: `text`, `attr`, `className`, `prop`, `style` or `classToggle`.
- `ValuePlan`: a value (`val`), a choice between two strings (`pick`), or an
  interpolation (`fmt`).

Each binding compiles to one `PATCH` function in the manifest, which decodes its values
and applies them to its sink. Lean writes `OP_PATCH id node` and then the values. The
mount record goes through the same generated code, so a new sink or value plan is added
in one place. An absent `Option` removes the attribute or style property.

## 3. Regions: `<For>` and `<Show>` are lists

- A `<For>` that is not its element's only child gets a `<!---->` anchor, and its rows go
  before the anchor.
- `<Show when={c}>` is a list of 0 or 1 instances. It desugars to a hidden table of
  `ShowRow`s (a row with no fields), an anchored `<For>`, and a memo `shown✝k := c`. When the
  memo changes, `show✝k.toggle` mounts the row or clears the table. The body is a generated
  component like any `<For>` body, so it can hold components, handlers and `style:`, and
  unmounting releases its handles.
- A `hidden` binding is still available for many rows that toggle visibility and must stay
  stateless. ShapeView uses `display={if selected then none else some "none"}`.

Static children are still direct fields of the parent's `State`. They are always present,
so a region would only add cost.

## 4. The table API is library code

`Shief.Collection.Table σ Cols S Row` is a structure of hooks the compiler generates:
`list` / `setList`, `link`, `info`, `mount`, `rest`, `unmount` and `refresh`.
`Field σ Cols S α` holds a column's accessors, the instance's dirty bits when the field
changes, and how its props are pushed. Every operation (`append`, `appendN`, `add`, `push`,
`clear`, `remove`, `move`, `setAll`, `size`, `slotAt`, `isLive`, `toArray`, `get`, `set`,
`modify`) is an `@[inline]` library function over these hooks. Per table, the compiler now
emits one `Table` value, one `Field` per row field, and the `get_f` / `set_f` / `modify_f`
wrappers.

Benchmark-shaped operations are gone:

| Removed | Now |
|---|---|
| `replaceAllSeed`, `appendBatchSeed`, `appendBatch`, `replaceAll` | `append n seed step`, `appendN n gen`, `clear` |
| `updateEvery_f k fn` | a loop over `slotAt` with `modify_f` |
| `swapVisual i j`, `moveToEnd`, `OP_SWAP_NODES` | `move slot i` (two moves swap) |
| `isSelected`, `selectSlot`, `selected` and the hidden selection signal | a `SlotId` signal; `slot == key` is a keyed selector |
| `toggle_f` | `modify_f slot (!·)` |

A keyed selector is any prop `slot == key` or `slot.raw == key`, where `key` reads only the
parent. When `key` changes, only the old and new key's instance are touched.

## 5. Keyed reconcile

`t.setAll rows key` makes the table hold `rows`, in order (`KeyedComps.reconcile`):

1. The old instances' keys go into an open-addressing index. Keys are stored in a
   `Columnar` column, so `UInt32` keys are not boxed.
2. Each row takes the instance with its key. `RowStore.writeRow` returns a bit per
   changed field, and `refresh` recomputes only the props that read those fields.
3. Instances no row was matched to are unmounted.
4. New rows are mounted at the end in one batch.
5. Only instances off a longest increasing subsequence of the old order move, with one
   `insertBefore` each.

Sorting a sorted list touches nothing. The todo example's "Open first" button moves one
`<li>` for one completed todo.

## 6. Cleanups

- A context write to a provider whose expression is not a bare signal is a compile error.
  Previously it was dropped at run time.
- One generator makes `get` / `set` / `modify` for every reactive.
- Context ids are names (`a✝b✝c`), not hashes.
- One rule decides whether a handler takes the event's payload (`consumesPayload`).
- Dispatch is a binary search over handler-tag ranges, not a linear `if` chain.

## Results

Chrome, the benchmark app, median ms. The baseline is the commit before this work, run in
the same session.

| | Baseline | Now |
|---|---|---|
| create 1,000 | 1.9 | 1.6 |
| replace 1,000 | 1.9 | 1.9 |
| create 10,000 | 15.9 | 15.6 |
| append 1,000 | 1.5 | 1.5 |
| clear 1,000 | 0.9 | 0.9 |
| update every 10th | 0.020 | 0.024 |
| select | 0.0025 | 0.0025 |
| swap | 0.0035 | 0.0060 |
| remove | 0.0035 | 0.0030 |

Swap is now two generic `move`s, two ops instead of one. Each move shifts the order
arrays between the two positions.

WASM size, raw bytes:

| App | Baseline | Now | Why |
|---|---|---|---|
| bench | 57,192 | 62,139 | generic `move` and `clear` paths |
| todo | 47,532 | 90,048 | the `<Show>` region and `setAll` (new "Open first" action) |
| dashboard | 70,236 | 72,831 | |
| whiteboard | 307,496 | 339,922 | the marquee `<Show>` region; two more `State` fields copied by every setter |
| playground | 43,347 | 43,347 | |
| interop | 39,929 | 43,249 | |

The boxing audit passes for every app except the whiteboard, which went from 9 warnings to 4.
All four are in its own actions (`for … in [:n]` loops, `selectShape`).

## Left to do

- A setter copies the whole `State`, so each region's two fields grow every setter. Fixing
  this means grouping rarely-written fields into a sub-structure.
- Specialization copies `append` / `clear` once per call site. A `<Show>` uses one
  `toggle`, but each table still gets several copies.
