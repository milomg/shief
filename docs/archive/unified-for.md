# One `<For>`: every row is a component

Status: implemented, 2026-12-06 (see [Outcome](#outcome))

The table API and selection described here were later replaced by library code (`Table`,
`move`, `setAll`, keyed selectors over a `SlotId` signal). See [one-abstraction.md](one-abstraction.md).
`KeyedComps` and `Table` have since been merged into one engine: a row log (`TableData`) replayed
onto instances (`TableDom`) by `ViewTable.sync`, for model lists, `each` lists and `<Show>` alike.

## The problem

`<For>` has two implementations, chosen by what its body is:

| | Template rows (`<For>…<li>…</li></For>`) | Component rows (`<For>…<Comp …/></For>`) |
|---|---|---|
| List type | `KeyedList` ([Collection.lean](../Shief/Collection.lean)) | `KeyedComps` |
| Bindings | `RowFieldBinding`, `RowInitOp`, `RowSelectionBinding` | the component's `ShellBinding`s |
| Lean codegen | `rowFieldTerm`, `rowWriteTerms`, `shiefEmit_<t>_<f>` | `shellOpTerm`, `shiefMount`, `shiefFlush` |
| JS codegen | `MOUNT_BATCH` (chunked clone, one record per row) | `HYDRATE`, once per instance, plus `OP_SET_INSTANCE` |
| Event routing | `__s` on each handler element, the dispatch's `slot` argument | `__i` on the instance root, `routeNext` |
| Updates | `set_f` patches the DOM immediately | `set_f` pushes a prop, the instance flushes |
| Selection | `isSelected` pattern, its own dirty bit, `flushSelection` | none |
| Table API | `push`, `replaceAll(Seed)`, `appendBatch(Seed)`, `swapVisual`, `selectSlot`, `updateEvery_f`, … | `add`, `moveToEnd`, `size`, `slotAt`, `get_f`, … |

Each side has limits the other does not. Template rows can only use `row.field` as an
expression, and allow no `<Show>`, `style:`, `ref`, child components or nested `<For>`
([ViewAst.lean](../Shief/Compiler/ViewAst.lean), the `inFor` branches of `lowerNode`).
Component rows can only take props that are row fields or constants. They are also
mounted one at a time, without the batched path that makes template rows fast (the
whiteboard spends about 28 ms of script adding 5,000 shapes).

## Goal

One list type, one binding model, one mount path and one table API. A template-row
`<For>` becomes syntax for a component-row `<For>`. The fast paths template rows have today
(batched mount, O(1) selection, one-op clear) become general mechanisms that every
component gets. No benchmark operation gets slower.

## Design

### 1. Inline bodies desugar to a component

Before lowering the view, the compiler replaces every `<For>` whose body is not a component
tag with a generated component plus a component-row `<For>`. The bench's table:

```lean
<For each={rows} as=(row, slot)>
  <tr class={if rows.isSelected slot then "danger" else ""}>
    <td class="col-md-1">{row.id}</td>
    <td class="col-md-4"><a on:click={selectRow slot}>{row.label}</a></td>
    <td class="col-md-1"><a on:click={removeRow slot}>…</a></td>
    <td class="col-md-6"></td>
  </tr>
</For>
```

becomes (names shown without hygiene):

```lean
shief_component For_rows where          -- generated in the parent's namespace
  prop id    : UInt32
  prop label : String
  prop sel0  : Bool
  event h0
  event h1
  action fwd0 := h0.emit
  action fwd1 := h1.emit
  view {
    <tr class={if sel0 then "danger" else ""}>
      <td class="col-md-1">{id}</td>
      <td class="col-md-4"><a on:click={fwd0}>{label}</a></td>
      <td class="col-md-1"><a on:click={fwd1}>…</a></td>
      <td class="col-md-6"></td>
    </tr>
  }

<For each={rows} as=(row, slot)>
  <For_rows id={row.id} label={row.label} sel0={rows.isSelected slot}
            on:h0={selectRow slot} on:h1={removeRow slot} />
</For>
```

The rewrite:

- **Row fields.** Each field `row.f` that the body reads becomes a prop, passed as `{row.f}`.
- **Parent reactives.** Each prop, signal, memo or context of the parent that the body
  reads becomes a prop with the same name, passed by name.
- **Slot.** If the body uses `slot` outside a handler or selector, it becomes a prop
  `slot : SlotId`.
- **Selectors.** Each subterm that has a selector's shape (§3) becomes a `Bool` prop, and the
  subterm is passed as its value.
- **Handlers.** Each handler `on:x={expr}` becomes an event of the generated component plus
  a forwarding action. The parent binds `on:hK={expr}`, so `expr` is still elaborated in the
  parent's scope with `slot` bound, as today. If the parent's action takes the DOM payload,
  the event carries it: `event hK : String` and `action fwdK (v : String) := hK.emit v`.
  The payload type comes from the event's declared payload once `EventSpec` lands
  ([dom-interop.md](dom-interop.md) step 3); until then it comes from `completeCall`'s rule.

Generated syntax keeps the source ranges of the user's terms. A type error in `{row.label ++ 1}`
must point at the row in the user's file, not at generated code.

Everything after this step sees only component rows. Forwarding costs one outbox message per
DOM event, which is negligible. The alternative, dispatching the body's handlers directly in
the parent, saves that message but needs a second dispatch path. See *Open questions*.

### 2. Props of list instances can be any expression

Today a prop of a `<For>` instance must be a row field or a constant, and contexts reach
instances through a separate path (`ctxValue` + `KeyedComps.mapLive`). Generalized, every
prop of a list instance is an expression, classified by what it reads:

| Reads | At mount | When an input changes |
|---|---|---|
| nothing | evaluated once | never |
| row fields | evaluated per row | `t.set_f` / `modify_f` on a field it reads: recompute for that slot, push, queue |
| parent reactives | evaluated once per flush | parent flush: push into every live instance (O(n), like a Solid effect per row) |
| a selector (§3) | `slot == key` per row | parent flush: push to the old and new slot only (O(1)) |
| row fields and parent reactives | per row | either of the above, recomputed from the row's columns |

Contexts become the "parent reactives" case: a context a list instance needs is a hidden
prop whose expression is the parent's context value. The *"must be a row field or a
constant; pass shared values with a context"* error goes away.

### 3. Selection becomes a general keyed selector

A prop expression is a selector when it is `slot == e`, `e == slot` or `t.isSelected slot`,
where `e` reads only parent reactives and has type `SlotId`. For each selector the parent
keeps the previous key in its `State`. When `e` changes, it pushes `false` into the old
key's instance and `true` into the new key's instance, queues both, and stores the new key.

`t.isSelected slot` and `t.selectSlot s` become sugar over a hidden parent signal
`t_selected : SlotId`. This replaces `selBits`, `KeyedList.prevSel/currSel`, `flushSelection`,
`RowSelectionBinding` and `matchIsSelected?`'s special lowering, and works for any signal of
type `SlotId`, not just the table's own selection.

### 4. One mount path: batched, record-based first render

Today a component's first render is a clone (`HYDRATE` via `OP_CLONE_TMPL`) followed by one
op per binding (`shiefRenderInit`). Template rows instead write one record per row that
generated JS applies while walking the clone. Every component switches to records.

Each component gets, in place of `shiefMount` / `shiefRenderInit`:

```lean
def shiefInit (base hBase strBase : UInt32) (props… ctxs…) : State  -- signals, memos; no ops
def shiefRecord (st : State) : BaseIO Unit   -- first value of each shell binding, in order
def shiefMountRest (st : State) : BaseIO State
  -- child components and lists (each its own batch), then the mount hook and its flush;
  -- the identity for a component with none of these (`isLeaf`)
```

and a generic driver in `Shief.Collection`:

```lean
class Mountable (σ : Type) where
  stride    : UInt32
  recordU32 : UInt32      -- static record size, for wireReserve
  recordF64 : UInt32
  isLeaf    : Bool
  record    : σ → BaseIO Unit
  rest      : σ → BaseIO σ

/-- One `OP_MOUNT` for `count` instances: allocate handles (contiguous, or the reuse list
    when `count = 1`), write each instance's slot (in a list) and record, end the batch,
    then mount what each instance contains. -/
@[specialize] def mountMany [Mountable σ] (tmpl parent anchor hBase count)
    (mk : (i base : UInt32) → σ) : BaseIO (Array σ)
```

A single child is `mountMany` with `count = 1`. `KeyedComps.append` is one `mountMany` call
instead of `count` separate mounts. Records must be contiguous in the op stream, so
`shiefRecord` only writes values. Children, lists and mount hooks run after the batch ends,
when every instance's handles already exist.

On the JS side, `HYDRATE` and `OP_SET_INSTANCE` go away. `MOUNT_BATCH[t]` (today's chunked
clone loop) reads, per instance: its base (if not contiguous), its slot (if it is in a list;
it stamps `__i` on the root, plus the list id `cx.rowOf` needs), and its record. It then
applies each binding's first value. That application code is generated per binding kind,
and it calls the same helpers the op interpreter uses for the matching update op
(`applyText`, `applyAttr`, `applyClass`, …). Each binding kind then has one JS
implementation instead of two.

### 5. One list type

`KeyedComps` becomes the only list. It takes over what `KeyedList` has and it lacks:

- **Contiguous handle range** (`rangeBase`, `rangeEnd`, `contiguous`). `clear` on a list of
  `isLeaf` instances whose range is contiguous emits a single `OP_CLEAR_CHILDREN` with range
  nulling and lowers `nodesTop`, as template rows do today. Other lists unmount each instance.
  Resources an instance holds (`Handle`s) are cleaned up by the host when it frees the
  owner's nodes ([dom-interop.md](dom-interop.md) §5), so leaf instances need no Lean-side visit.
- **`swap i j`** at visual positions, next to the existing `moveToEnd`. Both are cases of a
  general `move slot toIndex`.
- **A seed-threading `append`** as the single primitive. `push`, `add`, `appendBatch` and
  `replaceAll` are wrappers with `α := Unit`.

Updates go through the instance: `t.set_f slot v` writes the column, recomputes the props
that read `f`, pushes them into the instance and queues it. The flush at the end of the
dispatch patches the DOM. That is one extra queue step compared with today's immediate
patch, and repeated writes to a field in one action now produce one DOM write.

The merged table API:

| Kind | Operations |
|---|---|
| Rows | `add` (returns the slot), `push`, `appendBatch`, `replaceAll`, `append` (with seed), `clear`, `removeSlot` |
| Order | `swap`, `moveToEnd`, `move` |
| Reading | `size`, `slotAt`, `isLive`, `get_f` |
| Writing | `set_f`, `modify_f`, `toggle_f` (Bool fields) |
| Selection | `selectSlot`, `isSelected` (sugar, §3) |

`updateEvery_f` becomes a loop over `slotAt` in the bench. If measurements show it needs
to, it can stay as a library helper.

### 6. Routing

Every row handler now sits inside an instance whose root carries `__i`, so the slot always
comes from the route (`routeNext`). The dispatch's `slot` argument, `__s` and
`HandlerBinding.slotVar?` go away: `shiefDispatch (tag : UInt32)` and
`shief_lean_dispatch_event(tag)`.

## Prerequisites

- **A typed outbox.** Forwarded events carry any payload: `Pointer`, `Key`, any
  `HostRepr` structure. `OutMsg` (`tag`, `u`, `f`, `s`) can't hold those. Each component
  gets `inductive Out` with one constructor per event and one per context write, and
  `outbox : Array Out`. Parents deliver with `match` instead of comparing tags, which also
  removes the `0x80000000` convention for context writes.
- **`SlotId` as a prop and signal type** for the `slot` prop and the selection signal. The
  short-term fix is a `ValKind` case. The better fix is reactive values of any `BEq` type,
  with a `DomValue` class only where a value is bound to the DOM.

## Phases

Each phase passes `node web/test_all.mjs` and checks the bench with `node web/bench.mjs`.

1. **Typed outbox** (Lean only). No intended change in behaviour or speed.
2. **Batched, record-based mount for every component** (§4). Template rows are untouched.
   Expected: the whiteboard's "add 5,000 shapes" script time drops; the bench, which has no
   components in lists, is unchanged.
3. **General list props and selectors** (§2, §3) for component rows. Contexts in lists
   become a case of it.
4. **Desugar inline bodies** (§1), which moves the bench, `CounterTodo` and `TodoList`
   onto component rows with no source change, port the clear fast path and `swap` (§5), then delete `KeyedList` and the
   template-row path, drop `__s` and the dispatch `slot` argument (§6), and merge the table
   API in the README.
5. **Only if phase 4 regresses: leaf storage.** A component with only props (no signals,
   vars, memos, children or lists) keeps its props in the list's columns instead of an
   `Array State`, so a stateless row costs what a template row costs today.

Phases 2 and 4 edit the manifest emitter (`emitWalk`, `emitHydrate`, `emitMountBatch`) and
the host's mount and dispatch code. [dom-interop.md](dom-interop.md) step 3 rewrites the
same places (event stamping, routing), so they should land after it. Phases 1 and 3 are
Lean-only and can land any time.

## What disappears

- `KeyedList` and its operations (about 240 lines of [Collection.lean](../Shief/Collection.lean))
- `RowInitOp`, `RowFieldBinding(Kind)`, `RowSelectionBinding`, `CompiledForLoop`, and the
  `inFor` branches, `expectRowField`, `internBatchField` and the `curFor…` state in `lowerNode`
- `rowFieldTerm`, `rowWriteTerms`, `shiefEmit_<t>_<f>`, `shiefWrite_<t>`, the `rowTables`
  code generation, `selBits` and `flushSelection` in [Component.lean](../Shief/Compiler/Component.lean)
- `HYDRATE`, `emitInitOp`, `emitFieldReads`, `JsFragment.rows` in the manifest emitter
- `OP_SET_INSTANCE`, `__s`, the dispatch `slot` argument, `OutMsg`
- The second table API in the README, and the errors for `<Show>`, `style:` and components
  inside `<For>`, and for non-field props of `<For>` instances

## Performance

Phase 4's gate: median script time (`EventDispatch`) is no worse than 5% on any bench
operation, and the weighted geometric mean is within 2%. Script time is used instead of
click-to-paint because layout has outliers (see `07_create10k`). Also report WASM linear
memory at 10,000 rows: `JSHeapUsedSize` doesn't include it, so the current memory table
can't show the cost of per-row `State`.

Where it can regress, and the mitigation:

| Operation | New cost | Mitigation |
|---|---|---|
| create / replace / append | one `State` object per row (about 8 fields) and an `Array` push, plus a `shiefInit` call | phase 5 leaf storage |
| update every 10th | a queue push and a `shiefFlush` per updated row instead of an immediate patch | the flush checks 3 masks; expected to be in the noise |
| select | two prop pushes and two flushes instead of two direct patches | none needed; still O(1) |
| clear | must stay one op | contiguous range plus `isLeaf` (§5) |
| swap / remove | unchanged algorithms (`eraseVisualLoop`, order arrays) | none |

Expected wins: component rows mount in one batch (the whiteboard). Every component's first
render becomes one record instead of a separate op for each binding. Repeated writes in one
action are coalesced.

## Open questions

- **Forwarded events or direct dispatch for inline bodies?** Forwarding (§1) makes "an
  inline body is a component" literally true and reuses all of the component-row dispatch.
  Compiling the body's handlers into the parent's dispatch skips one outbox message per
  event, but it adds a second dispatch path. Start with forwarding.
- **Selectors keyed by value** (`row.id == selectedId`) need a value-to-slot index. They are
  left out; slot-keyed selectors cover today's uses.
- **`ref` inside rows.** A generated component has no actions that could read a ref.
  `use:` directives ([dom-interop.md](dom-interop.md) §5) cover the per-row element
  lifetime cases instead.
- **Nested `<For>`** needs a table per row, which `shief_store` doesn't model. Out of scope.
- **Local state in inline bodies** (a `signal` inside `<For>`): use a named component.
- **Keep `appendBatchSeed`-style seeds in the public API?** They exist so the generator's
  state isn't boxed. The seed-threading `append` stays as the primitive either way.

## Outcome

All five phases landed. Phase 4 regressed (mostly creation and memory: one `State` per row),
so phase 5 went in too, in a more general form than planned: any leaf component without
signals, memos, vars or provides is stateless in a list, generated inline bodies included.

What changed from the design:

- **Stateless rows keep no props at all**, not a copy of them in columns. The list stores
  one dirty mask per slot (bit *i* = the row's *i*-th prop). Flush and dispatch recompute
  the props from the table's columns and the parent's state. Dispatch builds a temporary
  `State` with `shiefInit`, so the component's actions are unchanged.
- **Clear and remove always unmount.** The "leaf" fast path only skips the DOM removals, and
  the handles are always released (handle reuse broke without that).
- **The list flush takes an explicit environment** (`flushDirty env f`): the closure must be
  closed for Lean's specializer to inline it, otherwise every row's props are boxed.
- **An empty class string emits nothing.** `class={if sel then "danger" else ""}` used to
  emit `setClass(el, "")` on every new row.

Measured in the same browser session against phase 3 (median script time, ms):

| Operation | Phase 3 | Phase 5 |
|---|---|---|
| replace 1k | 3.79 | 3.79 |
| append 1k | 1.80 | 1.77 |
| run 1k | 1.66 | 1.63 |
| create 10k | 15.24 | 15.04 |
| clear 1k | 1.97 | 1.99 |
| update every 10th | 0.024 | 0.024 |
| swap | 0.004 | 0.004 |
| remove | 0.014 | 0.014 |
| select | 0.006 | 0.008 |
| whiteboard: add 5,000 | 17.1 | 16.9 |
| whiteboard: select all 5,000 | 3.9 | 3.8 |
| whiteboard: clear 6,000 | 2.9 | 2.8 |

Select is 2 µs slower: the click goes through the row's forwarded event and a deferred
flush. WASM memory at 10,000 rows is 2.5 MB (phase 3: 2.25 MB, phase 4: 3.0 MB).

The cost is code size. Every list gets the full operation set and a generated patch
function, and the dispatch export is inlined:

| App | Phase 3 (raw) | Phase 5 (raw / gzip) |
|---|---|---|
| bench | 41,525 | 56,815 / 14,353 |
| todo | 32,213 | 47,054 / 11,917 |
| dashboard | 54,072 | 68,756 / 15,848 |
| whiteboard | 318,936 | 311,249 / 56,579 |
| interop | 38,876 | 39,405 / 9,949 |

Still open: value-keyed selectors, nested `<For>`, `ref` in rows, and generating only the
list operations a component calls (which would win most of the size back).
