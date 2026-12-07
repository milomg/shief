# Shief

A Lean 4 → WebAssembly UI framework. You write components with signals, memos, keyed
tables and a JSX-like view; a Lean elaborator compiles them into plain Lean code (state
struct, actions, mount/flush/dispatch) plus a generated JS manifest of templates and
hydration functions. At runtime, Lean writes a binary op buffer and a small JS host
(`web/shief-host.js`) applies it to the DOM.

```
Examples/Widgets/Counter.lean ─┐  shief_component  (compiled once, stored in .olean)
Examples/Widgets/Badge.lean   ─┤
Examples/Dashboard.lean ───────┘  shief_app  → links components → dist/dashboard-manifest.js
                                      │
              lake exe shief-wasm ────┴→ zig cc (wasm32) → dist/shief_dashboard.wasm
```

## Quick start

Requirements: the Lean toolchain from `lean-toolchain`, `zig` (for `zig cc --target=wasm32-freestanding`) and Node ≥ 20.

```bash
lake exe shief-wasm
```

```bash
node web/test_all.mjs
```

`lake exe shief-wasm` builds every default app: `Bench.Main` and the modules in
`Examples/` (`CounterTodo`, `Dashboard`, `Whiteboard`, `Playground`, `Interop`, `Nested`,
`Tree`, `Wide`, `Catalog`). If you changed Lean sources, run `lake build` first:
`shief-wasm` compiles the C that Lake already generated. To build one app, pass
`--app Examples.Dashboard --out dist/shief_dashboard.wasm`. Serve the repo root over HTTP
and open a page in `web/` (`index.html`, `todo.html`, `dashboard.html`, `whiteboard.html`).

### Dev server and playground

```bash
lake exe shief-dev
```

This serves the repo at <http://127.0.0.1:8000/>, which lists the pages in `web/`. It
watches `Shief/`, `Examples/`, `Bench/` and `c/src/` and rebuilds in dev mode, which uses
`-O1`, no LTO and no `wasm-opt`, and recompiles only the C files that changed. After a
rebuild, an app whose wasm or manifest changed is remounted in place (its state resets).
Lean and C errors appear in an overlay on the page, and a change under `web/` reloads the
page. Use `--port <n>`, and pass `--app <Mod>` (repeatable) to rebuild only some apps.

Remounting in place needs the page to pass the manifest as a URL:
`mountShief(wasmUrl, root, "../dist/x-manifest.js", options)`. A page that imports the
manifest module reloads instead. Dev builds overwrite `dist/`, so run `lake exe shief-wasm`
again before measuring size or speed.

The playground is at <http://127.0.0.1:8000/web/playground.html>. Edit a Shief app on the
left; 700 ms after you stop typing (or on Cmd/Ctrl+Enter) the dev server writes it to
`Playground/User.lean`, builds it with Lake and links `dist/playground/user.wasm`, and the
app reloads on the right. Build errors appear in the log pane. A compile takes about 1 to
2 s for a small app, plus about 5 s for the first one after the server starts. The compile
route runs arbitrary Lean code, so the server only listens on 127.0.0.1 and refuses
requests from other sites.

## Writing components

```lean
import Shief.Compiler

namespace Examples.Widgets

shief_component Counter where
  prop  label   : String          -- set by the parent, reactive
  prop  step    : UInt32
  event changed : UInt32          -- emitted to the parent (with a payload, or none)
  signal count  : UInt32 := 0     -- local state
  memo   big    : Bool   := count >= 10

  action inc := do
    let s ← step.get
    count.modify (· + s)
    changed.emit (← count.get)

  view {
    <div class="counter" class:big={big}>
      <h3>{label}</h3>
      <span>{count}</span>
      <button type="button" on:click={inc}>"+"</button>
      <Badge value={count} />       -- a component declared in another file
    </div>
  }
```

An app is a component with no props or events that also writes the manifest and exports
the WASM entry points. `manifest:=` is optional; the default is `dist/<module>-manifest.js`.

```lean
shief_app Dashboard manifest:="dist/dashboard-manifest.js" where
  signal apples : UInt32 := 0
  action setApples (v : UInt32) := do apples.set v
  view {
    <main>
      <Counter label="Apples" step={1} on:changed={setApples} />
      <p>{apples}</p>
    </main>
  }
```

### Clauses

| Clause | Generates |
|---|---|
| `prop p : T` | `p.get` (read-only in actions) and `shiefSetProp_p`, which the parent calls when the bound expression changes |
| `event e (: T)?` | `e.emit v`, which the parent delivers to the handler bound with `on:e={…}` |
| `signal s : T := init` | `s.get`, `s.set`, `s.modify` |
| `memo m : T := expr` | `m.get`. Memos are topologically sorted and recomputed in flush, with early cutoff |
| `table t : Row` | a keyed list (see below). `Row` comes from `shief_store` |
| `var v : T := init` | `v.get`, `v.set`, `v.modify`. Plain state of any type, not reactive (no dirty bit, can't be read by the view) |
| `context c` | reads context `c` (declared with `shief_context`) as `c.get`; `c.set` / `c.modify` write it through the provider |
| `provide c := expr` | provides context `c` to every descendant |
| `action a (x : T)* := doBlock` | a `StateT State BaseIO` action. Actions may call actions declared later |
| `mount := doBlock` | an action that runs once, right after the instance's first render |
| `slot n (x : T)*` | a slot whose content reads values the component gives it (see templates, below) |
| `view { … }` | template, hydration code, and flush bindings |

`T` for props, signals and memos is any type with `BEq` and `Inhabited`: numbers, `Bool`,
`String`, `Option`s, structures, `shief_store` rows and arrays of them. A prop's type is a
single term: write `prop xs : (Array Row)`.

### Components that render themselves

A component can render itself inside a `<For>` or a `<Show>` (a tree, a comment thread):

```lean
shief_component TreeItem where
  prop name : String
  prop kids : (Array Node)        -- `shief_store Node where id : UInt32; name : String; kids : Array Node`
  signal isOpen : Bool := true
  event picked : String
  action pass (n : String) := picked.emit n
  view {
    <li>{name}
      <Show when={isOpen}>
        <ul>
          <For each={kids} key={k.id} as=(k, ks)>
            <TreeItem name={k.name} kids={k.kids} on:picked={pass} />
          </For>
        </ul>
      </Show>
    </li>
  }
```

Its events, contexts and handlers work at any depth. It can also render itself inside the
content it gives a template's slot. Components that render each other go in a `mutual`
block:

```lean
mutual
shief_component Folder where
  prop kids : (Array Node)
  view { <ul><For each={kids} key={k.id} as=(k, ks)><Entry name={k.name} kids={k.kids} /></For></ul> }

shief_component Entry where
  prop name : String
  prop kids : (Array Node)
  view { <li>{name}<Folder kids={kids} /></li> }
end
```

Somewhere in each cycle there has to be a `<For>` or a `<Show>`: `<A>` holding `<B>` holding
`<A>` outside them would never end, and is an error. See `Examples/Tree.lean`.

### Templates: type parameters and slots that pass values

A component with type parameters, or with a `slot` clause, is a *template*. Each use makes a
component from it, so the generated code is as specific as a hand-written component's:

```lean
shief_component DataList (α : Type) where
  prop items : (Array α)
  slot item (x : α)                -- content for `item` reads `x`
  view {
    <ul>
      <For each={items} key={x.id} as=(x, xs)>
        <li><Slot name="item" x={x} /></li>
      </For>
    </ul>
  }

-- in a user:
<DataList items={tasks}>
  <Fill name="item">
    <span class:done={x.done}>{mark ++ x.title}</span>
    <button on:click={toggle x.id}>"toggle"</button>
  </Fill>
</DataList>
```

- `α` is worked out from the props the use gives (`items={tasks}` with `tasks : Array Task`
  makes `α := Task`). The template's code is checked for that type, so `x.id` only needs
  `Task` to have an `id`.
- The content reads the slot's values by the names the `slot` clause gives them, and also
  the user's props, signals, memos, contexts and enclosing `<For>` rows. Its handlers are the
  user's actions. A slot declared with `slot` can be inside the template's `<For>`; `slot
  default (x : α)` takes the use's children (`<Each items={xs}>{x.name}</Each>`).
- A use without such content shares the component made for the same types; a use with
  content gets a component of its own. See `Examples/Widgets/DataList.lean` and
  `Examples/Catalog.lean`.

### Events, host functions and resources

Events and browser APIs are declared, not built in (see `docs/dom-interop.md`). `open Shief`
brings in the standard ones from `Shief/Std.lean`.

```lean
shief_component Search where
  signal query   : String := ""
  signal results : String := ""
  var    timer   : Handle := {}

  mount := do discard <| fetch (.get "/api/recent") loaded

  action edit (q : String) := do
    query.set q
    cancel (← timer.get)                 -- debounce: drop the pending timer
    timer.set (← after 300 search)

  action search := do
    discard <| fetch (.post "/api/search" (← query.get)) loaded

  action loaded (r : Response) := do
    if r.ok then results.set r.body
  ...
```

- Standard library:
  - resources (each returns a `Handle`): `fetch`, `after`, `every`, and `onKeyDown` /
    `onKeyUp` (global, skipped while typing);
  - commands: `focus el`, `capturePointer el id`.
- Callbacks: an action name passed as a `Callback α` argument is that action's handler. The
  action takes at most one parameter, of type α. Results go to the instance that started the
  call. If that instance was removed, they are dropped.
- Cancelling: `cancel h` stops a resource. Removing the instance, or calling `destroy()`,
  stops all of its resources.
- Your own declarations:
  - `host_fn name (x : A) … : R` calls the export `name` of the `.js` file next to the
    `.lean` file.
    - `R = Unit` is a buffered command.
    - `R = Handle` is a resource (the JS may return a cleanup function).
    - Any other `R` is a query that returns right away.
  - `shief_event name : T := decoder on "domtype"` declares an event.
  - Values cross the boundary through `HostRepr`. Write `deriving HostRepr` on your own
    structures.
- The playground (`Examples/Playground.lean`) and `Examples/Interop.lean` use these.

### Contexts

```lean
shief_context tool : UInt32 := 0        -- UInt32, Int32, UInt64, Bool, Float or String

shief_component ToolButton where
  prop id : UInt32
  context tool                           -- reactive, like a prop
  memo active : Bool := tool == id
  action pick := do tool.set (← id.get)  -- sent up to the nearest provider
  view { <button class:active={active} on:click={pick}>"…"</button> }

shief_app Whiteboard manifest:="…" where
  signal tool : UInt32 := 0
  provide tool := tool                   -- any expression over props, signals and memos
```

Components between the provider and the consumer don't mention the context: the compiler
works out which contexts each component needs (its own `context` clauses plus its
children's, minus what it provides) and passes them down as hidden props. Without a provider,
a context has its declared default. A write (`c.set v`) is delivered to the nearest provider
and changes the provided signal only if the `provide` expression is a bare signal name;
otherwise it is dropped.

### View syntax

- Text: `"literal"` and `{expr}`. Expressions can read props, signals and memos by name.
- Attributes: `name="static"`, `name={expr}`, `class={expr}`, `class:foo={bool}`,
  `style:prop={expr}` and `prop:value={expr}` / `prop:checked={expr}`. Numeric expressions
  and `s!"translate({x} {y})"` interpolations are sent as numbers and joined in JS (no
  string is built in Lean).
- Events: `on:name={action args…}`, where `name` is any `shief_event` in scope. The standard
  ones (`Shief.On`) are:
  - `click`, `dblclick` (`Pointer`), `input` / `change` (the value), `check` (`checked`);
  - `keydown` / `keyup` (`Key`), `submit` (calls `preventDefault`), `focus` / `blur`;
  - `pointerdown` / `pointermove` / `pointerup` (`Pointer`: `x`, `y` relative to the handler
    element, `clientX`, `clientY`, `buttons`, `mods`, `id`), and `wheel` (`Wheel`, deltas in
    pixels).

  If the action's last parameter isn't given in the view, it takes the payload.
  `pointermove` and `wheel` are coalesced to one dispatch per animation frame.
- Refs: `ref={x}` on an element gives actions `x.get : ActionM NodeRef` to pass to host
  functions.
- SVG: `<svg>`, `<g>`, `<path>`, `<rect>`, … are created in the SVG namespace. A component
  whose root is an SVG element can be used inside an `<svg>`.
- Attribute values can be `Option`s: `display={if shown then none else some "none"}` sets
  the attribute for `some v` and removes it for `none`.
- `<Show when={bool}> … </Show>` mounts its body when the condition becomes true and
  unmounts it (releasing its handles) when it becomes false. It is a list of 0 or 1
  instances: a hidden table rendered by a `<For>` at the `<Show>`'s place, so the body can
  be anything a `<For>` body can be. Several children are wrapped in
  `<span style="display:contents">` (`<g>` in SVG). To toggle visibility on thousands of
  rows without making them stateful, bind an attribute instead (`display=`, `hidden=`).
- `<For each={table} as=(row, slot)> … </For>`. The body can be any view: elements,
  `<Show>`, nested `<For>`s, `style:`, components (with content) and handlers. Expressions
  can mix `row.field`, `slot`, the parent's props, signals, memos and contexts. Handlers can
  pass `slot`, row fields and the event's payload (`on:click={remove slot row.title}`,
  `on:pointerdown={grab slot}`). A `<For>` body can't contain a `ref`. A `<For>` that is its
  element's only child owns the element (and is cleared with one op); otherwise its rows go
  before a `<!---->` anchor at its place.
- `<For each={xs} key={x.id} as=(x, slot)> … </For>` over an array (`xs : Array Row` for a
  `shief_store Row`: a signal, prop or memo, any expression of them, or a field of an outer
  `<For>`'s row) keeps a hidden table equal to the array. When the array changes, the table
  is reconciled with it: by `key` (rows keep their instance and DOM, and move) or, without
  `key`, by position (rows update in place, the tail is mounted or unmounted). A nested
  `<For>` is one over a row field: `<For each={col.tasks} key={t.id} as=(t, ts)>`. Handlers in
  it can read the outer and inner rows and slots (`on:click={toggle cs t.id}`); each gets a
  name of its own in `as=(…)`.
- `<Component prop={expr} prop2="static" on:event={handler} />`. Tags that start with an
  uppercase letter are components, resolved by the current namespace, then its parents,
  then a unique short name.
- Slots: a component's view places content passed to it with `<Slot />` (the default slot)
  and `<Slot name="actions" />`. The user passes it as children:
  `<Card title="t"><Fill name="actions"><button …/></Fill><p>"body"</p></Card>`; children
  outside a `<Fill>` go to the default slot, and an unfilled slot stays empty. The content
  belongs to the user: it reads the user's props, signals and rows, and its handlers are the
  user's actions, wherever the child puts it. A `<Slot>` can be inside the child's `<Show>`
  (hiding moves the content out and keeps its state). A slot inside the child's `<For>`, or
  one that passes values to its content, is declared with `slot` (see templates). Content
  that is exactly a `<Slot>` passes the user's own slot on (`<Fill name="actions"><Slot
  name="tools" /></Fill>`). See `Examples/Widgets/Card.lean` and `Examples/Nested.lean`.
- Every `<For>` row is a component instance. An inline body is compiled to a generated row
  component whose props are the row fields, `slot` and parent values it reads, so
  `<For …><Component p={row.field} q={count + 1} on:e={h slot} /></For>` and an inline body
  work the same way. Setting a field (`t.set_f slot v`) marks only the props that read it,
  in that row only, and the flush patches only the rows that changed. A parent signal read
  by the rows marks every live row, except a *keyed selector*: a prop `slot == key` (or
  inside `if slot == key then … else …`) where `key : SlotId` reads only the parent marks
  just the old and new key's row. Selection is an ordinary signal:
  `signal selected : SlotId := SlotId.none` and `class={if slot == selected then "danger" else ""}`.
- A row component with no signals, memos, vars, provides or children is *stateless*: the
  list stores no per-row `State`, only the row's columns and a dirty mask, and rebuilds its
  props from the columns when it flushes or handles an event. Inline bodies are stateless
  unless they contain a stateful component.
- To hit-test thousands of instances with one handler on the container, declare an event
  whose decoder calls `rt.instanceAt(e.target, el)`. That returns the slot of the `<For>`
  instance under the pointer (see `press` in `Examples/Whiteboard.lean`).

### Tables

`shief_store Row where f : T …` declares a row type and its column storage (`Columnar`:
unboxed arrays for `UInt32`, `Int32`, `UInt64`, `Bool`, `SlotId` and `Float`, an `Array`
otherwise). For `table t : Row` (rendered by exactly one `<For>`), a component gets a
`t : Shief.Collection.Table …`; its operations are library code, and the compiler only
generates the hooks (how an instance is mounted, refreshed and unmounted):

- adding: `t.add row` (returns the `SlotId`), `t.push row`, `t.appendN n gen` and
  `t.append n seed step`, which threads an unboxed seed through the generator and mounts
  the rows in one batch;
- removing and reordering: `t.clear`, `t.remove slot` and `t.move slot i` (to visual
  position `i`, the end when past it; the end is on top in SVG);
- replacing: `t.setAll rows key` reconciles the table with `rows` by `key`: rows whose key
  is still there keep their instance and DOM (only changed fields are pushed), the others
  are unmounted, new ones are mounted in one batch, and only rows off a longest increasing
  subsequence move;
- reading: `t.size`, `t.slotAt i`, `t.isLive slot`, `t.toArray` and `t.get_f slot` per
  field;
- writing, per field: `t.set_f slot v` and `t.modify_f slot fn`.

## How components work

- Each component compiles to `namespace N` holding a `State` structure (its signals, memos,
  tables and child instances), an `ActionM := StateT State BaseIO`, and
  `shiefMount` / `shiefFlush` / `shiefDispatch`. The parent stores the child's `State` in
  a field and calls those three functions, and never inlines the child's code.
- A component's signature and JS fragment go into an environment extension, so
  `shief_component` in one module is visible to every module that imports it.
- `shief_app` links the components: a DFS from the root assigns each component a patch and
  template offset (its `Link`) and writes one manifest. At startup the root's init stores
  each `Link` in that component's `shiefLink` ref.
- Every instance has a DOM-handle base (from a global bump allocator), a handler-tag base,
  and the patch base from its `Link`. The same compiled code therefore serves any number of
  instances. A component's tags are its handlers, then a fixed range for each static child,
  then one tag per list; a list's instances number their tags from 0.
- Dirty tracking is one `UInt64` per instance, with one bit per prop, context, signal and
  memo. Bit 63 means "a child or list instance needs a flush". A component with more than
  63 of them has more words: the first holds 62, bit 62 says "a later word is dirty", and
  the later words hold 64 each. The parent flushes itself, pushes changed props and
  contexts into children, then flushes the dirty children. A list keeps a queue of dirty
  slots with a mask per slot; for a stateless row the mask is the row's whole dirty state.
- A child is mounted at a `<!---->` anchor comment and inserted before it.
- Events and context writes from a child go into its outbox. After the child's dispatch, the
  parent delivers each message: to the handler bound with `on:e`, to the signal behind a
  `provide`, or up to its own parent.
- Each `<For>` instance root is stamped with its slot and its list's tag. For an event, the
  host collects the (list tag, slot) pairs on the path from `e.target` up to the root.
  Dispatch follows them from the root, one list per level, to the instance that owns the
  handler, whose own tag comes last. A tag is relative to its instance, so nesting depth is
  not limited by a tag range.
- A component that renders itself, or a `mutual` block of components that render each
  other, uses components before they are defined. It does so through an erased interface
  per component, `C.shiefRec`: the same functions, over `AnyState`, declared `@[extern]` and
  implemented by `@[export]` definitions once `C` is. The views as written (with slot
  content and the templates they use) say who renders whom and which contexts each needs;
  each component's handler-tag count is learnt by elaborating the group once and discarding
  the result, then the group is elaborated for real.
- A template is stored as syntax. A use elaborates it again, in the template's scope, in a
  namespace of its own (`T.inst✝h`) where each type parameter is an abbreviation for the
  type found. A scoped slot's content becomes a component made like an inline `<For>`
  body's row; the component made from the template takes what the content reads as props
  and passes its events up.
- Slot content is a template of the user's (a *fragment*), mounted detached right after the
  user's own record, with the user's handles and handler tags. The child gets the
  fragment's root as a `UInt32` prop and a `.slot` binding inserts it before the
  `<Slot>`'s anchor. The fragment root's `__up` points at the placeholder where the child
  is mounted, so the host's path walk (and so event routing) follows the user's tree, not
  the DOM.
- A row handler that reads row fields (or an inner `<For>`'s row and slot) sends them with
  its event: the generated row component emits a payload structure that the parent's
  handler takes apart.
- A binding is a sink (text, attribute, class, property, style property or class toggle) and
  a value (a wire value, a choice between two strings, or an interpolation). Each binding is
  one `PATCH` function in the manifest: an update is `OP_PATCH id node` plus the values, and
  the mount record fills every binding of a new instance the same way.
- A list mounts its new rows in one batch: one op carries a record of values per row, and
  the manifest's JS clones the row template and fills it in.
- DOM handles of removed instances go on a free list and are reused by the next mount.

## Whiteboard performance

Measured in Chrome on a 60 Hz display with 5,000 shapes.
"Script" is the time spent in the event handler: WASM dispatch, flush and DOM writes.

| Interaction | Script per event (median / p95) | Frame time (median / p95) |
|---|---|---|
| Pan (wheel) | 0.1 / 0.2 ms | 16.7 / 18.3 ms |
| Zoom (ctrl + wheel) | 0.1 / 0.2 ms | 16.7 / 17.4 ms |
| Drag one shape | 0.1 / 0.2 ms | 16.7 / 16.8 ms |
| Drag all 5,000 selected shapes | 4.0 / 4.9 ms | 16.7 / 18.6 ms |

Adding 5,000 shapes takes about 17 ms of script; clearing them takes about 3 ms. Panning
and zooming change one `transform` attribute. Moving a shape changes only that shape's
`transform`.

## Limitations

- `shief_app` has no slots and can't render itself.
- Components that render each other must be in one `mutual` block (a component defined
  later can't be named), and a template can't be in one or render itself. A recursive group
  is elaborated twice (see above), so it compiles about twice as slowly. Its contexts are
  planned from the views as written, which can give a component a context it doesn't need
  (an unused field).
- Each use of a template that gives content for a `slot` compiles its own copy of the
  template (about as much code as a component with the same lists). Uses without such
  content share one copy per type.
- A template's type parameters must be worked out from the props a use gives. A template's
  code is only checked when it is used, so its errors are reported at its first use.
- An event's payload fills only a handler's last parameter, and callbacks take at most one
  parameter.
- Lean keywords such as `section` can't be used as tag names.
- Toolchain library code (`Init`, `Std`, `Lean`, such as `String.splitOn` or `toString` on
  numbers) is compiled on demand. When the link finds undefined symbols, the build
  generates C for the toolchain modules that define them (`lean -c` on the toolchain's
  sources), compiles them and links again; unused code is dropped. The first app that needs
  a module pays for generating its C (well under a second for most `Init` modules, several
  seconds for a large `Lean` module); it is cached in `.lake/build/wasm_core/<toolchain>/`.
  Module initializers don't run: constants work (they are built on first use), but state
  set up by `initialize` / `builtin_initialize` in those modules (such as `IO` refs) does
  not. Runtime primitives (`lean_*`) still have to exist in `c/src/libleanrt_web.c`.
- `Std.fetch` has no streaming, and request headers are limited to `Content-Type` (write your
  own `host_fn` for more).
- A `<For>` iterates a `table` or an `Array` of `shief_store` rows.
- Row handlers in an inline `<For>` body can pass on an event's payload only if its type is
  a single constant (such as `Pointer`). Use a named component for anything else.
- An array `<For>` compares the whole array on change and reconciles it (`O(n)`); for large
  lists edited row by row, use a `table` and its per-field setters.
- The whiteboard WASM is much larger than the other examples (about 341 KB raw, 64 KB gzip),
  because the generated Lean code for its actions and list operations is large. The boxing
  audit also reports warnings for it: `SlotId` in an `Array`, the batch generator closure and
  `for` range loops.
- The manifest is written as a side effect while `shief_app` elaborates, not as a Lake
  artifact. If you delete `dist/*-manifest.js` while the app's `.olean` is still cached, Lake
  won't recreate it: touch the app file (or `lake clean`) and rebuild.

## Layout

| Path | What |
|---|---|
| `Shief/Compiler/Component.lean` | `shief_component` / `shief_app` elaborators, templates, recursive groups |
| `Shief/Compiler/ViewAst.lean` | view parsing and lowering to templates and bindings |
| `Shief/Compiler/Context.lean` | `shief_context` |
| `Shief/Compiler/Store.lean` | `shief_store`: row types and their column storage |
| `Shief/Compiler/Host.lean` | `shief_event`, `host_fn`, `deriving HostRepr`, shapes for the JS codec |
| `Shief/Compiler/ManifestEmit.lean` | component registry, linker, JS manifest emitter |
| `Shief/Collection.lean` | `KeyedComps` (the one list type: rows of component instances, stateful or stateless) and `Table` |
| `Shief/Runtime/` | ID types, op buffer externs, the host codec and `Handle` / `Callback` (`Host.lean`) |
| `Shief/Std.lean`, `Shief/Std.js` | standard events, fetch, timers, global keys, focus, pointer capture |
| `Shief/Dev.lean` | `lake exe shief-dev`: dev server, rebuild on save, playground compile routes |
| `Shief/Build.lean` | build driver for `lake exe shief-wasm` (module closure, cached zig cc, boxing audit) |
| `web/shief-dev-client.js` | injected by the dev server: remounts apps, shows build errors |
| `c/src/` | freestanding Lean runtime and bridge for wasm32 |
| `web/shief-host.js` | op-buffer interpreter and event delegation |
| `web/test_all.mjs` | end-to-end tests against a mock DOM |
| `Examples/Playground.lean`, `web/playground.html` | the playground UI (itself a Shief app) and `web/playground-run.html`, which runs the compiled app |
| `Examples/Nested.lean`, `Examples/Widgets/Card.lean` | slots (default, named, inside `<Show>`, passed on) and nested `<For>` over row arrays |
| `Examples/Tree.lean` | components that render themselves or each other (`mutual`), and recursion through slot content |
| `Examples/Catalog.lean`, `Examples/Widgets/DataList.lean` | templates: generic components, slots that pass values, content in a `<For>` |
| `Examples/Wide.lean` | a component with more than 63 reactive values (generated) |
| `Examples/Whiteboard.lean`, `Examples/Whiteboard/` | infinite-canvas whiteboard: SVG, pointer, wheel and key events, contexts, components in `<For>` |
| `docs/` | design notes: `dom-interop.md`, `unified-for.md`, `one-abstraction.md` |
| `docs/archive/` | original design and research notes (pre-component, partly outdated) |
| `BENCHMARK_RESULTS.md` | Chrome benchmark against VanillaJS and SolidJS |
