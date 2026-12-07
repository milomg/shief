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

`lake exe shief-wasm` builds every default app (`Bench.Main`, `Examples.CounterTodo`,
`Examples.Dashboard`, `Examples.Whiteboard`, `Examples.Playground`). If you changed Lean sources, run `lake build`
first: `shief-wasm` compiles the C that Lake already generated. To build only one app, pass
`--app Examples.Dashboard --out dist/shief_dashboard.wasm`.
Serve the repo root over HTTP and open `web/index.html`, `web/todo.html`,
`web/dashboard.html` or `web/whiteboard.html`.

### Playground

```bash
lake exe shief-dev
```

Open `http://127.0.0.1:8000/web/playground.html`. Edit a Shief app on the left; 700 ms after
you stop typing (or on Cmd/Ctrl+Enter) the dev server writes it to `Playground/User.lean`,
builds it with Lake and links `dist/playground/user.wasm`, and the app reloads on the right.
Build errors appear in the log pane. A compile takes about 1 to 2 s for a small app, plus
about 5 s for the first one after the server starts. The compile route runs arbitrary
Lean code, so the server only listens on 127.0.0.1 and refuses requests from other sites.

### Dev server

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

## Writing components

```lean
import Shief.Compiler

namespace Examples.Widgets

shief_component Counter where
  prop  label   : String          -- set by the parent, reactive
  prop  step    : UInt32
  event changed : UInt32          -- emitted to the parent (payload: UInt32, Bool, String or none)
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
| `view { … }` | template, hydration code, and flush bindings |

`T` for props, signals and memos is one of `UInt32`, `Int32`, `UInt64`, `Bool`, `Float` and `String`.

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
  whose root is an SVG element can be used inside an `<svg>`. `<Show>` inside SVG toggles
  `display="none"` instead of removing nodes.
- `<Show when={bool}> … </Show>`
- `<For each={table} as=(row, slot)> … </For>`. The body can be any view: elements,
  `<Show>`, `style:`, components and handlers. Expressions can mix `row.field`, `slot`, the
  parent's props, signals, memos and contexts, and `table.isSelected slot`. Handlers can pass
  `slot` and the event's payload (`on:click={remove slot}`, `on:pointerdown={grab slot}`) but
  can't read `row` (read it in the action with `t.get_f slot`). A `<For>` can't contain
  another `<For>` or a `ref`.
- `<Component prop={expr} prop2="static" on:event={handler} />`. Tags that start with an
  uppercase letter are components, resolved by the current namespace, then its parents,
  then a unique short name.
- Every `<For>` row is a component instance. An inline body is compiled to a generated row
  component whose props are the row fields, `slot` and parent values it reads, so
  `<For …><Component p={row.field} q={count + 1} on:e={h slot} /></For>` and an inline body
  work the same way. Setting a field (`t.set_f slot v`) marks only the props that read it,
  in that row only, and the flush patches only the rows that changed. A parent signal read
  by the rows marks every live row; `t.isSelected slot` marks only the old and new row.
- A row component with no signals, memos, vars, provides or children is *stateless*: the
  list stores no per-row `State`, only the row's columns and a dirty mask, and rebuilds its
  props from the columns when it flushes or handles an event. Inline bodies are stateless
  unless they contain a stateful component.
- To hit-test thousands of instances with one handler on the container, declare an event
  whose decoder calls `rt.instanceAt(e.target, el)`. That returns the slot of the `<For>`
  instance under the pointer (see `press` in `Examples/Whiteboard.lean`).

### Tables

`shief_store Row where f : T …` declares a row type and its column storage. For
`table t : Row` (rendered by exactly one `<For>`), a component gets:

- adding: `t.add row` (returns the `SlotId`), `t.push row`, `t.appendBatch n gen`,
  `t.replaceAll n gen`, and `t.appendBatchSeed n seed step` / `t.replaceAllSeed n seed step`,
  which thread an unboxed seed through the generator;
- removing and reordering: `t.clear`, `t.removeSlot slot`, `t.moveToEnd slot` (on top in
  SVG) and `t.swapVisual i j`;
- reading: `t.size`, `t.slotAt i`, `t.isLive slot`, and `t.get_f slot` per field;
- writing, per field: `t.set_f slot v`, `t.modify_f slot fn`, `t.updateEvery_f k fn` and,
  for Bool fields, `t.toggle_f slot`;
- selection, when the view reads `t.isSelected slot`: `t.selectSlot slot`,
  `t.isSelected slot` and `t.selected`.

## How components work

- Each component compiles to `namespace N` holding a `State` structure (its signals, memos,
  tables and child instances), an `ActionM := StateT State BaseIO`, and
  `shiefMount` / `shiefFlush` / `shiefDispatch`. The parent stores the child's `State` in
  a field and calls those three functions, and never inlines the child's code.
- A component's signature and JS fragment go into an environment extension, so
  `shief_component` in one module is visible to every module that imports it.
- `shief_app` links the components: a DFS from the root assigns each component a string and
  template offset (its `Link`) and writes one manifest. At startup the root's init stores
  each `Link` in that component's `shiefLink` ref.
- Every instance has a DOM-handle base (from a global bump allocator), a handler-tag base
  (the parent hands each child a fixed range after its own handlers), and the string base
  from its `Link`. The same compiled code therefore serves any number of instances.
- Dirty tracking is one `UInt64` per instance, with one bit per prop, context, signal, memo and
  selection. Bit 63 means "a child or list instance needs a flush". The parent flushes itself,
  pushes changed props and contexts into children, then flushes the dirty children. A list
  keeps a queue of dirty slots with a mask per slot; for a stateless row the mask is the
  row's whole dirty state.
- A child is mounted at a `<!---->` anchor comment and inserted before it.
- Events and context writes from a child go into its outbox. After the child's dispatch, the
  parent delivers each message: to the handler bound with `on:e`, to the signal behind a
  `provide`, or up to its own parent.
- Each `<For>` instance root is stamped with its slot. For an event, the host collects the
  slots on the path from `e.target` up to the root. Dispatch takes only the handler tag and uses
  the outer entries to reach the instance that owns the handler.
- A list mounts its new rows in one batch: one op carries a record of values per row, and
  the manifest's JS clones the row template and fills it in.
- DOM handles of removed instances go on a free list and are reused by the next mount.

## Whiteboard performance

Measured in Chrome (the Claude desktop app's browser pane, 60 Hz display) with 5,000 shapes.
"Script" is the time spent in the event handler: WASM dispatch, flush and DOM writes.

| Interaction | Script per event (median / p95) | Frame time (median / p95) |
|---|---|---|
| Pan (wheel) | 0.1 / 0.2 ms | 16.7 / 18.3 ms |
| Zoom (ctrl + wheel) | 0.1 / 0.2 ms | 16.7 / 17.4 ms |
| Drag one shape | 0.1 / 0.2 ms | 16.7 / 16.8 ms |
| Drag all 5,000 selected shapes | 4.0 / 4.9 ms | 16.7 / 18.6 ms |

Adding 5,000 shapes takes about 17 ms of script. Clearing them takes about 3 ms. Panning and zooming change one `transform` attribute. Moving a shape changes
only that shape's `transform`.

## Limitations

- Components can't take children (slots).
- At most 63 reactive bits per component. Split larger components into children.
- Event handler injection fills only the single trailing parameter, and callbacks take at most
  one parameter.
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
- Contexts, props and signals are limited to `UInt32`, `Int32`, `UInt64`, `Bool`, `Float`
  and `String`.
- Row handlers in an inline `<For>` body can't read `row`, and can pass on an event's payload
  only if its type is a single constant (such as `Pointer`). Use a named component for
  anything else.
- The whiteboard WASM is much larger than the other examples (about 311 KB raw, 57 KB gzip),
  because the generated Lean code for its actions and list operations is large. The boxing
  audit also reports warnings for it: `SlotId` in an `Array`, the batch generator closure and
  `for` range loops.
- The manifest is written as a side effect while `shief_app` elaborates, not as a Lake
  artifact. If you delete `dist/*-manifest.js` while the app's `.olean` is still cached, Lake
  won't recreate it: touch the app file (or `lake clean`) and rebuild.

## Layout

| Path | What |
|---|---|
| `Shief/Compiler/Component.lean` | `shief_component` / `shief_app` elaborators |
| `Shief/Compiler/ViewAst.lean` | view parsing and lowering to templates and walk trees |
| `Shief/Compiler/Context.lean` | `shief_context` |
| `Shief/Compiler/Store.lean` | `shief_store`, value kinds |
| `Shief/Compiler/ManifestEmit.lean` | component registry, linker, JS manifest emitter |
| `Shief/Collection.lean` | `KeyedComps`: the one list type (rows of component instances, stateful or stateless) |
| `Shief/Runtime/` | ID types, op buffer externs, the host codec and `Handle` / `Callback` (`Host.lean`) |
| `Shief/Compiler/Host.lean` | `shief_event`, `host_fn`, `deriving HostRepr`, shapes for the JS codec |
| `Shief/Std.lean`, `Shief/Std.js` | standard events, fetch, timers, global keys, focus, pointer capture |
| `Shief/Dev.lean` | `lake exe shief-dev`: dev server, rebuild on save, playground compile routes |
| `Shief/Build.lean` | build driver for `lake exe shief-wasm` (module closure, cached zig cc, boxing audit) |
| `web/shief-dev-client.js` | injected by the dev server: remounts apps, shows build errors |
| `c/src/` | freestanding Lean runtime and bridge for wasm32 |
| `web/shief-host.js` | op-buffer interpreter and event delegation |
| `web/test_all.mjs` | end-to-end tests against a mock DOM |
| `Examples/Playground.lean`, `web/playground.html` | the playground UI (itself a Shief app) and `web/playground-run.html`, which runs the compiled app |
| `Examples/Whiteboard.lean`, `Examples/Whiteboard/` | infinite-canvas whiteboard: SVG, pointer, wheel and key events, contexts, components in `<For>` |
| `docs/archive/` | original design and research notes (pre-component, partly outdated) |
| `BENCHMARK_RESULTS.md` | Chrome benchmark against VanillaJS and SolidJS |
