<h1 align=center>shief</h1>
<div align=center>lean ➡️ wasm ui components</div>
<br />

### why?

Shief apps follow a model, `update`, and `view` loop in Lean. The `html!` macro compiles each view into a static HTML template at compile time. On update, Lean compares each dynamic hole against the previous state and writes DOM patches to a binary op buffer for a tiny JS host to apply. There is no virtual DOM, no generated JS, and no JS framework.

```lean
import Shief.Html

namespace Counter
open Shief

inductive Msg where
  | inc | reset

def update : Msg → UInt32 → UInt32
  | .inc, n => n + 1
  | .reset, _ => 0

def view : View UInt32 Msg := html! n =>
  <div class:big={n >= 5}>
    <button type="button" on:click={.inc}>"Clicked " {n} " times"</button>
    <button type="button" on:click={.reset}>"Reset"</button>
  </div>

initialize App.run { init := 0, update, view : App UInt32 Msg }

end Counter
```

### views & components

- **Control flow:** `<For each={s.rows} key={r.id} as=r>…</For>` renders keyed lists using a longest increasing subsequence to minimize DOM moves. Omit `key` to diff by position. `<Show when>` and `<Match on><Case pat>` toggle regions.
- **Fragments:** Views, list rows, `<Show>` bodies, and `<Case>` arms can return any sequence of sibling nodes—or nothing—without a wrapper element.
- **Sub-views:** `<Mount view={v} state={e} msg={f}/>` projects a view onto part of the state and wraps its messages. Stateless views are plain Lean functions.
- **Components:** A `Component` has its own `init`, `update`, and `view`, mounted with `<Mount component={c} props={e}/>`. Add `key={k}` to remount fresh when `k` changes. Local messages patch only that instance, `emit` forwards messages to the parent, and state moves or unmounts with its list row. An `App` is simply the root component.

### state, contexts & effects

- **Contexts:** Provide a value with `on := theme.provide (·.theme)` and read it anywhere below with `on := theme.read fun t s => { s with theme := t }`. Only readers re-render when the value changes.
- **Keyed subscriptions & tables:** Read a single key from a context with `selected.take (·.id) fun on s => { s with active := on }`. Only the affected keys update—changing a selection wakes just the old and new items. `Shief.Table` provides structurally shared `Map` and `ZSet` tables whose diff cost is proportional to what changed.
- **Wires:** Contexts and effects are libraries built on `Wire`, the lifecycle hook mechanism attached to a component's `on` field. Combine multiple wires with `++`.
- **Effects:** The `on!` macro declares host calls. Arms triggered by `mount`, `unmount`, a message (`msg pat`) or a changed value start each call once. Calls in a `while c` arm stay active while `c` holds and cancel automatically when `c` turns false or the component unmounts; there, `.as k` keys a call so it restarts when `k` changes. Replies arrive as events on the component that started the call:

  ```lean
  on := on! (p, s) =>
    | mount, p.id     => storageSet "lastOpened" (toString p.id)
    | msg (.rename t) => storageSet "title" t
    | while s.saved   => after 1500 .settled
    | while true      => (fetch (.get s!"/api/items/{p.id}") .loaded).as (toString p.id)
    | unmount         => storageSet "lastClosed" (toString p.id)
  ```

### js interop

- **Host functions:** Built-in calls (`fetch`, storage, history, timers, focus, frames) are plain JS functions in [`web/shief-std.js`](web/shief-std.js). Pass custom functions through `mount`'s `fns` option.
- **Directives:** `use:d={v}` attaches a lifecycle hook to a DOM element. It starts on mount, updates when `v` changes, and cleans up on removal. Built-ins include `use:focus` and `use:measure`; register custom directives via `mount`'s `uses` option. Directives send data back as DOM events handled with `on:` and `ev.detail`.
- **Event readers & modifiers:** Event data crosses from JS to Lean lazily by name, so handlers pay only for what they read. Standard readers (`ev.value`, `ev.checked`, `ev.key`, `ev.x`/`ev.y`, `ev.dataId`, `ev.detail`, `ev.files`, `ev.text`, `ev.scroll`, `ev.selection`) live in [`web/shief-std.js`](web/shief-std.js); add custom ones via `mount`'s `reads` option and read them with `ev.read "name"`. Supported modifiers are `.stop`, `.prevent`, and single-key filters like `on:keydown.enter`.
- **Dynamic `JsRef`:** For imperative JS APIs that don't fit declarative views or `on!` calls, [`Shief/Js.lean`](Shief/Js.lean) provides reference-counted `JsRef` handles (`get`, `set`, `call`, `new`) with automatic host cleanup.

### usage

Requires the Lean toolchain and Node ≥ 20.

```bash
# Build all example and test WASM bundles into dist/
lake exe shief build

# Start the live-reloading dev server at http://127.0.0.1:8000/
lake exe shief dev --web examples/web

# Run end-to-end tests on the mock DOM
node test/run.mjs
```

To run the same test suite in a real browser, open <http://127.0.0.1:8000/test/> and run `await testAll()` then `testText()` in the console.

Mount any built bundle in HTML using [`web/shief-host.js`](web/shief-host.js):

```js
import { mount } from "/__shief/shief-host.js";
await mount("/dist/bench.wasm", document.getElementById("main"));
```

### layout

- [`Shief/App.lean`](Shief/App.lean): views, lists, components, `Mount`/`Wire`/`Hook` core, and app loop
- [`Shief/Effect.lean`](Shief/Effect.lean): host calls and subscriptions built on `Wire`
- [`Shief/Context.lean`](Shief/Context.lean), [`Shief/Table.lean`](Shief/Table.lean): contexts and structurally shared `Map`/`ZSet` tables
- [`Shief/Js.lean`](Shief/Js.lean): dynamic `JsRef`/`JsVal` bridge
- [`Shief/Html.lean`](Shief/Html.lean), [`Shief/On.lean`](Shief/On.lean): compile-time `html!` and `on!` macros
- [`Shief/Std.lean`](Shief/Std.lean): standard host calls, directives, and event readers
- [`ShiefTools/`](ShiefTools/): WASM builder (`shief build`) and embeddable dev server (`shief dev`)
- [`web/`](web/): js browser runtime ([`shief-host.js`](web/shief-host.js), [`shief-std.js`](web/shief-std.js), [`shief-dev-client.js`](web/shief-dev-client.js))
- [`examples/`](examples/): demo apps (`Bench`, `Dashboard`, `Whiteboard`) and HTML pages
- [`test/`](test/): mock-DOM and real-browser test suites plus `TestApps` fixtures
