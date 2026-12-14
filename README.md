<h1 align=center>shief</h1>
<div align=center>lean ➡️ wasm ui components</div>
<br />

### why?

Apps are written in Lean as a model, an `update` and a view, as in Elm. `html!` lays out each
view's HTML template at compile time; at runtime an update re-reads the view's holes against the
previous state and Lean writes the DOM changes to a binary op buffer that a small host applies:
no virtual DOM, no generated JS, no JS framework.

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

- **Lists:** `<For each={s.rows} key={r.id} as=r>…</For>`, keyed (moves only rows off a longest
  increasing subsequence) or, without `key`, by position. `<Show when>` and
  `<Match on><Case pat>` pick regions.
- **Fragments:** a view, a row, a `<Show>` body or a `<Case>` arm is any run of nodes (one element, text,
  `<td>`s or `<dt>`/`<dd>` pairs, or nothing), with no element put around it.
- **Views of part of the state:** `<Mount view={v} state={e} msg={f}/>` shows `v` on part of the
  state and wraps its messages. A view with no state of its own is a function returning a view.
- **Components:** a `Component` is an app in small: `init`, `update` and a view of what its parent
  gives it and its own state, which is kept where it is mounted (`<Mount component={c} props={e}/>`,
  or with `key={k}` to remount fresh when `k` changes).
  In a list its state moves with its row and goes with it. A message it keeps to itself patches only
  that instance; `emit` says what it sends on to its parent. Its host calls report back to it and
  stop when it goes. An app is the outermost component.
- **Contexts:** a value such as a theme or a session is provided by one component
  (`on := theme.provide (·.theme)`) and read into the state of any component below
  (`on := theme.read fun t s => { s with theme := t }`), with nothing in between passing it on.
  A reader is shown again when the value changes; nothing else is. A reader that needs only what the
  value says at a key takes that (`selected.take (·.id) fun on s => { s with active := on }`), and is
  told of a change at that key alone: a new selection reaches the two items it concerns, however many
  read it.
- **Tables:** what a context's value needs to be read at a key is `Table`: what it says at a key, and
  the keys at which two of them differ. `import Shief.Table` has two, a `Map` and a `ZSet` (keys with
  counts, put together with `+` and `-`). A changed one shares all but a path with the one before, so
  finding where they differ costs what changed, not what is there; anything else with the two functions
  is a table too. Contexts and tables are libraries: the core knows of neither. They are built on
  `Wire`, what a component runs beside its view, which any library can use: a hook that takes
  something in before a step and lets go of it as the component goes, or one that offers something
  to what the component mounts, before and after its nodes are patched.
- **Effects:** `on` also says which host calls (`fetch`, storage, history, timers, focus, …) each step
  makes (joined to any contexts with `++`), written with `on!` as events and the calls each sets off: `mount`, `unmount`, a message
  (`msg pat`), a condition turning on or off (`posedge c`, `negedge c`), or any value that changed,
  whatever changed it. The calls of a `while c` arm run while `c` holds and are cancelled when it
  stops or the component goes; a call's own key (`.as k`) restarts it when `k` changes or keeps a
  set of them, one per key. What a call reports comes back as an event to the component that made it:

  ```lean
  on := on! (p, s) =>
    | mount, p.id     => storageSet "lastOpened" (toString p.id)
    | msg (.rename t) => storageSet "title" t
    | posedge s.saved => after 1500 .settled
    | while true      => (fetch (.get s!"/api/items/{p.id}") .loaded).as (toString p.id)
    | unmount         => storageSet "lastClosed" (toString p.id)
  ```

  Host functions are plain JS ([`web/shief-std.js`](web/shief-std.js)); an app adds its own
  through `mount`'s `fns`.
- **Elements:** `use:d={v}` runs directive `d` on its element: started once the element is in the
  page, updated when `v` changes, stopped when it goes (`use:focus`, `use:measure`, or an editor or
  map of your own, through `mount`'s `uses`). A directive answers by sending its element events,
  which `on:` handles with the data in `ev.detail`, routed to the right row like any other event.
- **Event data:** read by name while the handler runs, and only what is read crosses over (a click
  that reads nothing costs no layout): `ev.value`, `ev.checked`, `ev.key`, `ev.x`/`ev.y`, `ev.dataId`,
  `ev.detail`, `ev.files` (then `readText`), `ev.text`, `ev.scroll`, `ev.selection`, … are readers of
  the host's `reads` ([`web/shief-std.js`](web/shief-std.js)); an app adds its own through `mount`'s `reads`
  and reads it with `ev.read "name"`. Modifiers are `stop`, `prevent` and, on a key event, the one key
  that fires it (`on:keydown.enter`).

### usage

Needs the Lean toolchain, `zig` and Node ≥ 20.

```bash
lake build && lake exe shief-wasm
```

```bash
lake exe shief-dev
```

```bash
node web/test_all.mjs
```

```bash
node web/bench.mjs
```

`bench.mjs [runs] [--filter text] [--steps] [--json out.json] [--compare base.json]` runs five
workloads on the mock DOM: the js-framework-benchmark table (its operations listed one by one), a grid of
lists in lists with `<Show>`, `<Match>` and `<Mount view>` in every cell, a tree of components that read
contexts, an interaction stream (clicks through list → component → list → row, and a whiteboard drag),
and effects (subscriptions started and stopped, bursts of host replies). It reports each one's median and
min time, ops and flushes, and the bundle sizes; `--compare` flags any increase in ops or flushes. On the
mock DOM most of the table's time is the mock, so read its `in wasm` column and its ops. What each step takes
is pinned in `web/bench-counts.json` (creating 1,000 rows is 1,000 ops in one flush, swapping two is 2): a
run that differs fails, and `--pin` keeps the new counts.

The same workloads and tests run in a real browser: the scenarios are in `web/bench-scenarios.mjs` and the
cases in `web/test-cases.mjs`, and `web/harness.mjs` says how each environment makes a DOM, sends events and
reads files and text (the Node scripts use the mock, the pages the browser's DOM). Serve the repo with
`node web/vs-solid/serve.mjs` and open <http://localhost:8124/web/bench.html> (in the console:
`await benchAll(16)`, then `benchText()`: per step, the median script time, the time with the layout it
causes, the time in the WASM, ops and flushes, and whether the counts equal `bench-counts.json`) or
<http://localhost:8124/web/test.html> (`await testAll()`, then `testText()`). `bench.html?fw=solid1` runs the
grid, tree, effects and row-click workloads on a Solid 1 version of the Stress app
(`web/vs-solid/solid1/stress.jsx`, built by `node web/vs-solid/build.mjs`), with the same DOM.

`web/vs-solid/` runs the same table in a real browser against Solid 1 and Solid 2: `npm install` in
`solid1/` and `solid2/`, `node web/vs-solid/build.mjs`, `node web/vs-solid/serve.mjs`, then open
`/web/vs-solid/?fw=shief` (or `solid1`, `solid2`) and run `await bench()` in the console; `await profile()`
says where the time of creating and clearing rows goes, by function.

`shief-wasm` builds every app in `Examples/` into `dist/`. `shief-dev` serves the repo at
<http://127.0.0.1:8000/> with rebuild-on-save and a playground. A page mounts an app with
`mount(wasmUrl, element, options)` from [`web/shief-host.js`](web/shief-host.js).

### layout

- [`Shief/App.lean`](Shief/App.lean): views, lists, components, the app loop and host calls
- [`Shief/Context.lean`](Shief/Context.lean), [`Shief/Table.lean`](Shief/Table.lean): contexts, and the
  maps and z-sets read through them by key, built on the core
- [`Shief/Html.lean`](Shief/Html.lean), [`Shief/On.lean`](Shief/On.lean): the `html!` and `on!`
  macros (compile time only)
- [`Shief/Std.lean`](Shief/Std.lean), [`Shief/Perf.lean`](Shief/Perf.lean): host calls, a perf overlay
- [`Examples/`](Examples/): the apps, from the js-framework-benchmark to a whiteboard
- [`docs/archive/`](docs/archive/): design notes from the earlier, compiled framework
