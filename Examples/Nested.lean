/-
  Examples.Nested — slots and nested lists.

  A board of columns, each a `Card` (a component that takes content) listing its tasks with
  a `<For>` over the column's `tasks` array, keyed by `id`. Handlers inside the inner list
  read the column's slot and the task's fields. A `Panel` passes the app's content on to a
  `Card`, and a log (an array signal) is shown by a `<For>` without a key inside a `<Show>`.
-/
import Examples.Widgets.Card

namespace Examples.Nested

open Shief.Runtime
open Examples.Widgets

shief_store Task where
  id    : UInt32
  title : String
  done  : Bool

shief_store Column where
  id    : UInt32
  name  : String
  tasks : Array Task

shief_store Entry where
  msg : String

shief_app NestedApp manifest:="dist/nested-manifest.js" where
  table  columns : Column
  signal nextId  : UInt32 := 1
  signal clicks  : UInt32 := 0
  signal log     : Array Entry := #[]
  memo   hasLog  : Bool := !log.isEmpty

  action note (m : String) := do
    log.modify (·.push { msg := m })

  action addColumn := do
    let id ← nextId.get
    nextId.set (id + 1)
    columns.push { id, name := s!"Column {id}", tasks := #[] }
    clicks.modify (· + 1)
    note s!"added column {id}"

  action addTask (cs : SlotId) := do
    let id ← nextId.get
    nextId.set (id + 1)
    columns.modify_tasks cs (·.push { id, title := s!"Task {id}", done := false })
    note s!"added task {id}"

  action toggleTask (cs : SlotId) (tid : UInt32) := do
    columns.modify_tasks cs (·.map fun t => if t.id == tid then { t with done := !t.done } else t)
    note s!"toggled task {tid}"

  -- Reads the task's title (a field of the inner row) and its slot in the inner list
  action removeTask (cs : SlotId) (tid : UInt32) (title : String) (ts : SlotId) := do
    columns.modify_tasks cs (·.filter (·.id != tid))
    note s!"removed {title} (slot {ts.raw})"

  -- Reads a field of the outer row
  action renameColumn (cs : SlotId) (cid : UInt32) := do
    columns.set_name cs s!"Column {cid}!"

  -- Moves a column's tasks in reverse order (keyed: instances move, none is remounted)
  action reverseTasks (cs : SlotId) := do
    columns.modify_tasks cs (·.reverse)

  action clearLog := do
    log.set #[]

  mount := do
    nextId.set 4
    let (a, t1, t2) : UInt32 × UInt32 × UInt32 := (1, 2, 3)
    columns.push { id := a, name := "Todo", tasks := #[
      { id := t1, title := "Write docs", done := false },
      { id := t2, title := "Ship", done := true }] }

  view {
    <main id="nested">
      <Panel heading="Board">
        <Fill name="tools"><button id="add-col" type="button" on:click={addColumn}>"+ column"</button></Fill>
        <span id="clicks">{clicks}</span>
      </Panel>
      <div id="board">
        <For each={columns} as=(col, cs)>
          <Card title={col.name}>
            <Fill name="actions">
              <button class="add-task" type="button" on:click={addTask cs}>"+"</button>
              <button class="rename" type="button" on:click={renameColumn cs col.id}>"✎"</button>
              <button class="reverse" type="button" on:click={reverseTasks cs}>"⇅"</button>
            </Fill>
            <ul class="tasks">
              <For each={col.tasks} key={t.id} as=(t, ts)>
                <li class:done={t.done}>
                  <span class="title" on:click={toggleTask cs t.id}>{t.title}</span>
                  <Show when={t.done}><span class="check">"✓"</span></Show>
                  <button class="rm" type="button" on:click={removeTask cs t.id t.title ts}>"×"</button>
                </li>
              </For>
            </ul>
          </Card>
        </For>
      </div>
      <Show when={hasLog}>
        <div id="log">
          <button id="clear-log" type="button" on:click={clearLog}>"clear"</button>
          <ol>
            <For each={log} as=(e, es)>
              <li>{e.msg}</li>
            </For>
          </ol>
        </div>
      </Show>
    </main>
  }

end Examples.Nested
