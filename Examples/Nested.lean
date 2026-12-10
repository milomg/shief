import Examples.Widgets.Card

namespace Examples.Nested

open Shief.Runtime
open Examples.Widgets

structure Task where
  id    : UInt32
  title : String
  done  : Bool
  deriving BEq, Inhabited, Shief.Store

structure Column where
  id    : UInt32
  name  : String
  tasks : Array Task
  deriving BEq, Inhabited, Shief.Store

structure Entry where
  msg : String
  deriving BEq, Inhabited, Shief.Store

namespace NestedApp

shief_model where
  table  columns : Column
  signal nextId  : UInt32 := 1
  signal clicks  : UInt32 := 0
  signal log     : Array Entry := #[]
  memo   hasLog  : Bool := !log.isEmpty

def note (m : String) : ActionM Unit :=
  log.modify (·.push { msg := m })

def addColumn : ActionM Unit := do
  let id ← nextId.get
  nextId.set (id + 1)
  columns.push { id, name := s!"Column {id}", tasks := #[] }
  clicks.modify (· + 1)
  note s!"added column {id}"

def addTask (cs : SlotId) : ActionM Unit := do
  let id ← nextId.get
  nextId.set (id + 1)
  columns.modify_tasks cs (·.push { id, title := s!"Task {id}", done := false })
  note s!"added task {id}"

def toggleTask (cs : SlotId) (tid : UInt32) : ActionM Unit := do
  columns.modify_tasks cs (·.map fun t => if t.id == tid then { t with done := !t.done } else t)
  note s!"toggled task {tid}"

def removeTask (cs : SlotId) (tid : UInt32) (title : String) (ts : SlotId) : ActionM Unit := do
  columns.modify_tasks cs (·.filter (·.id != tid))
  note s!"removed {title} (slot {ts.raw})"

def renameColumn (cs : SlotId) (cid : UInt32) : ActionM Unit :=
  columns.set_name cs s!"Column {cid}!"

def reverseTasks (cs : SlotId) : ActionM Unit :=
  columns.modify_tasks cs (·.reverse)

def clearLog : ActionM Unit :=
  log.set #[]

shief_app manifest:="dist/nested-manifest.js" where
  on mount := do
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

end NestedApp

end Examples.Nested
