import Examples.Widgets.DataList

namespace Examples.Catalog

open Examples.Widgets

structure Task where
  id    : UInt32
  title : String
  done  : Bool
  deriving BEq, Inhabited, Shief.Store

structure Person where
  id   : UInt32
  name : String
  deriving BEq, Inhabited, Shief.Store

structure Group where
  id      : UInt32
  name    : String
  members : Array Person
  deriving BEq, Inhabited, Shief.Store

namespace CatalogApp

shief_model where
  signal tasks  : Array Task := #[{ id := 1, title := "Write", done := false }, { id := 2, title := "Ship", done := true }]
  signal people : Array Person := #[{ id := 1, name := "Ada" }, { id := 2, name := "Lin" }]
  signal groups : Array Group := #[
    { id := 1, name := "A", members := #[{ id := 1, name := "Ada" }] },
    { id := 2, name := "B", members := #[{ id := 2, name := "Lin" }, { id := 3, name := "Max" }] }]
  signal mark   : String := "-"
  signal last   : String := ""
  signal nextId : UInt32 := 3

def toggle (id : UInt32) : ActionM Unit :=
  tasks.modify (·.map fun t => if t.id == id then { t with done := !t.done } else t)

def greet (n : String) : ActionM Unit := last.set s!"hi {n}"
def chose (id : UInt32) : ActionM Unit := last.set s!"chose {id}"

def add : ActionM Unit := do
  let id ← nextId.get
  nextId.set (id + 1)
  tasks.modify (·.push { id, title := s!"Task {id}", done := false })

def clearTasks : ActionM Unit := tasks.set #[]
def pickMember (gid pid : UInt32) : ActionM Unit := last.set s!"group {gid} member {pid}"
def setMark : ActionM Unit := mark.set "*"

shief_app manifest:="dist/catalog-manifest.js" {
  <main id="catalog">
    <p id="last">{last}</p>
    <button id="add" type="button" on:click={add}>"Add"</button>
    <button id="clear" type="button" on:click={clearTasks}>"Clear"</button>
    <button id="mark" type="button" on:click={setMark}>"Mark"</button>
    <div id="tasks">
      <DataList items={tasks} emptyText={"No tasks"}>
        <Fill name="item">
          <span class="task" class:done={x.done}>{mark ++ " " ++ x.title}</span>
          <button class="toggle" type="button" on:click={toggle x.id}>"toggle"</button>
        </Fill>
      </DataList>
    </div>
    <div id="people">
      <DataList items={people} emptyText={"Nobody"}>
        <Fill name="item"><b class="person" on:click={greet x.name}>{x.name}</b></Fill>
      </DataList>
    </div>
    <div id="groups">
      <For each={groups} key={g.id} as=(g, gs)>
        <div class="group">
          <DataList items={g.members} emptyText={"empty"}>
            <Fill name="item"><span class="member" on:click={pickMember g.id x.id}>{g.name ++ mark ++ x.name}</span></Fill>
          </DataList>
        </div>
      </For>
    </div>
    <div id="each"><Each items={people}><em class="e">{x.name}</em></Each></div>
    <div id="chips1"><Chips items={people} on:chosen={chose} /></div>
    <div id="chips2"><Chips items={people} on:chosen={chose} /></div>
  </main>
}

end CatalogApp

end Examples.Catalog
