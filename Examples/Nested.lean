import Examples.Widgets
import Examples.Editable

/-! Components that take views. A board: lists in lists, inside components that take views as slots, and a
component with state of its own in every row of the inner lists. Below it, generic lists (`dataList`,
`each`, `chips`) whose rows are views passed in, reading the row and the app's state. -/

namespace Examples.Nested
open Shief Examples Examples.Widgets

structure Task where
  id    : UInt32
  title : String
  done  : Bool
  deriving BEq, Inhabited

structure Column where
  id     : UInt32
  name   : String
  tasks  : Array Task
  folded : Bool := false
  deriving BEq, Inhabited

structure Person where
  id   : UInt32
  name : String
  deriving BEq, Inhabited

structure Group where
  id      : UInt32
  name    : String
  members : Array Person
  deriving BEq, Inhabited

structure Model where
  -- The board
  columns   : Array Column := #[{ id := 1, name := "Todo", tasks := #[
    { id := 2, title := "Write docs", done := false }, { id := 3, title := "Ship", done := true }] }]
  nextId    : UInt32 := 4
  clicks    : UInt32 := 0
  log       : Array String := #[]
  panelOpen : Bool := true
  -- The generic lists
  backlog   : Array Task := #[{ id := 1, title := "Write", done := false }, { id := 2, title := "Ship", done := true }]
  backlogId : UInt32 := 3
  people    : Array Person := #[{ id := 1, name := "Ada" }, { id := 2, name := "Lin" }]
  groups    : Array Group := #[
    { id := 1, name := "A", members := #[{ id := 1, name := "Ada" }] },
    { id := 2, name := "B", members := #[{ id := 2, name := "Lin" }, { id := 3, name := "Max" }] }]
  /-- A prefix that the rows of the backlog and of the groups read from the app's state. -/
  mark      : String := "-"
  /-- What was last picked in the lists. -/
  last      : String := ""
  deriving Inhabited

inductive Msg where
  | addColumn | addTask (c : UInt32) | toggleTask (c t : UInt32) | removeTask (c t : UInt32) (title : String)
  | rename (c : UInt32) | reverse (c : UInt32) | fold (c : UInt32) | foldPanel | clearLog
  | retitle (c t : UInt32) (title : String)
  | toggleBacklog (id : UInt32) | addBacklog | clearBacklog | setMark | greet (n : String) | chose (id : UInt32)
  | pick (g p : UInt32)

def Model.column (s : Model) (c : UInt32) (f : Column → Column) : Model :=
  { s with columns := s.columns.map fun col => if col.id == c then f col else col }

def Model.note (s : Model) (m : String) : Model := { s with log := s.log.push m }

def update : Msg → Model → Model
  | .addColumn, s =>
    let id := s.nextId
    { s with columns := s.columns.push { id, name := s!"Column {id}", tasks := #[] }, nextId := id + 1, clicks := s.clicks + 1 }
      |>.note s!"added column {id}"
  | .addTask c, s =>
    let id := s.nextId
    ({ s with nextId := id + 1 }.column c fun col => { col with tasks := col.tasks.push { id, title := s!"Task {id}", done := false } })
      |>.note s!"added task {id}"
  | .toggleTask c t, s =>
    (s.column c fun col => { col with tasks := col.tasks.map fun x => if x.id == t then { x with done := !x.done } else x })
      |>.note s!"toggled task {t}"
  | .removeTask c t title, s => (s.column c fun col => { col with tasks := col.tasks.filter (·.id != t) }).note s!"removed {title} (id {t})"
  | .rename c, s => s.column c fun col => { col with name := s!"Column {c}!" }
  | .reverse c, s => s.column c fun col => { col with tasks := col.tasks.reverse }
  | .fold c, s => s.column c fun col => { col with folded := !col.folded }
  | .foldPanel, s => { s with panelOpen := !s.panelOpen }
  | .clearLog, s => { s with log := #[] }
  | .retitle c t title, s =>
    (s.column c fun col => { col with tasks := col.tasks.map fun x => if x.id == t then { x with title } else x })
      |>.note s!"retitled task {t}"
  | .toggleBacklog id, s => { s with backlog := s.backlog.map fun t => if t.id == id then { t with done := !t.done } else t }
  | .addBacklog, s =>
    { s with backlog := s.backlog.push { id := s.backlogId, title := s!"Task {s.backlogId}", done := false }, backlogId := s.backlogId + 1 }
  | .clearBacklog, s => { s with backlog := #[] }
  | .setMark, s => { s with mark := "*" }
  | .greet n, s => { s with last := s!"hi {n}" }
  | .chose id, s => { s with last := s!"chose {id}" }
  | .pick g p, s => { s with last := s!"group {g} member {p}" }

/-- A task's title editor, given the column's id and the task. -/
def editTitle : Component (UInt32 × Task) Editable.Model Editable.Msg Msg :=
  Editable.component (·.2.title) fun (c, t) title => .retitle c t.id title

def tools : View Model Msg := html! _ => <button id="add-col" type="button" on:click={.addColumn}>"+ column"</button>
def clicks : View Model Msg := html! s => <span id="clicks">{s.clicks}</span>

def actions : View Column Msg := html! c =>
  <span>
    <button class="add-task" type="button" on:click={.addTask c.id}>"+"</button>
    <button class="rename" type="button" on:click={.rename c.id}>"✎"</button>
    <button class="reverse" type="button" on:click={.reverse c.id}>"⇅"</button>
  </span>

def tasks : View Column Msg := html! c =>
  <ul class="tasks">
    <For each={c.tasks} key={t.id} as=t>
      <li class:done={t.done}>
        <span class="title" on:click={.toggleTask c.id t.id}>{t.title}</span>
        <Show when={t.done}><span class="check">"✓"</span></Show>
        <Mount component={editTitle} props={(c.id, t)}/>
        <button class="rm" type="button" on:click={.removeTask c.id t.id t.title}>"×"</button>
      </li>
    </For>
  </ul>

def column : View Column Msg := card (·.name) (!·.folded) (.fold ·.id) actions tasks

/-- A backlog task, with the mark. -/
def backlogItem : View (Task × String) Msg := html! p =>
  <span>
    <span class="task" class:done={p.1.done}>{p.2 ++ " " ++ p.1.title}</span>
    <button class="toggle" type="button" on:click={.toggleBacklog p.1.id}>"toggle"</button>
  </span>

def personItem : View (Person × Unit) Msg := html! p =>
  <b class="person" on:click={.greet p.1.name}>{p.1.name}</b>

/-- A member, with its group's name and id and the mark. -/
def memberItem : View (Person × String × UInt32 × String) Msg := html! p =>
  <span class="member" on:click={.pick p.2.2.1 p.1.id}>{p.2.1 ++ p.2.2.2 ++ p.1.name}</span>

def lists : View Model Msg := html! s =>
  <section id="lists">
    <p id="last">{s.last}</p>
    <button id="add" type="button" on:click={.addBacklog}>"Add"</button>
    <button id="clear" type="button" on:click={.clearBacklog}>"Clear"</button>
    <button id="mark" type="button" on:click={.setMark}>"Mark"</button>
    <div id="backlog">
      <Mount view={dataList (·.backlog) (·.id) (fun s _ => s.mark) (fun _ => "No tasks") backlogItem}/>
    </div>
    <div id="people">
      <Mount view={dataList (·.people) (·.id) (fun _ _ => ()) (fun _ => "Nobody") personItem}/>
    </div>
    <div id="groups">
      <For each={s.groups} key={g.id} as=g>
        <div class="group">
          <Mount view={dataList (·.1.members) (·.id) (fun (g, m) _ => (g.name, g.id, m)) (fun _ => "empty") memberItem}
            state={(g, s.mark)}/>
        </div>
      </For>
    </div>
    <div id="each"><Mount view={each (·.people) (·.id) (html! p => <em class="e">{p.name}</em>)}/></div>
    <div id="chips1"><Mount view={chips (·.people) (·.id) (·.name) Msg.chose}/></div>
    <div id="chips2"><Mount view={chips (·.people) (·.id) (·.name) Msg.chose}/></div>
  </section>

def view : View Model Msg := html! s =>
  <main id="nested">
    <Mount view={panel (fun _ => "Board") (·.panelOpen) (fun _ => .foldPanel) tools clicks}/>
    <div id="board">
      <For each={s.columns} key={c.id} as=c>
        <Mount view={column} state={c}/>
      </For>
    </div>
    <Show when={!s.log.isEmpty}>
      <div id="log">
        <button id="clear-log" type="button" on:click={.clearLog}>"clear"</button>
        <ol>
          <For each={s.log} as=e><li>{e}</li></For>
        </ol>
      </div>
    </Show>
    <Mount view={lists}/>
  </main>

initialize App.run { init := fun _ => {}, update, view : App Model Msg }

end Examples.Nested
