import Examples.Widgets.DataList

namespace Examples.Tree

open Shief.Runtime

structure Node where
  id   : UInt32
  name : String
  kids : Array Node
  deriving BEq, Inhabited, Shief.Store

def selected : Shief.Context UInt32 := ⟨0⟩

namespace TreeItem

shief_model where
  prop id    : UInt32
  prop name  : String
  prop kids  : Array Node
  prop depth : UInt32
  context mut selected
  signal isOpen : Bool := true
  memo active : Bool := selected == id
  memo isLeaf : Bool := kids.isEmpty
  event picked : String

def toggle : ActionM Unit := isOpen.modify (!·)

def pick : ActionM Unit := do
  selected.set (← id.get)
  picked.emit (← name.get)

def pass (n : String) : ActionM Unit := picked.emit n

shief_view {
  <li class="node" class:active={active} data-depth={toString depth}>
    <Show when={!isLeaf}>
      <button class="fold" type="button" on:click={toggle}>{if isOpen then "−" else "+"}</button>
    </Show>
    <span class="name" on:click={pick}>{name}</span>
    <Show when={isOpen && !isLeaf}>
      <ul>
        <For each={kids} key={k.id} as=(k, ks)>
          <TreeItem id={k.id} name={k.name} kids={k.kids} depth={depth + 1} on:picked={pass} />
        </For>
      </ul>
    </Show>
  </li>
}

end TreeItem

namespace Outline

shief_model where
  prop id   : UInt32
  prop name : String
  prop kids : Array Node
  context selected
  memo active : Bool := selected == id

shief_view {
  <div class="ol" class:active={active}>
    <span class="oname">{name}</span>
    <Examples.Widgets.DataList items={kids} emptyText={""}>
      <Fill name="item"><Outline id={x.id} name={x.name} kids={x.kids} /></Fill>
    </Examples.Widgets.DataList>
  </div>
}

end Outline

def sample : Array Node := #[
  { id := 1, name := "src", kids := #[
    { id := 2, name := "main.lean", kids := #[] },
    { id := 3, name := "util", kids := #[
      { id := 4, name := "a.lean", kids := #[] },
      { id := 5, name := "b.lean", kids := #[] }] }] },
  { id := 6, name := "README.md", kids := #[] }]

partial def addUnder (under : UInt32) (n : Node) (ns : Array Node) : Array Node := ns.map fun m =>
  if m.id == under then { m with kids := m.kids.push n } else { m with kids := addUnder under n m.kids }

namespace TreeApp

shief_model where
  signal roots  : Array Node := sample
  signal sel    : UInt32 := 0
  signal last   : String := ""
  signal nextId : UInt32 := 7

def onPick (n : String) : ActionM Unit := last.set n

def addFile : ActionM Unit := do
  let id ← nextId.get
  nextId.set (id + 1)
  roots.modify (addUnder 3 { id, name := s!"f{id}.lean", kids := #[] })

def dropFirst : ActionM Unit := roots.modify (·.extract 1 1000)

shief_app manifest:="dist/tree-manifest.js" where
  provide selected := sel
  view {
    <main id="tree">
      <p id="last">{last}</p>
      <p id="sel">{toString sel}</p>
      <button id="add" type="button" on:click={addFile}>"Add"</button>
      <button id="drop" type="button" on:click={dropFirst}>"Drop"</button>
      <ul class="tree">
        <For each={roots} key={r.id} as=(r, rs)>
          <TreeItem id={r.id} name={r.name} kids={r.kids} depth={0} on:picked={onPick} />
        </For>
      </ul>
      <div id="outline"><Outline id={0} name={"top"} kids={roots} /></div>
    </main>
  }

end TreeApp

end Examples.Tree
