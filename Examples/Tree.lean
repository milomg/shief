/-
  Examples.Tree — components that render themselves, or each other.

  A file tree: each `TreeItem` shows a node and, while it is open, a `TreeItem` for each of
  the node's children. Every item reads and writes the `selected` context, and passes a
  child's `picked` event on to its own parent, so the app hears a pick at any depth.

  The same nodes twice more: `Folder` and `Entry` render each other (a `mutual` block; an
  `Entry` holds its `Folder` outside any `<For>`), and `Outline` renders itself inside the
  content it gives a `DataList`.
-/
import Examples.Widgets.DataList

namespace Examples.Tree

open Shief.Runtime

shief_store Node where
  id   : UInt32
  name : String
  kids : Array Node

shief_context selected : UInt32 := 0

shief_component TreeItem where
  prop id    : UInt32
  prop name  : String
  prop kids  : (Array Node)
  prop depth : UInt32
  context selected
  signal isOpen : Bool := true
  memo active : Bool := selected == id
  memo isLeaf : Bool := kids.isEmpty
  event picked : String

  action toggle := do isOpen.modify (!·)
  action pick := do
    selected.set (← id.get)
    picked.emit (← name.get)
  action pass (n : String) := picked.emit n

  view {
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

mutual
shief_component Folder where
  prop kids : (Array Node)
  event hit : String

  action pass (n : String) := hit.emit n

  view {
    <ul class="folder">
      <For each={kids} key={k.id} as=(k, ks)>
        <Entry name={k.name} kids={k.kids} on:hit={pass} />
      </For>
    </ul>
  }

shief_component Entry where
  prop name : String
  prop kids : (Array Node)
  signal hits : UInt32 := 0
  event hit : String

  action bump := do
    hits.modify (· + 1)
    hit.emit (← name.get)
  action pass (n : String) := hit.emit n

  view {
    <li class="entry">
      <button class="bump" type="button" on:click={bump}>{name ++ ":" ++ toString hits}</button>
      <Folder kids={kids} on:hit={pass} />
    </li>
  }
end

shief_component Outline where
  prop id   : UInt32
  prop name : String
  prop kids : (Array Node)
  context selected
  memo active : Bool := selected == id

  view {
    <div class="ol" class:active={active}>
      <span class="oname">{name}</span>
      <Examples.Widgets.DataList items={kids} emptyText={""}>
        <Fill name="item"><Outline id={x.id} name={x.name} kids={x.kids} /></Fill>
      </Examples.Widgets.DataList>
    </div>
  }

def sample : Array Node := #[
  { id := 1, name := "src", kids := #[
    { id := 2, name := "main.lean", kids := #[] },
    { id := 3, name := "util", kids := #[
      { id := 4, name := "a.lean", kids := #[] },
      { id := 5, name := "b.lean", kids := #[] }] }] },
  { id := 6, name := "README.md", kids := #[] }]

/-- Adds `n` to the children of node `under`, wherever it is. -/
partial def addUnder (under : UInt32) (n : Node) (ns : Array Node) : Array Node := ns.map fun m =>
  if m.id == under then { m with kids := m.kids.push n } else { m with kids := addUnder under n m.kids }

shief_app TreeApp manifest:="dist/tree-manifest.js" where
  signal roots  : Array Node := sample
  signal sel    : UInt32 := 0
  signal last   : String := ""
  signal nextId : UInt32 := 7
  signal hitBy  : String := ""
  provide selected := sel

  action onPick (n : String) := last.set n
  action onHit (n : String) := hitBy.set n

  -- Adds a file under `util` (id 3), three levels down
  action addFile := do
    let id ← nextId.get
    nextId.set (id + 1)
    roots.modify (addUnder 3 { id, name := s!"f{id}.lean", kids := #[] })

  action dropFirst := roots.modify (·.extract 1 1000)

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
      <p id="hit">{hitBy}</p>
      <div id="mutual"><Folder kids={roots} on:hit={onHit} /></div>
      <div id="outline"><Outline id={0} name={"top"} kids={roots} /></div>
    </main>
  }

end Examples.Tree
