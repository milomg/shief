import Examples.Widgets
import Shief.Table

namespace TestApps.Tree
open Shief Examples.Widgets

inductive Node where
  | mk (id : UInt32) (name : String) (kids : Array Node)
  deriving Inhabited

def Node.id : Node → UInt32 | .mk id _ _ => id
def Node.name : Node → String | .mk _ n _ => n
def Node.kids : Node → Array Node | .mk _ _ ks => ks

def sample : Array Node := #[
  .mk 1 "src" #[.mk 2 "main.lean" #[], .mk 3 "util" #[.mk 4 "a.lean" #[], .mk 5 "b.lean" #[]]],
  .mk 6 "README.md" #[]]

partial def addUnder (under : UInt32) (n : Node) (ns : Array Node) : Array Node := ns.map fun
  | .mk id name kids => if id == under then .mk id name (kids.push n) else .mk id name (addUnder under n kids)

structure Model where
  roots  : Array Node := sample
  sel    : UInt32 := 0
  marks  : ZSet UInt32 := ∅
  notes  : Map UInt32 String := ∅
  last   : String := ""
  nextId : UInt32 := 7
  pin    : Nat := 0
  deriving Inhabited

inductive Msg where
  | pick (id : UInt32) (name : String) | add | drop | pin | mark | touch | save

def update : Msg → Model → Model
  | .pick id n, s => { s with sel := id, last := n }
  | .add, s => { s with roots := addUnder 3 (.mk s.nextId s!"f{s.nextId}.lean" #[]) s.roots, nextId := s.nextId + 1 }
  | .drop, s => { s with roots := s.roots.extract 1 1000 }
  | .pin, s => { s with pin := s.pin + 1 }
  | .mark, s => { s with marks := s.marks.add s.sel (if s.marks.has s.sel then -1 else 1) }
  | .touch, s => { s with notes := s.notes.insert s.sel "M" }
  | .save, s => { s with notes := ∅ }

initialize selected : Context (ZSet UInt32) ← Context.new ∅

initialize notes : Context (Map UInt32 String) ← Context.new ∅

initialize level : Context UInt32 ← Context.new 0

inductive ItemMsg where
  | fold | out (m : Msg)

structure ItemState where
  isOpen : Bool := true
  sel    : Bool := false
  note   : String := ""
  depth  : UInt32 := 0
  deriving Inhabited

partial def item (_ : Unit) : Component Node ItemState ItemMsg Msg where
  init _ := {}
  on := selected.take (·.id) (fun on s => { s with sel := on }) ++
    notes.take (·.id) (fun n s => { s with note := n.getD "" }) ++
    level.read (fun v s => { s with depth := v }) ++ level.provide fun (_, s) => s.depth + 1
  update
    | .fold, _, s => { s with isOpen := !s.isOpen }
    | .out _, _, s => s
  emit
    | .out m, _, _ => some m
    | .fold, _, _ => none
  view := html! (node, s) =>
    <li class="node" class:active={s.sel} data-depth={toString s.depth}>
      <Show when={!node.kids.isEmpty}>
        <button class="fold" type="button" on:click={.fold}>{if s.isOpen then "−" else "+"}</button>
      </Show>
      <span class="name" on:click={.out (.pick node.id node.name)}>{node.name}</span>
      <em class="note">{s.note}</em>
      <Show when={s.isOpen && !node.kids.isEmpty}>
        <ul>
          <For each={node.kids} key={k.id} as=k>
            <Mount component={item ()} props={k} msg={ItemMsg.out}/>
          </For>
        </ul>
      </Show>
    </li>

partial def outline (_ : Unit) : View (Node × UInt32) Msg := html! p =>
  <div class="ol" class:active={p.2 == p.1.id}>
    <span class="oname">{p.1.name}</span>
    <Mount view={dataList (·.1.kids) (·.id) (fun p _ => p.2) (fun _ => "") (outline ())}/>
  </div>

def pinned : Component Node Bool Unit Msg where
  init _ := false
  on := selected.take (·.id) fun on _ => on
  view := html! (node, on) => <span id="pinned" class:active={on}>{node.name}</span>

def tally : Component Unit (ZSet UInt32) Unit Msg where
  init _ := ∅
  on := selected.read fun z _ => z
  view := html! (_, z) => <output id="tally">{toString (z.count 6).toInt}</output>

def view : View Model Msg := html! s =>
  <main id="tree">
    <p id="last">{s.last}</p>
    <p id="sel">{toString s.sel}</p>
    <button id="add" type="button" on:click={.add}>"Add"</button>
    <button id="drop" type="button" on:click={.drop}>"Drop"</button>
    <button id="pin" type="button" on:click={.pin}>"Pin"</button>
    <button id="mark" type="button" on:click={.mark}>"Mark"</button>
    <button id="touch" type="button" on:click={.touch}>"Touch"</button>
    <button id="save" type="button" on:click={.save}>"Save"</button>
    <Mount component={pinned} props={s.roots[s.pin % s.roots.size]?.getD default}/>
    <Mount component={tally} props={()}/>
    <ul class="tree">
      <For each={s.roots} key={r.id} as=r>
        <Mount component={item ()} props={r}/>
      </For>
    </ul>
    <div id="outline"><Mount view={outline ()} state={(Node.mk 0 "top" s.roots, s.sel)}/></div>
  </main>

initialize App.run {
  init := {}, update, view
  on := selected.provide (fun s => s.marks + .one s.sel) ++ notes.provide (·.notes) : App Model Msg }

end TestApps.Tree

