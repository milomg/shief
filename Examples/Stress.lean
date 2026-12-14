import Shief.Html
import Shief.Std
import Shief.Table

/-! Workloads for `web/bench.mjs`, each with its own state and buttons:
- a grid: a keyed list of rows, each an unkeyed list of cells, each cell a `<Mount view>` with a `<Show>`
  and a `<Match>`;
- a tree of 1365 components that read two contexts and provide one;
- groups of rows, each group a component: a click on a row goes list → component → list → row;
- tickers that keep a timer each while they run, and a burst of calls that report straight back.
Nothing depends on time, so every run does the same work. -/

namespace Examples.Stress
open Shief

@[inline] def nextRand (seed : UInt32) : UInt32 :=
  let x := seed ^^^ (seed <<< 13)
  let x := x ^^^ (x >>> 17)
  x ^^^ (x <<< 5)

/-- `n` ids from `start`. -/
def ids (start : UInt32) (n : Nat) : Array UInt32 := (Array.range n).map (start + ·.toUInt32)

/-! ## Grid -/

structure Cell where
  v   : UInt32
  on  : Bool := false
  arm : UInt32 := 0
  deriving Inhabited

structure GRow where
  id    : UInt32
  rank  : UInt32
  cells : Array Cell
  deriving Inhabited

def width : Nat := 20

/-- `n` rows of `width` cells, ids from `start`; a row's rank is a hash of its id. -/
def rows (start : UInt32) (n : Nat) : Array GRow :=
  (ids start n).map fun id => { id, rank := nextRand id % 100000, cells := (ids (id * 100) width).map ({ v := · }) }

def mapCells (rs : Array GRow) (f : Array Cell → Array Cell) : Array GRow := rs.map fun r => { r with cells := f r.cells }

/-! ## Tree -/

inductive TNode where
  | mk (id : UInt32) (name : String) (kids : Array TNode)
  deriving Inhabited

def TNode.id : TNode → UInt32 | .mk id _ _ => id
def TNode.name : TNode → String | .mk _ n _ => n
def TNode.kids : TNode → Array TNode | .mk _ _ ks => ks

/-- A full tree, `fan` children a node, `depth` levels below the root; ids from `next` in preorder. -/
partial def grow (fan depth : Nat) (next : UInt32) : TNode × UInt32 :=
  if depth == 0 then (.mk next s!"leaf {next}" #[], next + 1) else
  let (kids, n) := (List.range fan).foldl (fun (ks, n) _ => let (k, n) := grow fan (depth - 1) n; (ks.push k, n)) (#[], next + 1)
  (.mk next s!"node {next}" kids, n)

/-- The last leaf renamed for generation `g`; only the nodes on its path are new. -/
partial def TNode.bumpLast (g : UInt32) : TNode → TNode
  | .mk id name kids =>
    if kids.isEmpty then .mk id s!"leaf {id} v{g}" #[]
    else .mk id name (kids.set! (kids.size - 1) (kids.back!.bumpLast g))

/-- The ids from the root down through each last child. -/
partial def TNode.lastPath : TNode → Array UInt32
  | .mk id _ kids => #[id] ++ (if kids.isEmpty then #[] else kids.back!.lastPath)

/-- The selected node's id, read by every node of the tree. -/
initialize picked : Context (ZSet UInt32) ← Context.new ∅
/-- How deep a node is: each node provides one more to those in it. -/
initialize depth : Context UInt32 ← Context.new 0

structure Tree where
  roots : Array TNode := #[]
  step  : Nat := 0
  gen   : UInt32 := 0
  epoch : UInt32 := 0
  deriving Inhabited

def Tree.sel (t : Tree) : UInt32 :=
  match t.roots[0]? with
  | some r => let p := r.lastPath; if t.step == 0 then 0 else p[(t.step - 1) % p.size]!
  | none => 0

/-- A tree node: reads whether it is selected and its depth into its state, provides its children's depth. -/
partial def tnode (_ : Unit) : Component TNode (Bool × UInt32) Unit Unit where
  init _ := (false, 0)
  update _ _ s := s
  on := picked.take (·.id) (fun on s => (on, s.2)) ++ depth.read (fun v s => (s.1, v)) ++ depth.provide fun (_, s) => s.2 + 1
  view := html! (node, s) =>
    <li class="tn" class:sel={s.1} data-id={node.id} data-depth={s.2}>
      <span>{node.name}</span>
      <ul><For each={node.kids} key={k.id} as=k><Mount component={tnode ()} props={k}/></For></ul>
    </li>

/-! ## Event route and host calls -/

/-- A group of rows and what the parent gives all groups; a click on any row counts here. -/
def group {μ : Type} : Component ((UInt32 × Array UInt32) × UInt32) UInt32 Unit μ where
  init _ := 0
  update _ _ n := n + 1
  view := html! ((g, gen), n) =>
    <div class="rg">
      <p class="hits">{n}</p><p class="gen">{gen}</p>
      <ul><For each={g.2} key={r} as=r><li><a class="hit" on:click={()}>{r}</a></li></For></ul>
    </div>

/-- Counts its timer's ticks; the timer runs while the parent says so. -/
def ticker {μ : Type} : Component (UInt32 × Bool) UInt32 Unit μ where
  init _ := 0
  update _ _ n := n + 1
  view := html! (_, n) => <span class="tk">{n}</span>
  on := on! ((_, running), _) =>
    | while running => every 1000 ()

/-! ## The app -/

structure Model where
  grid    : Array GRow := #[]
  tree    : Tree := {}
  groups  : Array (UInt32 × Array UInt32) := #[]
  gen     : UInt32 := 0
  tickers : Array UInt32 := #[]
  running : Bool := false
  got     : UInt32 := 0
  deriving Inhabited

inductive Msg where
  | gCreate | gUpdate | gFlip | gSort | gInsert | gRemoveOdd | gNarrow | gWiden | gClear
  | tCreate | tSelect | tLeaf | tRemount | tClear
  | dCreate | dGive | dClear
  | hCreate | hStart | hStop | hBurst | hGot | hClear
  deriving Inhabited

def updateGrid (g : Array GRow) : Msg → Array GRow
  | .gCreate => rows 1 100
  | .gUpdate => mapCells g (·.map fun c => { c with v := c.v + 1 })
  | .gFlip => mapCells g (·.map fun c => { c with on := !c.on, arm := (c.arm + 1) % 3 })
  | .gSort => g.qsort (·.rank < ·.rank)
  | .gInsert => g.extract 0 (g.size / 2) ++ rows 101 10 ++ g.extract (g.size / 2) g.size
  | .gRemoveOdd => (Array.range ((g.size + 1) / 2)).map (g[2 * ·]!)
  | .gNarrow => mapCells g (·.extract 0 (width / 2))
  | .gWiden => g.map fun r => { r with cells := r.cells ++ (ids (r.id * 100 + 10) (width / 2)).map ({ v := · }) }
  | .gClear => #[]
  | _ => g

def updateTree (t : Tree) : Msg → Tree
  | .tCreate => { t with roots := #[(grow 4 5 1).1], step := 0 }
  | .tSelect => { t with step := t.step + 1 }
  | .tLeaf => { t with roots := t.roots.map (·.bumpLast (t.gen + 1)), gen := t.gen + 1 }
  | .tRemount => { t with epoch := t.epoch + 1 }
  | .tClear => { t with roots := #[] }
  | _ => t

def update (m : Msg) (s : Model) : Model :=
  match m with
  | .dCreate => { s with groups := (ids 1 20).map fun g => (g, ids (g * 1000) 100) }
  | .dGive => { s with gen := s.gen + 1 }
  | .dClear => { s with groups := #[] }
  | .hCreate => { s with tickers := ids 1 500 }
  | .hStart => { s with running := true }
  | .hStop => { s with running := false }
  | .hBurst => s
  | .hGot => { s with got := s.got + 1 }
  | .hClear => { s with tickers := #[], running := false }
  | .tCreate | .tSelect | .tLeaf | .tRemount | .tClear => { s with tree := updateTree s.tree m }
  | _ => { s with grid := updateGrid s.grid m }

/-! ## Views -/

def cell : View Cell Msg := html! c =>
  <td class:on={c.on} data-v={c.v}>
    <Show when={c.on}><b>"on"</b></Show>
    <Match on={c.arm}>
      <Case pat={0}><i>{c.v}</i></Case>
      <Case pat={1}><u>{c.v}</u></Case>
      <Case pat={2}><em>{c.v}</em></Case>
    </Match>
  </td>

def gridView : View (Array GRow) Msg := html! g =>
  <table><tbody id="g">
    <For each={g} key={r.id} as=r>
      <tr data-rank={r.rank}><th>{r.id}</th><For each={r.cells} as=c><Mount view={cell} state={c}/></For></tr>
    </For>
  </tbody></table>

/-- Provides the selection to the tree; the root remounts when the epoch changes. -/
def treeHost : Component Tree Unit Unit Msg where
  init _ := ()
  update _ _ s := s
  on := picked.provide (.one ·.1.sel)
  view := html! (t, _) =>
    <ul id="t"><For each={t.roots} key={k.id} as=k><Mount component={tnode ()} key={t.epoch} props={k}/></For></ul>

def buttons : Array (String × Msg) :=
  #[("g-create", Msg.gCreate), ("g-update", .gUpdate), ("g-flip", .gFlip),
    ("g-sort", .gSort), ("g-insert", .gInsert), ("g-remove-odd", .gRemoveOdd), ("g-narrow", .gNarrow),
    ("g-widen", .gWiden), ("g-clear", .gClear), ("t-create", .tCreate), ("t-select", .tSelect),
    ("t-leaf", .tLeaf), ("t-remount", .tRemount), ("t-clear", .tClear), ("d-create", .dCreate),
    ("d-give", .dGive), ("d-clear", .dClear), ("h-create", .hCreate), ("h-start", .hStart),
    ("h-stop", .hStop), ("h-burst", .hBurst), ("h-clear", .hClear)]

def view : View Model Msg := html! s =>
  <main id="stress">
    <nav>
      <For each={buttons} key={b.1} as=b>
        <button id={b.1} type="button" on:click={b.2}>{b.1}</button>
      </For>
    </nav>
    <Mount view={gridView} state={s.grid}/>
    <Mount component={treeHost} props={s.tree}/>
    <div id="d"><For each={s.groups} key={g.1} as=g><Mount component={group} props={(g, s.gen)}/></For></div>
    <p id="h-got">{s.got}</p>
    <div id="h"><For each={s.tickers} key={i} as=i><Mount component={ticker} props={(i, s.running)}/></For></div>
  </main>

initialize App.run {
  init := fun _ => {}, update, view
  on := on! _ =>
    | msg .hBurst => Array.replicate 100 (send .hGot)
  : App Model Msg }

end Examples.Stress
