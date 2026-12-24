import Shief.Html
import Shief.Std

namespace TestApps.Patches
open Shief

structure Item where
  id   : Nat
  name : String
  alt  : Bool := false
  deriving BEq, Inhabited

structure Model where
  name : String := "list"
  sel  : Nat := 10
  xs   : Array Item := #[⟨1, "a", false⟩, ⟨2, "b", false⟩, ⟨3, "c", false⟩, ⟨4, "d", false⟩]
  cls  : String := "a"
  done : Bool := true
  page : Array Nat := #[1, 2]
  hits : String := ""
  deriving Inhabited

inductive Msg where
  | flip | rotate | swap (a b : Nat) | cls | rename | turn | hit (n : Nat)

def update : Msg → Model → Model
  | .flip, s => { s with xs := s.xs.map fun x => { x with alt := !x.alt } }
  | .rotate, s => { s with xs := s.xs.extract 1 s.xs.size ++ s.xs.extract 0 1 }
  | .swap a b, s => { s with xs := s.xs.swapIfInBounds a b }
  | .cls, s => { s with cls := s.cls ++ "b" }
  | .rename, s => { s with name := s.name ++ "!", sel := s.sel + 1 }
  | .turn, s => { s with page := s.page.map (· + 2) }
  | .hit n, s => { s with hits := s.hits ++ toString n }

def face (_ : Unit) : Spec Item Msg (Switch Item Msg Bool (Tpl Item Msg) (Inst Item Msg)) :=
  switchRooted (·.alt) (·.toNat) #[Tpl.lazy fun _ => html! r => <b>{r.name}</b>, Tpl.lazy fun _ => html! r => <i>{r.name}</i>] Tpl.blank

def shadowed : View Model Msg := html! s =>
  <p id="same-name"><For each={s.xs} as=s><b>{s.name}</b></For></p>

def view : View Model Msg := html! s =>
  <main>
    <button id="flip" type="button" on:click={.flip}>"Flip"</button>
    <button id="rotate" type="button" on:click={.rotate}>"Rotate"</button>
    <button id="near" type="button" on:click={.swap 1 2}>"Near"</button>
    <button id="far" type="button" on:click={.swap 0 3}>"Far"</button>
    <button id="cls" type="button" on:click={.cls}>"Class"</button>
    <button id="rename" type="button" on:click={.rename}>"Rename"</button>
    <Mount view={shadowed} state={s}/>
    <p id="binder"><For each={s.xs} as=r><b>{String.join ([r].map fun s => s.name)}</b></For></p>
    <p id="case"><For each={s.xs} as=r><b><Match on={some r.id}><Case pat={some x}>{toString (s.sel + x)}</Case><Case pat={none}>"none"</Case></Match></b></For></p>
    <p id="faces"><For each={s.xs} key={r.id} as=r><Match on={r.id % 2}><Case pat={0}><Mount spec={face ()} state={r}/></Case><Case pat={1}><Mount spec={face ()} state={r}/></Case></Match></For></p>
    <p id="keyed"><For each={s.xs} key={r.id} as=r><b>{r.name}</b></For></p>
    <div id="page"><For each={s.page} key={n} as=n><p on:click={.hit n}><button type="button" on:click={.turn}>{n}</button></p></For></div>
    <p id="hits">{s.hits}</p>
    <p id="first" class={s.cls} class:done={s.done}>"x"</p>
    <p id="last" class:done={s.done} class={s.cls}>"x"</p>
  </main>

initialize App.run { init := {}, update, view : App Model Msg }

end TestApps.Patches
