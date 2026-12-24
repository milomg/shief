import Shief.Html
import Shief.Std

namespace TestApps.Limits
open Shief

inductive Nest where
  | mk (depth : Nat) (kids : Array Nest)
  deriving Inhabited

def Nest.depth : Nest → Nat | .mk d _ => d
def Nest.kids : Nest → Array Nest | .mk _ ks => ks

def nest : Nat → Nest
  | 0 => .mk 0 #[]
  | n + 1 => .mk (n + 1) #[nest n]

structure Model where
  rows : Array Nat := #[]
  tree : Array Nest := #[]
  hit  : String := ""
  json : String := ""
  ints : String := ""
  deriving Inhabited

inductive Msg where
  | fill (n : Nat) | clear | nest (n : Nat) | hit (depth : Nat) | json (s : String) | ints (s : String)

def recode (α : Type) [FromJson α] [ToJson α] (j : Json) : String :=
  match FromJson.fromJson? (α := α) j with | .ok a => (ToJson.toJson a).render | .error _ => "-"

def update : Msg → Model → Model
  | .fill n, s => { s with rows := Array.range n }
  | .clear, s => { s with rows := #[] }
  | .nest n, s => { s with tree := #[nest n] }
  | .hit d, s => { s with hit := toString d }
  | .ints t, s => { s with ints := match Json.parse t with
    | .ok j => s!"{recode (Array Nat) j} {recode (Array UInt32) j} {recode (Array Int32) j}"
    | .error e => e }
  | .json t, s => { s with json := match Json.parse t with | .ok j => j.render | .error e => e }

partial def nested (_ : Unit) : View Nest Msg := html! t =>
  <div>
    <button class="nest" type="button" on:click={.hit t.depth}>"hit"</button>
    <For each={t.kids} key={k.depth} as=k><Mount view={nested ()} state={k}/></For>
  </div>

def view : View Model Msg := html! s =>
  <main>
    <button id="fill" type="button" on:click={.fill 20000}>"Fill"</button>
    <button id="clear" type="button" on:click={.clear}>"Clear"</button>
    <input id="nest" type="text" on:input={.nest (ev.value.toNat?.getD 0)}/>
    <input id="json-in" type="text" on:input={.json ev.value}/>
    <input id="ints-in" type="text" on:input={.ints ev.value}/>
    <p id="hit">{s.hit}</p>
    <p id="json-out">{s.json}</p>
    <p id="ints-out">{s.ints}</p>
    <p id="reused">{toString ((s.json.replace "0" "zero").splitOn ",")}</p>
    <ul id="rows"><For each={s.rows} key={r} as=r><li use:mark={r}>{r}</li></For></ul>
    <div id="tree"><For each={s.tree} as=t><Mount view={nested ()} state={t}/></For></div>
  </main>

initialize App.run { init := {}, update, view : App Model Msg }

end TestApps.Limits
