import Shief.Html

/-! The js-framework-benchmark app. -/

namespace Examples.Bench
open Shief Shief.Runtime

def adjectives : Array String :=
  #["pretty", "large", "big", "small", "tall", "short", "long", "handsome", "plain",
    "quaint", "clean", "elegant", "easy", "angry", "crazy", "helpful", "mushy", "odd",
    "unsightly", "adorable", "important", "inexpensive", "cheap", "expensive", "fancy"]
def colours : Array String :=
  #["red", "yellow", "blue", "green", "pink", "brown", "purple", "brown", "white",
    "black", "orange"]
def nouns : Array String :=
  #["table", "chair", "house", "bbq", "desk", "car", "pony", "cookie", "sandwich",
    "burger", "pizza", "mouse", "keyboard"]

@[inline] def nextRand (seed : UInt32) : UInt32 :=
  let x := seed ^^^ (seed <<< 13)
  let x := x ^^^ (x >>> 17)
  x ^^^ (x <<< 5)

structure Row where
  id    : UInt32
  label : String
  deriving Inhabited

structure Model where
  rows     : Array Row := #[]
  selected : UInt32 := 0
  nextId   : UInt32 := 1
  rng      : UInt32 := 0x1234_5678
  deriving Inhabited

inductive Msg where
  | run (n : Nat) | add | update | clear | swap | select (id : UInt32) | remove (id : UInt32)

def append (m : Model) (n : Nat) : Model := Id.run do
  let mut rows := m.rows
  let mut id := m.nextId
  let mut r := m.rng
  for _ in [:n] do
    let s1 := nextRand r
    let s2 := nextRand s1
    let s3 := nextRand s2
    let label := s!"{adjectives[(s1 % 25).toNat]!} {colours[(s2 % 11).toNat]!} {nouns[(s3 % 13).toNat]!}"
    rows := rows.push { id, label }
    id := id + 1
    r := s3
  return { m with rows, nextId := id, rng := r }

def update : Msg → Model → Model
  | .run n, m => append { m with rows := #[] } n
  | .add, m => append m 1000
  | .update, m => Id.run do
    let mut rows := m.rows
    for i in [0:rows.size:10] do
      rows := rows.modify i fun r => { r with label := r.label ++ " !!!" }
    return { m with rows }
  | .clear, m => { m with rows := #[] }
  | .swap, m =>
    if m.rows.size > 998 then
      let a := m.rows[1]!
      let b := m.rows[998]!
      { m with rows := (m.rows.set! 1 b).set! 998 a }
    else m
  | .select id, m => { m with selected := id }
  | .remove id, m => { m with rows := m.rows.filter (·.id != id) }

def view : View Model Msg := html! s =>
  <div class="container">
    <div class="jumbotron">
      <div class="row">
        <div class="col-md-6"><h1>"Shief (Lean 4 → WASM)"</h1></div>
        <div class="col-md-6">
          <div class="row">
            <div class="col-sm-6 smallpad">
              <button id="run" class="btn btn-primary btn-block" type="button" on:click={.run 1000}>"Create 1,000 rows"</button>
            </div>
            <div class="col-sm-6 smallpad">
              <button id="runlots" class="btn btn-primary btn-block" type="button" on:click={.run 10000}>"Create 10,000 rows"</button>
            </div>
            <div class="col-sm-6 smallpad">
              <button id="add" class="btn btn-primary btn-block" type="button" on:click={.add}>"Append 1,000 rows"</button>
            </div>
            <div class="col-sm-6 smallpad">
              <button id="update" class="btn btn-primary btn-block" type="button" on:click={.update}>"Update every 10th row"</button>
            </div>
            <div class="col-sm-6 smallpad">
              <button id="clear" class="btn btn-primary btn-block" type="button" on:click={.clear}>"Clear"</button>
            </div>
            <div class="col-sm-6 smallpad">
              <button id="swaprows" class="btn btn-primary btn-block" type="button" on:click={.swap}>"Swap Rows"</button>
            </div>
          </div>
        </div>
      </div>
    </div>
    <table class="table table-hover table-striped test-data">
      <tbody id="tbody">
        <For each={s.rows} key={r.id} as=r>
          <tr class={if r.id == s.selected then "danger" else ""}>
            <td class="col-md-1">{r.id}</td>
            <td class="col-md-4"><a on:click={.select r.id}>{r.label}</a></td>
            <td class="col-md-1"><a on:click={.remove r.id}><span class="glyphicon glyphicon-remove" aria-hidden="true"></span></a></td>
            <td class="col-md-6"></td>
          </tr>
        </For>
      </tbody>
    </table>
  </div>

initialize App.run { init := fun _ => {}, update, view : App Model Msg }

end Examples.Bench
