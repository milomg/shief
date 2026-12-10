import Shief.Runtime.Types
import Shief.Runtime.OpBuf
import Shief.Collection
import Shief.Compiler

namespace Examples.Bench

open Shief.Runtime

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

@[inline] private def getWord (arr : @& Array String) (idx : UInt32) : String :=
  let i := idx.toNat
  if h : i < arr.size then arr[i] else ""

structure BenchRow where
  id    : UInt32
  label : String
  deriving BEq, Inhabited, Shief.Store

structure RngSeed where
  nextId : UInt32
  rng    : UInt32
  deriving Inhabited

@[inline] def mkBenchRow (seed : RngSeed) (_idx : UInt32) : RngSeed × BenchRow :=
  let s1 := nextRand seed.rng
  let s2 := nextRand s1
  let s3 := nextRand s2
  let adj := getWord adjectives (s1 % 25)
  let col := getWord colours (s2 % 11)
  let nn  := getWord nouns (s3 % 13)
  let label := join3WithSpace adj col nn
  ({ nextId := seed.nextId + 1, rng := s3 }, { id := seed.nextId, label })

namespace BenchmarkApp

shief_model where
  signal nextId   : UInt32 := 1
  signal rng      : UInt32 := 0x1234_5678
  signal selected : SlotId := SlotId.none
  table  rows     : BenchRow

def run1k : ActionM Unit := do
  let nid ← nextId.get
  let r ← rng.get
  rows.clear
  let s' ← rows.append 1000 ⟨nid, r⟩ mkBenchRow
  nextId.set s'.nextId
  rng.set s'.rng

def run10k : ActionM Unit := do
  let nid ← nextId.get
  let r ← rng.get
  rows.clear
  let s' ← rows.append 10000 ⟨nid, r⟩ mkBenchRow
  nextId.set s'.nextId
  rng.set s'.rng

def add1k : ActionM Unit := do
  let nid ← nextId.get
  let r ← rng.get
  let s' ← rows.append 1000 ⟨nid, r⟩ mkBenchRow
  nextId.set s'.nextId
  rng.set s'.rng

def updateEvery10th : ActionM Unit := do
  for p in [0:(← rows.size).toNat:10] do
    rows.modify_label (← rows.slotAt p.toUInt32) (· ++ " !!!")

def clearRows : ActionM Unit :=
  rows.clear

def swapRows : ActionM Unit := do
  if (← rows.size) > 998 then
    let a ← rows.slotAt 1
    let b ← rows.slotAt 998
    rows.move b 1
    rows.move a 998

def selectRow (slot : SlotId) : ActionM Unit :=
  selected.set slot

def removeRow (slot : SlotId) : ActionM Unit :=
  rows.remove slot

shief_app manifest:="dist/bench-manifest.js" {
  <div class="container">
    <div class="jumbotron">
      <div class="row">
        <div class="col-md-6">
          <h1>"Shief (Lean 4 → WASM)"</h1>
        </div>
        <div class="col-md-6">
          <div class="row">
            <div class="col-sm-6 smallpad">
              <button id="run" class="btn btn-primary btn-block" type="button" on:click={run1k}>"Create 1,000 rows"</button>
            </div>
            <div class="col-sm-6 smallpad">
              <button id="runlots" class="btn btn-primary btn-block" type="button" on:click={run10k}>"Create 10,000 rows"</button>
            </div>
            <div class="col-sm-6 smallpad">
              <button id="add" class="btn btn-primary btn-block" type="button" on:click={add1k}>"Append 1,000 rows"</button>
            </div>
            <div class="col-sm-6 smallpad">
              <button id="update" class="btn btn-primary btn-block" type="button" on:click={updateEvery10th}>"Update every 10th row"</button>
            </div>
            <div class="col-sm-6 smallpad">
              <button id="clear" class="btn btn-primary btn-block" type="button" on:click={clearRows}>"Clear"</button>
            </div>
            <div class="col-sm-6 smallpad">
              <button id="swaprows" class="btn btn-primary btn-block" type="button" on:click={swapRows}>"Swap Rows"</button>
            </div>
          </div>
        </div>
      </div>
    </div>
    <table class="table table-hover table-striped test-data">
      <tbody id="tbody">
        <For each={rows} as=(row, slot)>
          <tr class={if slot == selected then "danger" else ""}>
            <td class="col-md-1">{row.id}</td>
            <td class="col-md-4"><a on:click={selectRow slot}>{row.label}</a></td>
            <td class="col-md-1"><a on:click={removeRow slot}><span class="glyphicon glyphicon-remove" aria-hidden="true"></span></a></td>
            <td class="col-md-6"></td>
          </tr>
        </For>
      </tbody>
    </table>
  </div>
}

end BenchmarkApp

end Examples.Bench
