import Shief.App

namespace Shief
open Shief.Runtime

structure Call (μ : Type) where
  fn    : String
  args  : Array Arg := #[]
  reply : Option (Ev → Option μ) := none
  key   : String := ""

def Call.as {μ : Type} (c : Call μ) (key : String) : Call μ := { c with key }

structure Out (ν : Type) where
  once : Array (Nat × (Ev → Option ν)) := #[]
  kept : Array (Nat × Call ν) := #[]

@[noinline] private def call {ν : Type} (base : Nat) (c : Call ν) (flags : UInt32) : BaseIO Nat := do
  let id ← nextCall.modifyGet fun n => (n, n + 1)
  wireOp 9; wireU32 id.toUInt32; wireU32 base.toUInt32; wireU32 flags; wireStr c.fn; Value.write c.args
  return id

private partial def cancel {α : Type} (xs : @& Array (Nat × α)) (i : Nat) : BaseIO Unit := do
  if let some (id, _) := xs[i]? then wireOp 10; wireU32 id.toUInt32; cancel xs (i + 1)

@[noinline] def settle {ν : Type} (out : IO.Ref (Out ν)) (base : Nat) (calls : Array (Call ν)) (gone : Bool) :
    BaseIO Unit := do
  if calls.isEmpty then
    let o ← out.get
    if o.kept.isEmpty && (!gone || o.once.isEmpty) then return
  modifyRef out fun o => do
    let mut once := #[]
    for c in calls do
      if c.key.isEmpty then
        match c.reply, gone with
        | some r, false => once := once.push (← call base c 3, r)
        | _, _ => discard <| call base c 1
    if gone then
      cancel o.once 0
      cancel o.kept 0
      return {}
    let mut kept ← o.kept.filterM fun (id, k) => do
      if calls.any (·.key == k.key) then return true
      wireOp 10; wireU32 id.toUInt32
      return false
    for c in calls do
      unless c.key.isEmpty || kept.any (·.2.key == c.key) do
        kept := kept.push (← call base c (if c.reply.isSome then 2 else 0), c)
    return { once := if once.isEmpty then o.once else once.reverse ++ o.once, kept }

private partial def indexOf {α : Type} (xs : @& Array (Nat × α)) (id : Nat) : Nat → Option Nat
  | 0 => none
  | i + 1 => match xs[i]? with | some (j, _) => if j == id then some i else indexOf xs id i | none => none

@[noinline] def answer {ν : Type} (out : IO.Ref (Out ν)) (id : Nat) (ev : Ev) : BaseIO (Option ν) := do
  let o ← out.get
  if let some i := indexOf o.once id o.once.size then
    let r := o.once[i]?
    out.modify fun o => { o with once := (o.once.swapIfInBounds i (o.once.size - 1)).pop }
    return match r with | some (_, r) => r ev | none => none
  match indexOf o.kept id o.kept.size >>= (o.kept[·]?) with
  | some (_, c) => return match c.reply with | some r => r ev | none => none
  | none => return none

namespace On

@[noinline] def calls {χ ν : Type} (f : Option ν → Option χ → Option χ → Array (Call ν)) : Wire χ ν :=
  .one fun _ _ (x, hs) => do
    let out ← IO.mkRef ({} : Out ν)
    return (x, hs.push (.effect (fun base m o n => settle out base (f m o n) n.isNone) (answer out)))

section
variable {χ α μ : Type}

@[inline] def changed [BEq α] (o n : Option χ) (f : χ → α) : Bool :=
  match o, n with
  | some o, some n => f o != f n
  | _, _ => false

@[noinline] def append (acc calls : Array (Call μ)) : Array (Call μ) := if acc.isEmpty then calls else acc ++ calls

/-- Arms other than `while` start each call once. A key keeps a call only while every update
emits it again, which only a `while` arm does, so these arms drop it. -/
@[noinline] def add (acc : Array (Call μ)) (c : Call μ) : Array (Call μ) :=
  acc.push (if c.key.isEmpty then c else { c with key := "" })

@[noinline] def addAll (acc calls : Array (Call μ)) : Array (Call μ) := calls.foldl add acc

@[noinline] def auto (tag : String) (c : Call μ) : Call μ := if c.key.isEmpty then { c with key := tag } else c

def autoAll (tag : String) (calls : Array (Call μ)) : Array (Call μ) :=
  calls.mapIdx fun i c => auto (tag.push (Char.ofNat (48 + i))) c

end
end On

end Shief

