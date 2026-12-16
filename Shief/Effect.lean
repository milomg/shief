import Shief.App

namespace Shief
open Shief.Runtime

structure Call (μ : Type) where
  fn    : String
  args  : Array Arg := #[]
  reply : Option (Ev → Option μ) := none

private abbrev Pending (ν : Type) := IO.Ref (Array (Nat × (Ev → Option ν)))

@[noinline] private def emitCall {ν : Type} (base : Nat) (c : Call ν) (flags : UInt32) : BaseIO Nat := do
  let id ← if flags == 1 then pure 0 else nextCall.modifyGet fun n => (n, n + 1)
  wireOp 9; wireU32 id.toUInt32; wireU32 base.toUInt32; wireU32 flags; wireStr c.fn; Value.write c.args
  return id

@[inline] private def cancelId (id : Nat) : BaseIO Unit := do
  wireOp 10; wireU32 id.toUInt32

private partial def indexOf {α : Type} (xs : @& Array (Nat × α)) (id : Nat) (i : Nat := 0) : Option Nat :=
  if h : i < xs.size then
    if xs[i].1 == id then some i else indexOf xs id (i + 1)
  else none

@[nospecialize] private def fireOne {ν : Type} (pending : Pending ν) (base : Nat) (c : Call ν) : BaseIO Unit := do
  match c.reply with
  | some r =>
    let id ← emitCall base c 3
    pending.modify (·.push (id, r))
  | none => discard <| emitCall base c 1

@[nospecialize] private def answerPending {ν : Type} (pending : Pending ν) (id : Nat) (ev : Ev) : BaseIO (Option ν) := do
  let r? ← do
    let xs ← pending.get
    match indexOf xs id with
    | some i => pure (some (i, xs[i]?))
    | none => pure none
  let some (i, r) := r? | return none
  pending.modify fun xs => (xs.swapIfInBounds i (xs.size - 1)).pop
  return match r with | some (_, r) => r ev | none => none

@[nospecialize] private def cancelPending {ν : Type} (pending : Pending ν) : BaseIO Unit := do
  for (id, _) in ← pending.swap #[] do cancelId id

namespace Wire
variable {χ ν : Type}

@[nospecialize] private def oneShot (attach : Pending ν → Hooks χ ν → Hooks χ ν) : Wire χ ν :=
  .one fun _ _ (x, hs) => do
    let pending ← IO.mkRef (#[] : Array (Nat × (Ev → Option ν)))
    let hs := attach pending hs
      |>.onReply (answerPending pending)
      |>.onStop (fun _ _ => cancelPending pending)
    return (x, hs)

@[nospecialize] def onMount (f : χ → Call ν) : Wire χ ν :=
  oneShot fun p hs => hs.onMounted fun base s => fireOne p base (f s)

@[nospecialize] def onUnmount (f : χ → Call ν) : Wire χ ν :=
  .one fun _ _ (x, hs) => pure (x, hs.onStop fun base s => discard <| emitCall base (f s) 1)

@[nospecialize] def onMsg (f : ν → χ → Option (Call ν)) : Wire χ ν :=
  oneShot fun p hs => hs.onAfter fun base m _ n => do
    if let some c := m.bind (f · n) then fireOne p base c

@[nospecialize] def onMsgs (f : ν → χ → Array (Call ν)) : Wire χ ν :=
  oneShot fun p hs => hs.onAfter fun base m _ n => do
    if let some msg := m then
      for c in f msg n do fireOne p base c

@[nospecialize] def onChange {α : Type} [BEq α] (sel : χ → α) (f : χ → Call ν) (init : Bool := false) : Wire χ ν :=
  oneShot fun p hs =>
    let hs := if init then hs.onMounted fun base s => fireOne p base (f s) else hs
    hs.onAfter fun base _ o n => do if sel o != sel n then fireOne p base (f n)

@[noinline] private def emitSub {ν : Type} (base : Nat) (c : Call ν) : BaseIO Nat :=
  emitCall base c (if c.reply.isSome then 2 else 0)

@[noinline] private def stopSlot {κ ν : Type} (active : IO.Ref (Option (κ × Nat × Option (Ev → Option ν)))) : BaseIO Unit := do
  if let some (_, id, _) ← active.swap none then cancelId id

@[noinline] private def replySlot {κ ν : Type} (active : IO.Ref (Option (κ × Nat × Option (Ev → Option ν))))
    (id : Nat) (ev : Ev) : BaseIO (Option ν) := do
  match ← active.get with
  | some (_, cur, some r) => if cur == id then return r ev else return none
  | _ => return none

@[nospecialize] def watch {κ : Type} [BEq κ] (key : χ → Option κ) (make : κ → χ → Call ν) : Wire χ ν :=
  .one fun _ _ (x, hs) => do
    let active ← IO.mkRef (none : Option (κ × Nat × Option (Ev → Option ν)))
    let sync (base : Nat) (s : χ) : BaseIO Unit := do
      let next := key s
      match ← active.get, next with
      | none, none => return
      | some (k, _, _), some k' => if same k k' || k == k' then return
      | _, _ => pure ()
      stopSlot active
      if let some k' := next then
        let c := make k' s
        active.set (some (k', ← emitSub base c, c.reply))
    let hs := hs.onMounted sync
      |>.onAfter (fun base _ _ n => sync base n)
      |>.onReply (replySlot active)
      |>.onStop (fun _ _ => stopSlot active)
    return (x, hs)

@[inline] def keep (c : Call ν) : Wire χ ν :=
  watch (fun _ => some ()) (fun _ _ => c)

@[inline] def when (cond : χ → Bool) (c : Call ν) : Wire χ ν :=
  watch (fun s => if cond s then some () else none) (fun _ _ => c)

@[nospecialize] def each {α κ : Type} [BEq κ] (items : χ → Array α) (key : α → κ) (make : α → Call ν) : Wire χ ν :=
  .one fun _ _ (x, hs) => do
    let seen ← IO.mkRef (#[] : Array α)
    let active ← IO.mkRef (#[] : Array (κ × Nat × Option (Ev → Option ν)))
    let sync (base : Nat) (s : χ) : BaseIO Unit := do
      let xs := items s
      if same (← seen.get) xs then return
      seen.set xs
      modifyRef active fun cur => do
        let mut kept ← cur.filterM fun (k, id, _) => do
          if xs.any (fun a => key a == k) then return true
          cancelId id
          return false
        for a in xs do
          let k := key a
          unless kept.any (·.1 == k) do
            let c := make a
            kept := kept.push (k, ← emitSub base c, c.reply)
        return kept
    let hs := hs.onMounted sync
      |>.onAfter (fun base _ _ n => sync base n)
      |>.onReply (fun id ev => do
        for (_, cur, r) in ← active.get do
          if cur == id then return r.bind (· ev)
        return none)
      |>.onStop (fun _ _ => do
        for (_, id, _) in ← active.swap #[] do cancelId id)
    return (x, hs)

end Wire
end Shief
