import Shief.App

namespace Shief
open Shief.Runtime

structure Call (μ : Type) where
  fn    : String
  args  : Array Arg := #[]
  reply : Option (Ev → Option μ) := none

private structure Entry (ν : Type) where
  id    : UInt32
  reply : Ev → Option ν

private structure PendingBuf (ν : Type) where
  head  : Nat := 0
  items : Array (Entry ν) := #[]

private abbrev Pending (ν : Type) := IO.Ref (PendingBuf ν)

@[noinline] private def emitCall {ν : Type} (base : Nat) (c : Call ν) (flags : UInt32) : BaseIO UInt32 := do
  let id ← OpBuf.wireCall base.toUInt32 flags c.fn c.args.size.toUInt32
  for a in c.args do Value.write a
  return id

private partial def indexOf {ν : Type} (xs : @& Array (Entry ν)) (id : UInt32) (i : Nat) : Option Nat :=
  if h : i < xs.size then
    if xs[i].id == id then some i else indexOf xs id (i + 1)
  else none

@[nospecialize] private def fireOne {ν : Type} (pending : Pending ν) (base : Nat) (c : Call ν) : BaseIO Unit := do
  match c.reply with
  | some r =>
    let id ← emitCall base c 3
    pending.modify fun b => { b with items := b.items.push ⟨id, r⟩ }
  | none => discard <| emitCall base c 1

@[inline] private def advancePending {ν : Type} (next : Nat) (items : Array (Entry ν)) : PendingBuf ν :=
  if next == items.size then {}
  else if next >= 128 && next * 2 >= items.size then { head := 0, items := items.extract next items.size }
  else { head := next, items }

@[nospecialize] private def answerPending {ν : Type} (pending : Pending ν) (id : UInt32) (ev : Ev) : BaseIO (Option ν) := do
  let r? ← pending.modifyGet fun b =>
    let { head, items } := b
    if h : head < items.size then
      let e := items[head]
      if e.id == id then (some e.reply, advancePending (head + 1) items)
      else match indexOf items id (head + 1) with
        | some i =>
          if hi : i < items.size then
            let r := items[i].reply
            (some r, advancePending (head + 1) (items.set i e))
          else (none, { head, items })
        | none => (none, { head, items })
    else (none, { head, items })
  return match r? with | some r => r ev | none => none

private partial def cancelEntries {ν : Type} (xs : @& Array (Entry ν)) (i : Nat) : BaseIO Unit := do
  if h : i < xs.size then
    OpBuf.wireCancel xs[i].id
    cancelEntries xs (i + 1)

@[nospecialize] private def cancelPending {ν : Type} (pending : Pending ν) : BaseIO Unit := do
  let b ← pending.swap {}
  cancelEntries b.items b.head

namespace Wire
variable {χ ν : Type}

@[nospecialize] private def oneShot (attach : Pending ν → Hooks χ ν → Hooks χ ν) : Wire χ ν :=
  .one fun _ _ (x, hs) => do
    let pending ← IO.mkRef ({} : PendingBuf ν)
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

@[nospecialize] def onChange {α : Type} [PropsEq α] (sel : χ → α) (f : χ → Call ν) (init : Bool := false) : Wire χ ν :=
  oneShot fun p hs =>
    let hs := if init then hs.onMounted fun base s => fireOne p base (f s) else hs
    hs.onAfter fun base _ o n => do if !PropsEq.eq (sel o) (sel n) then fireOne p base (f n)

@[noinline] private def emitSub {ν : Type} (base : Nat) (c : Call ν) : BaseIO UInt32 :=
  emitCall base c (if c.reply.isSome then 2 else 0)

private inductive Slot (κ ν : Type) where
  | off
  | on (key : κ) (id : UInt32) (reply : Option (Ev → Option ν))

@[noinline] private def stopSlot {κ ν : Type} (active : IO.Ref (Slot κ ν)) : BaseIO Unit := do
  if let .on _ id _ ← active.swap .off then OpBuf.wireCancel id

@[noinline] private def replySlot {κ ν : Type} (active : IO.Ref (Slot κ ν))
    (id : UInt32) (ev : Ev) : BaseIO (Option ν) := do
  match ← active.get with
  | .on _ cur (some r) => if cur == id then return r ev else return none
  | _ => return none

@[nospecialize] def watch {κ : Type} [PropsEq κ] (key : χ → Option κ) (make : κ → χ → Call ν) : Wire χ ν :=
  .one fun _ _ (x, hs) => do
    let active ← IO.mkRef (Slot.off : Slot κ ν)
    let sync (base : Nat) (s : χ) : BaseIO Unit := do
      let next := key s
      match ← active.get, next with
      | .off, none => return
      | .on k id _, some k' =>
        if PropsEq.eq k k' then return
        active.set .off
        OpBuf.wireCancel id
        let c := make k' s
        active.set (.on k' (← emitSub base c) c.reply)
      | .on _ id _, none =>
        active.set .off
        OpBuf.wireCancel id
      | .off, some k' =>
        let c := make k' s
        active.set (.on k' (← emitSub base c) c.reply)
    let hs := hs.onMounted sync
      |>.onAfter (fun base _ _ n => sync base n)
      |>.onReply (replySlot active)
      |>.onStop (fun _ _ => stopSlot active)
    return (x, hs)

@[inline] def keep (c : Call ν) : Wire χ ν :=
  watch (fun _ => some ()) (fun _ _ => c)

@[inline] def when (cond : χ → Bool) (c : Call ν) : Wire χ ν :=
  watch (fun s => if cond s then some () else none) (fun _ _ => c)

private structure Sub (κ ν : Type) where
  key   : κ
  hash  : UInt32
  id    : UInt32
  reply : Option (Ev → Option ν)

private partial def probeKey {κ : Type} (eq : @& (κ → κ → Bool)) (tab hs : @& UInt32Array)
    (keyAt : @& (Nat → Option κ)) (mask h : UInt32) (k : @& κ) (p : UInt32) : Option Nat :=
  let v := tab.uget p
  if v == 0 then none
  else
    let i := (v - 1).toNat
    if hs.uget (v - 1) == h && (keyAt i).any (eq · k) then some i
    else probeKey eq tab hs keyAt mask h k ((p + 1) &&& mask)

@[nospecialize] def each {α κ : Type} [PropsEq κ] [Hashable κ] (items : χ → Array α) (key : α → κ) (make : α → Call ν) : Wire χ ν :=
  .one fun _ _ (x, hs) => do
    let seen ← IO.mkRef (#[] : Array α)
    let active ← IO.mkRef (#[] : Array (Sub κ ν))
    let sync (base : Nat) (s : χ) : BaseIO Unit := do
      let xs := items s
      if same (← seen.get) xs then return
      seen.set xs
      modifyRef active fun cur => do
        if xs.isEmpty then
          for sub in cur do OpBuf.wireCancel sub.id
          return #[]
        let n := xs.size
        let mut ks := Array.mkEmpty n
        let mut newH := UInt32Array.mkEmpty n.toUInt32
        for a in xs do
          let k := key a
          ks := ks.push k
          newH := newH.push (hash k).toUInt32
        let newTab := newH.index
        let newMask := newTab.size - 1
        let ksAt := (ks[·]?)
        let mut kept ← cur.filterM fun sub => do
          if (probeKey PropsEq.eq newTab newH ksAt newMask sub.hash sub.key (sub.hash &&& newMask)).isSome then
            return true
          OpBuf.wireCancel sub.id
          return false
        let oldCount := kept.size
        let (oldKs, oldH, oldTab, oldMask) :=
          if oldCount == 0 then (#[], UInt32Array.mkEmpty 0, UInt32Array.mkEmpty 0, 0)
          else Id.run do
            let mut oks := Array.mkEmpty oldCount
            let mut oh := UInt32Array.mkEmpty oldCount.toUInt32
            for sub in kept do
              oks := oks.push sub.key
              oh := oh.push sub.hash
            let ot := oh.index
            return (oks, oh, ot, ot.size - 1)
        let oldKeyAt := (oldKs[·]?)
        for i in [:n] do
          if hi : i < xs.size ∧ i < ks.size then
            let k := ks[i]
            let h := newH.uget i.toUInt32
            if probeKey PropsEq.eq newTab newH ksAt newMask h k (h &&& newMask) == some i then
              if oldCount == 0 || (probeKey PropsEq.eq oldTab oldH oldKeyAt oldMask h k (h &&& oldMask)).isNone then
                let c := make xs[i]
                kept := kept.push ⟨k, h, ← emitSub base c, c.reply⟩
        return kept
    let hs := hs.onMounted sync
      |>.onAfter (fun base _ _ n => sync base n)
      |>.onReply (fun id ev => do
        for sub in ← active.get do
          if sub.id == id then return sub.reply.bind (· ev)
        return none)
      |>.onStop (fun _ _ => do
        for sub in ← active.swap #[] do OpBuf.wireCancel sub.id)
    return (x, hs)

end Wire
end Shief
