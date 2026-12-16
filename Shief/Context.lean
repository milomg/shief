import Shief.App

namespace Shief

structure Reader where
  hash : UInt32
  wake : BaseIO Unit

private abbrev noKey : UInt32 := 0xFFFF_FFFF

def Reader.gone : Reader := ⟨noKey, pure ()⟩

@[inline] def Reader.live (r : Reader) : Bool := r.hash != noKey

class Table (γ : Type) (κ β : outParam Type) where
  get  : γ → κ → β
  diff : γ → γ → Array κ

instance (priority := low) {α : Type} [PropsEq α] : Table α Unit α where
  get v _ := v
  diff a b := if PropsEq.eq a b then #[] else #[()]

@[inline] private def hashOf {κ : Type} [Hashable κ] (k : κ) : Nat := ((hash k).toUInt32 &&& 0x3FFF_FFFF).toNat

private abbrev whole : Nat := 0x4000_0000

private structure SourceState (α : Type) where
  value : α
  prev  : Option α := none
  fresh : Array (IO.Ref Reader) := #[]
  rows  : Array (Array (IO.Ref Reader)) := #[]

private abbrev Source (α : Type) := IO.Ref (SourceState α)

namespace Source
variable {α : Type}

@[nospecialize] private def addReader (src : Source α) (hash : Nat) (wake : BaseIO Unit) : BaseIO (IO.Ref Reader) := do
  let r ← IO.mkRef { hash := hash.toUInt32, wake }
  modifyRef src fun st => do
    let { value, prev, fresh, rows } := st
    let fresh ← if fresh.size ≥ 16 && fresh.size &&& (fresh.size - 1) == 0 then
      fresh.filterM fun r => return (← r.get).live else pure fresh
    return { value, prev, fresh := fresh.push r, rows }
  return r

@[nospecialize] private def indexFresh (fresh : Array (IO.Ref Reader)) (rows : Array (Array (IO.Ref Reader))) :
    BaseIO (Array (Array (IO.Ref Reader))) := do
  let mut us := fresh
  let mut rows := rows
  if rows.foldl (· + ·.size) us.size > 8 * rows.size then
    us := if rows.isEmpty then us else rows.flatten ++ us
    rows := Array.replicate (us.size / 4 + 1) #[]
  for r in us do
    let e ← r.get
    if e.live then rows := rows.modify (e.hash.toNat % rows.size) (·.push r)
  return rows

@[nospecialize] private def tellRows (rows : @& Array (Array (IO.Ref Reader))) (h : UInt32) : BaseIO Unit := do
  if rows.isEmpty then return
  for r in (rows[h.toNat % rows.size]?).getD #[] do
    let r ← r.get
    if r.hash == h then r.wake

end Source

structure Context (α : Type) where
  private mk ::
  private id    : Nat
  default       : α
  private found : IO.Ref (Option (Source α))

instance {α : Type} [Nonempty α] : Nonempty (Context α) :=
  (inferInstance : Nonempty (IO.Ref (Option (Source α)))).elim fun r => ‹Nonempty α›.elim fun a => ⟨⟨0, a, r⟩⟩

class WithState (χ : Type) (σ : outParam Type) where
  modify : (σ → σ) → χ → χ

instance {π σ : Type} : WithState (π × σ) σ := ⟨fun f (p, s) => (p, f s)⟩
instance (priority := low) {σ : Type} : WithState σ σ := ⟨id⟩

class WithProps (χ : Type) (π : outParam Type) where
  props : χ → π

instance {π σ : Type} : WithProps (π × σ) π := ⟨Prod.fst⟩
instance (priority := low) {σ : Type} : WithProps σ σ := ⟨id⟩

namespace Context
variable {α π σ χ ν κ β : Type}

def new (default : α) : BaseIO (Context α) := do
  return ⟨← nextCall.modifyGet fun n => (n, n + 1), default, ← IO.mkRef none⟩

@[nospecialize] private def follow [WithState χ σ] [WithProps χ π] [PropsEq β]
    (k : Context α) («at» : π → Nat) (get : α → π → β) (set : β → σ → σ) : Wire χ ν :=
  .one fun env wake (x, hs) => do
    let some src ← (env.findRev? (·.1 == k.id)).bindM fun (_, put) => do put; k.found.swap none
      | return (WithState.modify (set (get k.default (WithProps.props x))) x, hs)
    let p := WithProps.props x
    let b := get (← src.get).value p
    let cell ← IO.mkRef (b, ← Source.addReader src («at» p) wake)
    let pull x := do
      let p := WithProps.props x
      let (seen, r0) ← cell.get
      let h := («at» p).toUInt32
      let moved := h != (← r0.get).hash
      let r ← if moved then Source.addReader src («at» p) (← r0.swap .gone).wake else pure r0
      let b := get (← src.get).value p
      if PropsEq.eq b seen then
        if moved then cell.set (seen, r)
        return x
      cell.set (b, r)
      return WithState.modify (set b) x
    return (WithState.modify (set b) x, (hs.onPull pull).onStop fun _ _ => do (← cell.get).2.set .gone)

@[inline] def take [WithState χ σ] [WithProps χ π] [Table α κ β] [Hashable κ] [PropsEq β]
    (k : Context α) (key : π → κ) (set : β → σ → σ) : Wire χ ν :=
  k.follow (fun p => hashOf (key p)) (fun v p => Table.get v (key p)) set

@[inline] def read [WithState χ σ] [WithProps χ π] [PropsEq α]
    (k : Context α) (set : α → σ → σ) : Wire χ ν :=
  k.follow (fun _ => whole) (fun v _ => v) set

@[nospecialize] def provide [Table α κ β] [Hashable κ] (k : Context α) (value : χ → α) : Wire χ ν :=
  .one fun _ _ (x, hs) => do
    let src : Source α ← IO.mkRef { value := value x }
    ambient.modify (·.set k.id (k.found.set (some src)))
    let push x := do
      let v := value x
      modifyRef src fun st => do
        let { value := old, prev, fresh, rows } := st
        if same old v then return { value := old, prev, fresh, rows }
        if fresh.isEmpty && rows.isEmpty then return { value := v, prev := none, fresh, rows }
        let rows ← if fresh.isEmpty then pure rows else Source.indexFresh fresh rows
        let prev := match prev with | some p => some p | none => some old
        return { value := v, prev, fresh := #[], rows }
    let tell := do
      if (← src.get).prev.isNone then return
      let (old?, cur, rows) ← src.modifyGet fun st =>
        match st.prev with
        | none => ((none, st.value, #[]), st)
        | some old =>
          let { value, fresh, rows, .. } := st
          ((some old, value, rows), { value, prev := none, fresh, rows })
      if let some old := old? then
        if same old cur then return
        let keys := Table.diff old cur
        unless keys.isEmpty do
          for k in keys do Source.tellRows rows (hashOf k).toUInt32
          Source.tellRows rows whole.toUInt32
    return (x, (hs.onBefore fun _ _ new => do push new; return new).onAfter fun _ _ _ _ => tell)

end Context

end Shief

