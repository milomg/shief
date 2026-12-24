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

@[inline] private def hashOf {κ : Type} [Hashable κ] (k : κ) : UInt32 := (hash k).toUInt32 &&& 0x3FFF_FFFF

private partial def nextPow2 (n : Nat) (p : Nat := 8) : Nat :=
  if p >= n then p else nextPow2 n (p * 2)

private structure SourceState (α : Type) where
  value     : α
  prev      : Option α := none
  fresh     : Array (IO.Ref Reader) := #[]
  rows      : Array (Array (IO.Ref Reader)) := #[]
  whole     : Array (IO.Ref Reader) := #[]
  total     : Nat := 0
  dead      : Nat := 0
  wholeDead : Nat := 0

private abbrev Source (α : Type) := IO.Ref (SourceState α)

namespace Source
variable {α : Type}

private def compactReaders (xs : Array (IO.Ref Reader)) : BaseIO (Array (IO.Ref Reader)) :=
  if xs.size ≥ 16 && xs.size &&& (xs.size - 1) == 0 then
    xs.filterM fun r => return (← r.get).live
  else pure xs

@[nospecialize] private def addReader (src : Source α) (hash : UInt32) (wake : BaseIO Unit) : BaseIO (IO.Ref Reader) := do
  let r ← IO.mkRef { hash, wake }
  modifyRef src fun st => do
    let { value, prev, fresh, rows, whole, total, dead, wholeDead } := st
    let fresh ← compactReaders fresh
    return { value, prev, fresh := fresh.push r, rows, whole, total := total + 1, dead, wholeDead }
  return r

@[nospecialize] private def addWhole (src : Source α) (wake : BaseIO Unit) : BaseIO (IO.Ref Reader) := do
  let r ← IO.mkRef { hash := 0, wake }
  modifyRef src fun st => do
    let { value, prev, fresh, rows, whole, total, dead, wholeDead } := st
    let whole ← compactReaders whole
    return { value, prev, fresh, rows, whole := whole.push r, total, dead, wholeDead }
  return r

@[nospecialize] private def indexFresh (fresh : Array (IO.Ref Reader)) (rows : Array (Array (IO.Ref Reader)))
    (total dead : Nat) : BaseIO (Array (Array (IO.Ref Reader)) × Nat × Nat) := do
  if rows.isEmpty || total > rows.size || (dead ≥ 64 && dead * 2 ≥ total) then
    let mut us : Array (IO.Ref Reader) := Array.mkEmpty (total - min total dead)
    for bucket in rows do
      for r in bucket do
        if (← r.get).live then us := us.push r
    for r in fresh do
      if (← r.get).live then us := us.push r
    let n := us.size
    if n == 0 then return (#[], 0, 0)
    let cap := nextPow2 (n + n / 2)
    let mask := cap - 1
    let mut out := Array.replicate cap #[]
    for r in us do
      let e ← r.get
      out := out.modify (e.hash.toNat &&& mask) (·.push r)
    return (out, n, 0)
  else
    let mask := rows.size - 1
    let mut out := rows
    for r in fresh do
      let e ← r.get
      if e.live then out := out.modify (e.hash.toNat &&& mask) (·.push r)
    return (out, total, dead)

@[nospecialize] private def tellRows (rows : @& Array (Array (IO.Ref Reader))) (h : UInt32) : BaseIO Unit := do
  let n := rows.size
  if n == 0 then return
  let idx := h.toNat &&& (n - 1)
  if hlt : idx < n then
    for r in rows[idx] do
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

@[nospecialize] def take [WithState χ σ] [WithProps χ π] [Table α κ β] [Hashable κ] [PropsEq β]
    (k : Context α) (key : π → κ) (set : β → σ → σ) : Wire χ ν :=
  .one fun env wake (x, hs) => do
    let some src ← (env.findRev? (·.1 == k.id)).bindM fun (_, put) => do put; k.found.swap none
      | return (WithState.modify (set (Table.get k.default (key (WithProps.props x)))) x, hs)
    let kv := key (WithProps.props x)
    let b := Table.get (← src.get).value kv
    let seen ← IO.mkRef b
    let rRef ← IO.mkRef (← Source.addReader src (hashOf kv) wake)
    let pull x := do
      let kv := key (WithProps.props x)
      let r0 ← rRef.get
      let h := hashOf kv
      if h != (← r0.get).hash then
        rRef.set (← Source.addReader src h (← r0.swap .gone).wake)
        src.modify fun st => { st with dead := st.dead + 1 }
      let b := Table.get (← src.get).value kv
      if PropsEq.eq b (← seen.get) then return x
      seen.set b
      return WithState.modify (set b) x
    return (WithState.modify (set b) x, (hs.onPull pull).onStop fun _ _ => do
      (← rRef.get).set .gone
      src.modify fun st => { st with dead := st.dead + 1 })

@[nospecialize] def read [WithState χ σ] [PropsEq α]
    (k : Context α) (set : α → σ → σ) : Wire χ ν :=
  .one fun env wake (x, hs) => do
    let some src ← (env.findRev? (·.1 == k.id)).bindM fun (_, put) => do put; k.found.swap none
      | return (WithState.modify (set k.default) x, hs)
    let b := (← src.get).value
    let seen ← IO.mkRef b
    let r ← Source.addWhole src wake
    let pull x := do
      let b := (← src.get).value
      if PropsEq.eq b (← seen.get) then return x
      seen.set b
      return WithState.modify (set b) x
    return (WithState.modify (set b) x, (hs.onPull pull).onStop fun _ _ => do
      r.set .gone
      src.modify fun st => { st with wholeDead := st.wholeDead + 1 })

@[nospecialize] def provide [Table α κ β] [Hashable κ] (k : Context α) (value : χ → α) : Wire χ ν :=
  .one fun _ _ (x, hs) => do
    let src : Source α ← IO.mkRef { value := value x }
    ambient.modify (·.set k.id (k.found.set (some src)))
    let push x := do
      let v := value x
      modifyRef src fun st => do
        let { value := old, prev, fresh, rows, whole, total, dead, wholeDead } := st
        if same old v then return { value := old, prev, fresh, rows, whole, total, dead, wholeDead }
        let (whole, wholeDead) ←
          if !whole.isEmpty && wholeDead > 0 then
            pure (← whole.filterM (fun r => return (← r.get).live), 0)
          else pure (whole, wholeDead)
        if fresh.isEmpty && rows.isEmpty && whole.isEmpty then
          return { value := v, prev := none, fresh, rows, whole, total, dead, wholeDead }
        let (rows, total, dead) ←
          if !fresh.isEmpty || (dead ≥ 64 && dead * 2 ≥ total) then
            Source.indexFresh fresh rows total dead
          else pure (rows, total, dead)
        let prev := match prev with | some p => some p | none => some old
        return { value := v, prev, fresh := #[], rows, whole, total, dead, wholeDead }
    let tell := do
      if (← src.get).prev.isNone then return
      let (old?, cur, rows, whole) ← src.modifyGet fun st =>
        match st.prev with
        | none => ((none, st.value, #[], #[]), st)
        | some old =>
          let { value, fresh, rows, whole, total, dead, wholeDead, .. } := st
          ((some old, value, rows, whole), { value, prev := none, fresh, rows, whole, total, dead, wholeDead })
      if let some old := old? then
        if same old cur then return
        if rows.isEmpty && whole.isEmpty then return
        let keys := Table.diff old cur
        unless keys.isEmpty do
          unless rows.isEmpty do
            for k in keys do Source.tellRows rows (hashOf k)
          for r in whole do
            let e ← r.get
            if e.live then e.wake
    return (x, (hs.onBefore fun _ _ new => do push new; return new).onAfter fun _ _ _ _ => tell)

end Context

end Shief

