import Shief.App

namespace Shief

structure Reader where
  hash : UInt32
  wake : BaseIO Unit

private def noKey : UInt32 := 0xFFFF_FFFF

def Reader.gone : Reader := ⟨noKey, pure ()⟩

@[inline] def Reader.live (r : Reader) : Bool := r.hash != noKey

structure Readers.State where
  fresh : Array (IO.Ref Reader) := #[]
  rows  : Array (Array (IO.Ref Reader)) := #[]

def Readers := IO.Ref Readers.State

namespace Readers

def new : BaseIO Readers := IO.mkRef {}

def add (rs : Readers) (hash : Nat) (wake : BaseIO Unit) : BaseIO (IO.Ref Reader) := do
  let r ← IO.mkRef { hash := hash.toUInt32, wake }
  let st ← rs.swap {}
  let us := st.fresh
  let us ← if us.size ≥ 16 && us.size &&& (us.size - 1) == 0 then us.filterM fun r => return (← r.get).live else pure us
  rs.set { st with fresh := us.push r }
  return r

def index (rs : Readers) : BaseIO Unit := do
  if (← rs.get).fresh.isEmpty then return
  let st ← rs.swap {}
  let mut us := st.fresh
  let mut rows := st.rows
  if rows.foldl (· + ·.size) us.size > 8 * rows.size then
    us := if rows.isEmpty then us else rows.flatten ++ us
    rows := Array.replicate (us.size / 4 + 1) (Array.emptyWithCapacity 8)
  for r in us do
    let e ← r.get
    if e.live then rows := rows.modify (e.hash.toNat % rows.size) (·.push r)
  rs.set { rows }

def tell (rs : Readers) (h : UInt32) : BaseIO Unit := do
  let rows := (← rs.get).rows
  for r in (rows[h.toNat % rows.size]?).getD #[] do
    let r ← r.get
    if r.hash == h then r.wake

end Readers

class Table (γ : Type) (κ β : outParam Type) where
  get  : γ → κ → β
  diff : γ → γ → Array κ

instance (priority := low) {α : Type} [PropsEq α] : Table α Unit α where
  get v _ := v
  diff a b := if PropsEq.eq a b then #[] else #[()]

@[inline] private def hashOf {κ : Type} [Hashable κ] (k : κ) : Nat := ((hash k).toUInt32 &&& 0x3FFF_FFFF).toNat

private def whole : Nat := 0x4000_0000

private structure Source (α : Type) where
  value   : IO.Ref α
  readers : Readers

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
    let b := get (← src.value.get) p
    let seen ← IO.mkRef b
    let told ← IO.mkRef (← src.readers.add («at» p) wake)
    let pull x := do
      let p := WithProps.props x
      let r ← told.get
      if («at» p).toUInt32 != (← r.get).hash then
        told.set (← src.readers.add («at» p) (← r.swap .gone).wake)
      let b := get (← src.value.get) p
      if PropsEq.eq b (← seen.get) then return x
      seen.set b
      return WithState.modify (set b) x
    return (WithState.modify (set b) x, hs.push (.pull pull do (← told.get).set .gone))

@[inline] def take [WithState χ σ] [WithProps χ π] [Table α κ β] [Hashable κ] [PropsEq β]
    (k : Context α) (key : π → κ) (set : β → σ → σ) : Wire χ ν :=
  k.follow (fun p => hashOf (key p)) (fun v p => Table.get v (key p)) set

@[inline] def read [WithState χ σ] [WithProps χ π] [PropsEq α]
    (k : Context α) (set : α → σ → σ) : Wire χ ν :=
  k.follow (fun _ => whole) (fun v _ => v) set

@[nospecialize] def provide [Table α κ β] [Hashable κ] (k : Context α) (value : χ → α) : Wire χ ν :=
  .one fun _ _ (x, hs) => do
    let src : Source α := { value := ← IO.mkRef (value x), readers := ← Readers.new }
    ambient.modify (·.push (k.id, k.found.set (some src)))
    let changed ← IO.mkRef #[]
    let push x := do
      let v := value x
      let keys := Table.diff (← src.value.swap v) v
      unless keys.isEmpty do
        changed.set keys
        src.readers.index
    let tell := do
      let keys ← changed.swap #[]
      unless keys.isEmpty do
        for k in keys do src.readers.tell (hashOf k).toUInt32
        src.readers.tell whole.toUInt32
    return (x, hs.push (.around push tell))

end Context

end Shief

