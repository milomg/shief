import Shief.App

/-!
# Contexts: a value read from a component above, whole or at a key

Nothing here is known to the core. It is built on what the core gives any machine: hooks beside its view
(`Wire`), each started with what is offered above the machine and how to wake it, and what it offers to what it
mounts (`ambient`).

A component provides a value for a `Context` (`k.provide`); those below read it whole (`k.read`) or at a key
(`k.take`). What makes a value readable at a key is `Table`: what it says at a key, and the keys at which two
of them differ. A change then reaches the readers at the keys that changed, and no others: the readers are
joined with the difference. `Shief/Table.lean` has two tables, and anything else with the two functions is
one.
-/

namespace Shief

/-- An entry a machine keeps where it follows something at a key: the key's hash, and how to wake the machine.
It ends (`gone`) as the machine goes or follows at another key. -/
structure Reader where
  hash : UInt32
  wake : BaseIO Unit

/-- The hash of no key (`hashOf` keeps 30 bits). -/
private def noKey : UInt32 := 0xFFFF_FFFF

/-- An entry that has ended: it no longer keeps the machine. -/
def Reader.gone : Reader := ⟨noKey, pure ()⟩

@[inline] def Reader.live (r : Reader) : Bool := r.hash != noKey

/-- Those following something, each at a key (by its hash). They are added to `fresh`, and `index` moves them
to `rows`, which has them by hash, so that telling a key looks at one row. -/
structure Readers.State where
  fresh : Array (IO.Ref Reader) := #[]
  rows  : Array (Array (IO.Ref Reader)) := #[]

def Readers := IO.Ref Readers.State

namespace Readers

def new : BaseIO Readers := IO.mkRef {}

/-- Adds a reader at the key with hash `hash`, to be run (`wake`) when that key is told, from the next `index`
on. Those gone are dropped as the list doubles. -/
def add (rs : Readers) (hash : Nat) (wake : BaseIO Unit) : BaseIO (IO.Ref Reader) := do
  let r ← IO.mkRef { hash := hash.toUInt32, wake }
  let st ← rs.swap {}
  let us := st.fresh
  let us ← if us.size ≥ 16 && us.size &&& (us.size - 1) == 0 then us.filterM fun r => return (← r.get).live else pure us
  rs.set { st with fresh := us.push r }
  return r

/-- Has the readers added so far be among those told. Any gone are left out; at eight to a row the rows are
made again, four to a row. -/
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

/-- Runs the readers at the key with hash `h` that were there at the last `index`. -/
def tell (rs : Readers) (h : UInt32) : BaseIO Unit := do
  let rows := (← rs.get).rows
  for r in (rows[h.toNat % rows.size]?).getD #[] do
    let r ← r.get
    if r.hash == h then r.wake

end Readers

/-- Something read at a key: what it says there, and the keys at which two of them differ (it may name more,
never fewer). -/
class Table (γ : Type) (κ β : outParam Type) where
  get  : γ → κ → β
  diff : γ → γ → Array κ

/-- Any value is a table with one key. -/
instance (priority := low) {α : Type} [PropsEq α] : Table α Unit α where
  get v _ := v
  diff a b := if PropsEq.eq a b then #[] else #[()]

/-- A key's hash as told and looked up: a small number, which costs nothing to pass. -/
@[inline] private def hashOf {κ : Type} [Hashable κ] (k : κ) : Nat := ((hash k).toUInt32 &&& 0x3FFF_FFFF).toNat

/-- Where those reading a value whole are: no key's hash, and told after any change. -/
private def whole : Nat := 0x4000_0000

/-- What a component provides for a context: its value now, and those reading it. -/
private structure Source (α : Type) where
  value   : IO.Ref α
  readers : Readers

/-- A value that components read without it being passed down to them, such as a theme, a session or a
selection: what the nearest component above that provides it says (`k.provide`), or `default` if none does.
A component reads it into its state, whole (`k.read`) or at a key (`k.take`), and is shown again when what
it reads changes; nothing between the two has to know. Made once, by
`initialize theme : Context Theme ← Context.new {}`. -/
structure Context (α : Type) where
  private mk ::
  private id    : Nat
  default       : α
  /-- Where a provider found among what is offered leaves its source. -/
  private found : IO.Ref (Option (Source α))

instance {α : Type} [Nonempty α] : Nonempty (Context α) :=
  (inferInstance : Nonempty (IO.Ref (Option (Source α)))).elim fun r => ‹Nonempty α›.elim fun a => ⟨⟨0, a, r⟩⟩

namespace Context
variable {α π σ χ ν κ β : Type}

def new (default : α) : BaseIO (Context α) := do
  return ⟨← nextCall.modifyGet fun n => (n, n + 1), default, ← IO.mkRef none⟩

/-- The component's state follows `get v p`, `v` being the context's value and `p` the component's props; it
is told when the key with hash `at p` is. -/
@[nospecialize] private def follow [PropsEq β] (k : Context α) («at» : π → Nat) (get : α → π → β) (set : β → σ → σ) :
    Wire (π × σ) ν := #[fun env wake (x, hs) => do
  let some src ← (env.findRev? (·.1 == k.id)).bindM fun (_, put) => do put; k.found.swap none
    | return ((x.1, set (get k.default x.1) x.2), hs)
  let b := get (← src.value.get) x.1
  let seen ← IO.mkRef b
  -- Its entry among the source's readers. Only the entry holds the waker (which holds the machine)
  let told ← IO.mkRef (← src.readers.add («at» x.1) wake)
  let pull x := do
    -- Given another key, it leaves its entry for one at that key
    let r ← told.get
    if («at» x.1).toUInt32 != (← r.get).hash then
      told.set (← src.readers.add («at» x.1) (← r.swap .gone).wake)
    let b := get (← src.value.get) x.1
    if PropsEq.eq b (← seen.get) then return x
    seen.set b
    return (x.1, set b x.2)
  return ((x.1, set b x.2), hs.push (.pull pull do (← told.get).set .gone))]

/-- The component's state follows what the context says at `key p`, `p` being its props: `set b s` is the state
with `b` in it. It is told of a change at that key only, and the state changes only when what it reads does (by
`PropsEq`). -/
@[inline] def take [Table α κ β] [Hashable κ] [PropsEq β] (k : Context α) (key : π → κ) (set : β → σ → σ) :
    Wire (π × σ) ν := k.follow (fun p => hashOf (key p)) (fun v p => Table.get v (key p)) set

/-- The component's state follows the context's whole value: `set v s` is the state with `v` in it. -/
@[inline] def read [PropsEq α] (k : Context α) (set : α → σ → σ) : Wire (π × σ) ν :=
  k.follow (fun _ => whole) (fun v _ => v) set

/-- Everything in the component's view reads `value x` for the context, `x` being what the component sees.
After a step, those reading at a key where the value differs from before are told, then those reading it
whole. -/
@[nospecialize] def provide [Table α κ β] [Hashable κ] (k : Context α) (value : χ → α) : Wire χ ν := #[fun _ _ (x, hs) => do
  let src : Source α := { value := ← IO.mkRef (value x), readers := ← Readers.new }
  ambient.modify (·.push (k.id, k.found.set (some src)))
  let changed ← IO.mkRef #[]
  let push x := do
    let v := value x
    let keys := Table.diff (← src.value.swap v) v
    unless keys.isEmpty do
      changed.set keys
      -- Those reading by now are told after the step; any the step mounts will have read `v`
      src.readers.index
  let tell := do
    let keys ← changed.swap #[]
    unless keys.isEmpty do
      for k in keys do src.readers.tell (hashOf k).toUInt32
      src.readers.tell whole.toUInt32
  return (x, hs.push (.around push tell))]

end Context

end Shief
