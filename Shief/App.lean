import Shief.Runtime

namespace Shief
open Shief.Runtime

@[inline] def wireOp (code : UInt8) : BaseIO Unit := do
  OpBuf.wireReserve 1 0 0
  OpBuf.wireOp code
@[inline] def wireU32 (v : UInt32) : BaseIO Unit := OpBuf.wireU32 v
@[inline] def wireStr (s : String) : BaseIO Unit := OpBuf.wireStrTagged s
@[inline] private def op (code : UInt8) : BaseIO Unit := wireOp code
@[inline] private def u32 (v : UInt32) : BaseIO Unit := wireU32 v
@[inline] private def str (s : String) : BaseIO Unit := wireStr s

class Value (α : Type) where
  write : α → BaseIO Unit

instance : Value String := ⟨OpBuf.wireValStr⟩
instance : Value UInt8 := ⟨fun n => OpBuf.wireValU32 n.toUInt32⟩
instance : Value UInt16 := ⟨fun n => OpBuf.wireValU32 n.toUInt32⟩
instance : Value UInt32 := ⟨OpBuf.wireValU32⟩
instance : Value Bool := ⟨OpBuf.wireValBool⟩
instance : Value Float := ⟨OpBuf.wireValF64⟩
instance : Value Int32 := ⟨fun n => OpBuf.wireValF64 n.toFloat⟩
instance : Value Int := ⟨fun n => OpBuf.wireValF64 n.toFloat⟩
instance : Value Nat := ⟨fun n => if n < 0x100000000 then OpBuf.wireValU32 n.toUInt32 else OpBuf.wireValF64 n.toFloat⟩
@[noinline] instance {α : Type} [Value α] : Value (Option α) := ⟨fun | none => u32 4 | some v => Value.write v⟩
instance : Value Unit := ⟨fun _ => u32 4⟩
@[noinline] instance {α : Type} [Value α] : Value (Array α) := ⟨fun xs => do u32 6; u32 xs.size.toUInt32; xs.forM Value.write⟩

inductive Arg where
  | str (s : String)
  | num (v : Float)
  | null
  deriving Inhabited

instance : Value Arg := ⟨fun | .str s => Value.write s | .num v => Value.write v | .null => u32 4⟩
instance : Coe String Arg := ⟨.str⟩
instance : Coe Float Arg := ⟨.num⟩
instance : Coe UInt32 Arg := ⟨fun n => .num n.toFloat⟩
instance : Coe Int32 Arg := ⟨fun n => .num n.toFloat⟩
instance : Coe Nat Arg := ⟨fun n => .num n.toFloat⟩
instance : Coe Bool Arg := ⟨fun b => .num (if b then 1 else 0)⟩

structure Ev where
  private mk ::
  private tok : Nat
  deriving Inhabited

@[extern "shief_ev_read"] opaque Ev.read (e : Ev) (name : @& String) : Array Arg
@[extern "shief_ev_read_str"] opaque Ev.readStr (e : Ev) (name : @& String) : String
@[extern "shief_ev_read_num"] opaque Ev.readNum (e : Ev) (name : @& String) : Float

@[inline] def Arg.strAt (xs : Array Arg) (i : Nat) : String := match xs[i]? with | some (.str s) => s | _ => ""
@[inline] def Arg.numAt (xs : Array Arg) (i : Nat) : Float := match xs[i]? with | some (.num v) => v | _ => 0

namespace Ev
def value (e : Ev) : String := e.readStr "value"
def checked (e : Ev) : Bool := e.readNum "checked" != 0
def key (e : Ev) : String := e.readStr "key"
def x (e : Ev) : Float := e.readNum "x"
def y (e : Ev) : Float := e.readNum "y"
def dx (e : Ev) : Float := e.readNum "dx"
def dy (e : Ev) : Float := e.readNum "dy"
def buttons (e : Ev) : UInt32 := (e.readNum "buttons").toUInt32
def mods (e : Ev) : UInt32 := (e.readNum "mods").toUInt32
def pointer (e : Ev) : UInt32 := (e.readNum "pointer").toUInt32
def dataId (e : Ev) : String := e.readStr "dataId"
def detail (e : Ev) : Array Arg := e.read "detail"
def shift (e : Ev) : Bool := e.mods &&& 1 != 0
def ctrlOrMeta (e : Ev) : Bool := e.mods &&& 10 != 0
def str (e : Ev) (i : Nat) : String := Arg.strAt e.detail i
def num (e : Ev) (i : Nat) : Float := Arg.numAt e.detail i
end Ev

@[noinline, nospecialize] def patchBind {α : Type} [Value α] (bind : UInt32) (v : α) : BaseIO Unit := do
  OpBuf.wireSet bind; Value.write v

private opaque LivePointed (σ μ : Type) : NonemptyType
def Live (σ μ : Type) : Type := (LivePointed σ μ).type
instance {σ μ : Type} : Nonempty (Live σ μ) := (LivePointed σ μ).property

private opaque LiveTablePointed (ρ σ μ : Type) : NonemptyType
private def Live.Table (ρ σ μ : Type) : Type := (LiveTablePointed ρ σ μ).type
private instance {ρ σ μ : Type} : Nonempty (Live.Table ρ σ μ) := (LiveTablePointed ρ σ μ).property

private structure VTable (σ μ : Type) where
  tpl      : NonScalar
  update   : NonScalar → NonScalar → σ → BaseIO NonScalar
  dispatch : NonScalar → NonScalar → Nat → Ev → BaseIO (Option μ)
  dispose  : NonScalar → NonScalar → Bool → BaseIO Unit

private structure LiveImpl (σ μ : Type) where
  vt : VTable σ μ
  st : NonScalar

private unsafe def Live.updateImpl {σ μ : Type} (l : Live σ μ) (s : σ) : BaseIO (Live σ μ) := do
  let { vt, st } : LiveImpl σ μ := unsafeCast l
  let st' ← vt.update vt.tpl st s
  return unsafeCast (LiveImpl.mk vt st')

private unsafe def Live.dispatchImpl {σ μ : Type} (l : @& Live σ μ) (slot : Nat) (ev : Ev) : BaseIO (Option μ) :=
  let l : LiveImpl σ μ := unsafeCast l
  l.vt.dispatch l.vt.tpl l.st slot ev

private unsafe def Live.disposeImpl {σ μ : Type} (l : @& Live σ μ) (detach : Bool) : BaseIO Unit :=
  let l : LiveImpl σ μ := unsafeCast l
  l.vt.dispose l.vt.tpl l.st detach

@[implemented_by Live.updateImpl, inline]
opaque Live.update {σ μ : Type} (l : Live σ μ) (s : σ) : BaseIO (Live σ μ)

@[implemented_by Live.dispatchImpl, inline]
opaque Live.dispatch {σ μ : Type} (l : @& Live σ μ) (slot : Nat) (ev : Ev) : BaseIO (Option μ)

@[implemented_by Live.disposeImpl, inline]
opaque Live.dispose {σ μ : Type} (l : @& Live σ μ) (detach : Bool) : BaseIO Unit

def Erased (σ μ : Type) := NodeId → Nat → σ → BaseIO (Live σ μ)

def Spec (_σ _μ τ : Type) := BaseIO τ

@[inline] instance {σ μ : Type} : Monad (Spec σ μ) where
  pure a := (Pure.pure a : BaseIO _)
  bind x f := (Bind.bind (x : BaseIO _) (fun a => (f a : BaseIO _)) : BaseIO _)

private unsafe def emptyCacheImpl : NonScalar := unsafeCast ()

@[implemented_by emptyCacheImpl, inline]
private opaque emptyCache : NonScalar

structure View (σ μ : Type) where
  spec         : String
  nodes        : UInt32
  hasUses      : Bool := false
  mount        : Option (σ → BaseIO NonScalar) := none
  patch        : Option (NonScalar → σ → σ → BaseIO NonScalar) := none
  onEvent      : Option (UInt32 → σ → Ev → Option μ) := none
  compileHoles : Option (Spec σ μ (Array (Nat × Erased σ μ))) := none

private unsafe def View.makeImpl {σ μ γ : Type} (spec : String) (nodes : UInt32) (hasUses : Bool)
    (mount : Option (σ → BaseIO γ)) (patch : Option (γ → σ → σ → BaseIO γ))
    (onEvent : Option (UInt32 → σ → Ev → Option μ)) (compileHoles : Option (Spec σ μ (Array (Nat × Erased σ μ)))) : View σ μ :=
  { spec, nodes, hasUses, mount := unsafeCast mount, patch := unsafeCast patch, onEvent, compileHoles }

@[implemented_by View.makeImpl, nospecialize]
def View.make {σ μ γ : Type} (spec : String) (nodes : UInt32) (hasUses : Bool)
    (_mount : Option (σ → BaseIO γ)) (_patch : Option (γ → σ → σ → BaseIO γ))
    (onEvent : Option (UInt32 → σ → Ev → Option μ)) (compileHoles : Option (Spec σ μ (Array (Nat × Erased σ μ)))) : View σ μ :=
  { spec, nodes, hasUses, onEvent, compileHoles }

@[noinline, nospecialize] def pushHole {σ μ : Type} (hs : Array (Nat × Erased σ μ)) (k : Nat)
    (h : Spec σ μ (Erased σ μ)) : Spec σ μ (Array (Nat × Erased σ μ)) := show BaseIO _ from do
  return hs.push (k, ← h)

instance {σ μ : Type} : Inhabited (View σ μ) :=
  ⟨{ spec := "0\x1f0\x1f\x1f\x1f<!---->", nodes := 1 }⟩

structure Tpl (σ μ : Type) where
  id    : UInt32
  view  : View σ μ
  holes : Array (Nat × Erased σ μ)

initialize nextTpl : IO.Ref UInt32 ← IO.mkRef 0

def compile {σ μ : Type} (v : View σ μ) : BaseIO (Tpl σ μ) := do
  let id ← nextTpl.modifyGet fun n => (n, n + 1)
  op 1; u32 id; str v.spec
  let holes ← match v.compileHoles with | some f => show BaseIO _ from f | none => pure #[]
  return { id, view := v, holes }

@[extern "shief_ptr_eq"] opaque same {α : Type} (a b : @& α) : Bool

class PropsEq (α : Type) where
  eq : α → α → Bool

@[inline] instance (priority := low) {α : Type} : PropsEq α := ⟨same⟩
@[inline] instance (priority := default) {α : Type} [BEq α] : PropsEq α := ⟨fun a b => same a b || a == b⟩
@[inline] instance (priority := high) {α β : Type} [PropsEq α] [PropsEq β] : PropsEq (α × β) :=
  ⟨fun a b => same a b || (PropsEq.eq a.1 b.1 && PropsEq.eq a.2 b.2)⟩
@[noinline] instance (priority := high) {α : Type} [PropsEq α] : PropsEq (Option α) :=
  ⟨fun a b => same a b || match a, b with | some a, some b => PropsEq.eq a b | none, none => true | _, _ => false⟩
@[inline] instance (priority := high) : PropsEq Unit := ⟨fun _ _ => true⟩
@[inline] instance (priority := high) : PropsEq UInt8 := ⟨(· == ·)⟩
@[inline] instance (priority := high) : PropsEq UInt16 := ⟨(· == ·)⟩
@[inline] instance (priority := high) : PropsEq UInt32 := ⟨(· == ·)⟩
@[inline] instance (priority := high) : PropsEq UInt64 := ⟨(· == ·)⟩
@[inline] instance (priority := high) : PropsEq Int32 := ⟨(· == ·)⟩
@[inline] instance (priority := high) : PropsEq Int := ⟨(· == ·)⟩
@[inline] instance (priority := high) : PropsEq Nat := ⟨(· == ·)⟩
@[inline] instance (priority := high) : PropsEq Bool := ⟨(· == ·)⟩
@[inline] instance (priority := high) : PropsEq Char := ⟨(· == ·)⟩
@[inline] instance (priority := high) : PropsEq Float := ⟨fun a b => a.toBits == b.toBits⟩
@[inline] instance (priority := high) : PropsEq String := ⟨(· == ·)⟩

@[noinline, nospecialize] def patchIf {α : Type} [PropsEq α] [Value α] (bind : UInt32) (o n : α) : BaseIO Unit := do
  if !PropsEq.eq o n then patchBind bind n

@[noinline, nospecialize] def patchIfC {α : Type} [PropsEq α] [Value α] (bind : UInt32) (o n : α) : BaseIO Bool := do
  if !PropsEq.eq o n then patchBind bind n; return true else return false

@[noinline, nospecialize] def patchCache {α : Type} [PropsEq α] [Value α] (bind : UInt32) (o n : α) : BaseIO α := do
  if !PropsEq.eq o n then patchBind bind n; return n else return o

abbrev PARENT : Nat := 0x2000_0000
abbrev LINK : Nat := 0x1000_0000
abbrev SIB : Nat := 0x0800_0000

@[inline] def Runtime.NodeId.like (n place : NodeId) : NodeId :=
  let p := place.raw.toUInt32
  ⟨(n.raw.toUInt32 ||| (((p >>> 1) ||| p) &&& 0x0800_0000)).toNat⟩

class Mount (τ : Type) (ρ : outParam Type) (σ μ : outParam Type) where
  mount    : τ → σ → (place : NodeId) → (slot tag : Nat) → BaseIO ρ
  update   : τ → ρ → σ → BaseIO ρ
  dispatch : τ → ρ → Nat → Ev → BaseIO (Option μ)
  dispose  : τ → ρ → Bool → BaseIO Unit

class Rooted (ρ : Type) where
  first : ρ → NodeId
  slot  : ρ → Nat

structure Inst (σ μ : Type) where
  base  : NodeId
  slot  : Nat
  last  : σ
  vals  : NonScalar
  lists : Array (Live σ μ)

namespace Inst
variable {σ μ : Type}

private partial def updateLists {σ μ : Type} (ls : Array (Live σ μ)) (s : σ) (k : Nat) : BaseIO (Array (Live σ μ)) := do
  if k < ls.size then
    let ls ← ls.modifyM k (·.update s)
    updateLists ls s (k + 1)
  else return ls

@[noinline] def mount (t : @& Tpl σ μ) (s : σ) (place : NodeId) (slot tag : Nat) : BaseIO (Inst σ μ) := do
  let base ← OpBuf.allocNodesReuse t.view.nodes
  OpBuf.wireMount t.id base place.raw.toUInt32 slot.toUInt32 tag.toUInt32
  let vals ← match t.view.mount with | some m => m s | none => pure emptyCache
  let baseNat := base.toNat
  if t.holes.isEmpty then return { base := ⟨baseNat⟩, slot, last := s, vals, lists := #[] }
  let mut lists := Array.mkEmpty t.holes.size
  for (k, mountList) in t.holes do
    lists := lists.push (← mountList ⟨baseNat + k⟩ lists.size s)
  return { base := ⟨baseNat⟩, slot, last := s, vals, lists }

@[noinline] private def updateBody (t : @& Tpl σ μ) (i : Inst σ μ) (s : σ) : BaseIO (Inst σ μ) := do
  let { base, slot, last, vals, lists } := i
  let vals ← match t.view.patch with
    | some patch =>
      OpBuf.patchTarget t.id base.raw.toUInt32
      patch vals last s
    | none => pure vals
  let lists ← if lists.isEmpty then pure lists else updateLists lists s 0
  return { base, slot, last := s, vals, lists }

@[inline] def update (t : @& Tpl σ μ) (i : Inst σ μ) (s : σ) : BaseIO (Inst σ μ) :=
  if same i.last s then pure i else updateBody t i s

@[noinline] def dispose (t : @& Tpl σ μ) (i : @& Inst σ μ) (detach : Bool) : BaseIO Unit := do
  unless i.lists.isEmpty do
    for l in i.lists do l.dispose false
  let base := i.base.raw.toUInt32
  if t.view.hasUses then op 13; u32 t.id; u32 base
  if detach then OpBuf.wireDetach base
  OpBuf.releaseNodesRaw base t.view.nodes

@[noinline] def dispatch (t : @& Tpl σ μ) (i : @& Inst σ μ) (ev : Ev) : BaseIO (Option μ) := do
  let tag ← In.levelTag
  let slot ← In.routeNext
  if slot == INVALID_ID then
    return t.view.onEvent.bind (· tag i.last ev)
  match i.lists[tag.toNat]? with
  | some l => l.dispatch slot.toNat ev
  | none => return none

end Inst

instance {σ μ : Type} : Mount (Tpl σ μ) (Inst σ μ) σ μ := ⟨Inst.mount, Inst.update, fun t i _ ev => Inst.dispatch t i ev, Inst.dispose⟩
instance {σ μ : Type} : Rooted (Inst σ μ) := ⟨Inst.base, Inst.slot⟩

@[inline] private unsafe def modifyRefImpl {α : Type} (r : IO.Ref α) (f : α → BaseIO α) : BaseIO Unit := do
  let a ← ST.Ref.take r
  ST.Ref.put r (← f a)

@[implemented_by modifyRefImpl, inline] def modifyRef {α : Type} (r : IO.Ref α) (f : α → BaseIO α) : BaseIO Unit := do
  r.set (← f (← r.get))

private unsafe def Live.mkTableImpl {τ ρ σ μ : Type} [m : Mount τ ρ σ μ] (t : τ) : BaseIO (Live.Table ρ σ μ) :=
  pure <| unsafeCast ({
    tpl      := unsafeCast t
    update   := unsafeCast m.update
    dispatch := unsafeCast m.dispatch
    dispose  := unsafeCast m.dispose
  } : VTable σ μ)

private unsafe def Live.packImpl {ρ σ μ : Type} (vt : Live.Table ρ σ μ) (r : ρ) : Live σ μ :=
  unsafeCast (LiveImpl.mk (σ := σ) (μ := μ) (unsafeCast vt) (unsafeCast r))

@[implemented_by Live.mkTableImpl, nospecialize]
private opaque Live.mkTable {τ ρ σ μ : Type} [Mount τ ρ σ μ] (t : τ) : BaseIO (Live.Table ρ σ μ)

@[implemented_by Live.packImpl, inline]
private opaque Live.pack {ρ σ μ : Type} (vt : Live.Table ρ σ μ) (r : ρ) : Live σ μ

@[noinline] private def once {α : Type} (make : BaseIO α) : BaseIO (BaseIO α) := do
  let made ← IO.mkRef none
  return do
    match ← made.get with
    | some a => pure a
    | none => do let a ← make; made.set (some a); pure a

@[nospecialize] private def eraseTable {σ μ τ ρ : Type} [Mount τ ρ σ μ] (d : Spec σ μ τ) :
    BaseIO (BaseIO (τ × Live.Table ρ σ μ)) :=
  once (do let t ← show BaseIO τ from d; return (t, ← Live.mkTable (ρ := ρ) (σ := σ) (μ := μ) t))

@[nospecialize] def hole {σ μ τ ρ : Type} [Mount τ ρ σ μ] (d : Spec σ μ τ) : Spec σ μ (Erased σ μ) := show BaseIO _ from do
  let get ← eraseTable d
  return fun place tag s => do
    let (t, vt) ← get
    return Live.pack vt (← Mount.mount t s place 0 tag)

instance {σ μ : Type} : Mount (Erased σ μ) (Live σ μ) σ μ where
  mount e s place _ tag := e place tag s
  update _ l s := l.update s
  dispatch _ l := l.dispatch
  dispose _ l := l.dispose

@[nospecialize] def Tpl.lazy {σ μ : Type} (v : Unit → View σ μ) : Spec σ μ (Tpl σ μ) :=
  compile (v ())

@[nospecialize] def Tpl.blank {σ μ : Type} : Spec σ μ (Tpl σ μ) := compile default

structure LiveRow (σ μ : Type) where
  live  : Live σ μ
  first : NodeId
  slot  : Nat

def RErased (σ μ : Type) := NodeId → Nat → Nat → σ → BaseIO (LiveRow σ μ)

@[nospecialize] def rootedHole {σ μ τ ρ : Type} [Mount τ ρ σ μ] [Rooted ρ] (d : Spec σ μ τ) :
    Spec σ μ (RErased σ μ) := show BaseIO _ from do
  let get ← eraseTable d
  return fun place slot tag s => do
    let (t, vt) ← get
    let r ← Mount.mount t s place slot tag
    return { live := Live.pack vt r, first := Rooted.first r, slot }

instance {σ μ : Type} : Mount (RErased σ μ) (LiveRow σ μ) σ μ where
  mount e s place slot tag := e place slot tag s
  update _ l s := do
    let { live, first, slot } := l
    return { live := ← live.update s, first, slot }
  dispatch _ l := l.live.dispatch
  dispose _ l := l.live.dispose

instance {σ μ : Type} : Rooted (LiveRow σ μ) := ⟨LiveRow.first, LiveRow.slot⟩

structure Mapped (τ ρ σ' μ' σ μ : Type) where
  inner : τ
  eq    : σ' → σ' → Bool
  m     : Mount τ ρ σ' μ'
  state : σ → σ'
  msg   : μ' → μ

structure MappedInst (ρ σ' : Type) where
  inner : ρ
  proj  : σ'

namespace Mapped
variable {τ ρ σ' μ' σ μ : Type}

@[nospecialize] private def mount (m : @& Mapped τ ρ σ' μ' σ μ) (s : σ) (place : NodeId) (slot tag : Nat) :
    BaseIO (MappedInst ρ σ') := do
  let s' := m.state s
  return { inner := ← m.m.mount m.inner s' place slot tag, proj := s' }

@[nospecialize] private def update (m : @& Mapped τ ρ σ' μ' σ μ) (mi : MappedInst ρ σ') (s : σ) :
    BaseIO (MappedInst ρ σ') := do
  let s' := m.state s
  if same mi.proj s' || m.eq mi.proj s' then return mi
  return { inner := ← m.m.update m.inner mi.inner s', proj := s' }

@[nospecialize] private def dispatch (m : @& Mapped τ ρ σ' μ' σ μ) (mi : @& MappedInst ρ σ') (slot : Nat) (ev : Ev) :
    BaseIO (Option μ) := do
  return (← m.m.dispatch m.inner mi.inner slot ev).map m.msg

@[nospecialize] private def dispose (m : @& Mapped τ ρ σ' μ' σ μ) (mi : @& MappedInst ρ σ') (detach : Bool) : BaseIO Unit :=
  m.m.dispose m.inner mi.inner detach

end Mapped

instance {τ ρ σ' μ' σ μ : Type} :
    Mount (Mapped τ ρ σ' μ' σ μ) (MappedInst ρ σ') σ μ :=
  ⟨Mapped.mount, Mapped.update, Mapped.dispatch, Mapped.dispose⟩

instance {ρ σ' : Type} [Rooted ρ] : Rooted (MappedInst ρ σ') :=
  ⟨fun m => Rooted.first m.inner, fun m => Rooted.slot m.inner⟩

@[nospecialize] def mapped {σ μ σ' μ' τ ρ : Type} [PropsEq σ'] [m : Mount τ ρ σ' μ']
    (state : σ → σ') (msg : μ' → μ) (inner : Spec σ' μ' τ) : Spec σ μ (Mapped τ ρ σ' μ' σ μ) :=
  show BaseIO _ from return { inner := ← inner, eq := PropsEq.eq, m, state, msg }

inductive ShownArm (τ ρ : Type) where
  | empty
  | mounted (tpl : τ) (inst : ρ)

structure Switch (σ μ κ τ ρ : Type) where
  key   : σ → κ
  eq    : κ → κ → Bool
  pick  : κ → Nat
  m     : Mount τ ρ σ μ
  arms  : Array (BaseIO τ)
  blank : Option ((ρ → NodeId) × BaseIO τ) := none

structure Shown (κ τ ρ : Type) where
  key   : κ
  cur   : ShownArm τ ρ
  place : NodeId
  slot  : Nat
  tag   : Nat

namespace Switch
variable {σ μ κ τ ρ : Type}

@[nospecialize] private def mountAt (w : @& Switch σ μ κ τ ρ) (key : κ) (s : σ) (place : NodeId) (slot tag : Nat) :
    BaseIO (ShownArm τ ρ) := do
  let arm := w.pick key
  if h : arm < w.arms.size then
    let t ← w.arms[arm]
    return .mounted t (← w.m.mount t s place slot tag)
  else match w.blank with
    | some (_, b) => let t ← b; return .mounted t (← w.m.mount t s place slot tag)
    | none => return .empty

@[nospecialize] private def mount (w : @& Switch σ μ κ τ ρ) (s : σ) (place : NodeId) (slot tag : Nat) :
    BaseIO (Shown κ τ ρ) := do
  let key := w.key s
  return { key, cur := ← w.mountAt key s place slot tag, place, slot, tag }

@[nospecialize] private def updateSame (w : @& Switch σ μ κ τ ρ) (sh : Shown κ τ ρ) (s : σ) : BaseIO (Shown κ τ ρ) := do
  let { key, cur, place, slot, tag } := sh
  let cur ← match cur with
    | .mounted t i => pure (.mounted t (← w.m.update t i s))
    | .empty => pure .empty
  return { key, cur, place, slot, tag }

@[nospecialize] private def update (w : @& Switch σ μ κ τ ρ) (sh : Shown κ τ ρ) (s : σ) : BaseIO (Shown κ τ ρ) := do
  let key := w.key s
  if w.eq key sh.key then
    return ← match sh.cur with | .mounted .. => updateSame w sh s | .empty => pure sh
  let { cur, place, slot, tag, .. } := sh
  match w.blank, cur with
  | some (firstOf, _), .mounted t0 i0 =>
    let next ← w.mountAt key s ⟨(firstOf i0).raw ||| SIB⟩ slot tag
    w.m.dispose t0 i0 true
    return { key, cur := next, place, slot, tag }
  | _, _ =>
    if let .mounted t0 i0 := cur then w.m.dispose t0 i0 true
    return { key, cur := ← w.mountAt key s place slot tag, place, slot, tag }

@[nospecialize] private def dispatch (w : @& Switch σ μ κ τ ρ) (sh : @& Shown κ τ ρ) (slot : Nat) (ev : Ev) :
    BaseIO (Option μ) :=
  match sh.cur with | .mounted t i => w.m.dispatch t i slot ev | .empty => pure none

@[nospecialize] private def dispose (w : @& Switch σ μ κ τ ρ) (sh : @& Shown κ τ ρ) (detach : Bool) : BaseIO Unit := do
  if let .mounted t i := sh.cur then w.m.dispose t i detach

end Switch

instance {σ μ κ τ ρ : Type} : Mount (Switch σ μ κ τ ρ) (Shown κ τ ρ) σ μ :=
  ⟨Switch.mount, Switch.update, Switch.dispatch, Switch.dispose⟩

instance {κ τ ρ : Type} [Rooted ρ] : Rooted (Shown κ τ ρ) :=
  ⟨fun sh => match sh.cur with | .mounted _ i => Rooted.first i | .empty => NodeId.none, Shown.slot⟩

@[nospecialize] def switch {σ μ κ τ ρ : Type} [PropsEq κ] [m : Mount τ ρ σ μ] (key : σ → κ) (pick : κ → Nat)
    (arms : Array (Spec σ μ τ)) : Spec σ μ (Switch σ μ κ τ ρ) := show BaseIO _ from
  return { key, eq := PropsEq.eq, pick, m, arms := ← arms.mapM fun a => once (show BaseIO τ from a) }

@[nospecialize] def switchRooted {σ μ κ τ ρ : Type} [PropsEq κ] [m : Mount τ ρ σ μ] [r : Rooted ρ]
    (key : σ → κ) (pick : κ → Nat) (arms : Array (Spec σ μ τ)) (blank : Spec σ μ τ) :
    Spec σ μ (Switch σ μ κ τ ρ) := show BaseIO _ from
  return {
    key, eq := PropsEq.eq, pick, m
    arms := ← arms.mapM fun a => once (show BaseIO τ from a)
    blank := some (r.first, ← once (show BaseIO τ from blank))
  }

@[nospecialize, noinline] def showing {σ μ τ ρ : Type} [Mount τ ρ σ μ] (cond : σ → Bool) (body : Spec σ μ τ) :
    Spec σ μ (Switch σ μ Nat τ ρ) :=
  switch (fun s => if cond s then 0 else 1) id #[body]

@[nospecialize, noinline] def showHole {σ μ τ ρ : Type} [Mount τ ρ σ μ] (cond : σ → Bool) (body : Spec σ μ τ) :
    Spec σ μ (Erased σ μ) :=
  hole (showing cond body)

@[nospecialize, noinline] def showView {σ μ : Type} (cond : σ → Bool) (body : Unit → View σ μ) :
    Spec σ μ (Erased σ μ) :=
  hole (showing cond (Tpl.lazy body))

@[nospecialize, noinline] def switchViewHole {σ μ : Type} (pick : σ → Nat)
    (arms : Array (Unit → View σ μ)) : Spec σ μ (Erased σ μ) :=
  hole (switch pick id (arms.map Tpl.lazy))

@[nospecialize, noinline] def switchErasedHole {σ μ : Type} (pick : σ → Nat)
    (arms : Array (Spec σ μ (Erased σ μ))) : Spec σ μ (Erased σ μ) :=
  hole (switch pick id arms)

@[nospecialize, noinline] def keyedHole {σ μ κ τ ρ : Type} [PropsEq κ] [Mount τ ρ σ μ] (key : σ → κ)
    (body : Spec σ μ τ) : Spec σ μ (Erased σ μ) :=
  hole (switch key (fun _ => 0) #[body])

@[inline] private def move (node before : NodeId) : BaseIO Unit :=
  OpBuf.wireMove node.raw.toUInt32 before.raw.toUInt32

@[extern "shief_array_splice"] private opaque arraySplice {β : Type} (rows : Array β) (a ol : UInt32) (mid : Array β) (rev : Bool) : Array β

private partial def find (old tab : @& UInt32Array) (same : @& (Nat → Nat → Bool)) (mask h : UInt32) (i : Nat) (p : UInt32) : UInt32 :=
  let v := tab.uget p
  if v == 0 || (v != INVALID_ID && old.uget (v - 1) == h && same (v - 1).toNat i) then p
  else find old tab same mask h i ((p + 1) &&& mask)

private partial def pair (old new : @& UInt32Array) (same : @& (Nat → Nat → Bool)) (mask i : UInt32) (tab src : UInt32Array) : UInt32Array :=
  if i < new.size then
    let h := new.uget i
    let p := find old tab same mask h i.toNat (h &&& mask)
    let v := tab.uget p
    if v == 0 then pair old new same mask (i + 1) tab (src.push INVALID_ID)
    else pair old new same mask (i + 1) (tab.uset p INVALID_ID) (src.push (v - 1))
  else src

@[noinline] private def matchHashes (old new : @& UInt32Array) (same : @& (Nat → Nat → Bool)) : UInt32Array :=
  let tab := old.index
  pair old new same (tab.size - 1) 0 tab (.mkEmpty new.size)

structure Each (σ μ ω α β τ ρ : Type) where
  items    : σ → Array α
  outer    : σ → ω
  key      : Option ((α → α → Bool) × (α → Nat))
  make     : ω → α → β
  samePart : ω → ω → α → α → Bool
  eqOuter  : PropsEq ω
  eqItem   : PropsEq α
  m        : Mount τ ρ β μ
  r        : Rooted ρ
  row      : BaseIO τ

structure Rows (ω α ρ τ : Type) where
  row   : τ
  place : NodeId
  tag   : Nat
  seen  : Array α
  outer : ω
  rows  : Array ρ
  next  : Nat

section
variable {σ ω α β μ τ ρ : Type}

@[nospecialize] private partial def updateOuter (l : @& Each σ μ ω α β τ ρ) (t : @& τ)
    (ov v : @& ω) (items : @& Array α) (rows : Array ρ) (i : Nat) : BaseIO (Array ρ) := do
  if h : i < items.size ∧ i < rows.size then
    let x := items[i]
    let rows ← if l.samePart ov v x x then pure rows else rows.modifyM i (l.m.update t · (l.make v x))
    updateOuter l t ov v items rows (i + 1)
  else return rows

@[nospecialize] private partial def showWhile (l : @& Each σ μ ω α β τ ρ) (t : @& τ) (eqKey : @& Option (α → α → Bool))
    (ov v : @& ω) (still : Bool) (oldItems items : @& Array α) (rows : Array ρ) (o i : Nat) (back : Bool) (n : Nat) (acc : Nat := 0) :
    BaseIO (Array ρ × Nat) := do
  if h : acc < n ∧ o < oldItems.size ∧ i < items.size ∧ o < rows.size then
    let ox := oldItems[o]
    let nx := items[i]
    let rows ←
      if same ox nx then
        if still || l.samePart ov v ox nx then pure rows
        else rows.modifyM o (l.m.update t · (l.make v nx))
      else
        if let some eq := eqKey then
          if !eq ox nx then return (rows, acc)
        if l.eqItem.eq ox nx && (still || l.samePart ov v ox nx) then pure rows
        else rows.modifyM o (l.m.update t · (l.make v nx))
    if back then showWhile l t eqKey ov v still oldItems items rows (o - 1) (i - 1) back n (acc + 1)
    else showWhile l t eqKey ov v still oldItems items rows (o + 1) (i + 1) back n (acc + 1)
  else return (rows, acc)

@[nospecialize] private partial def mountRun (l : @& Each σ μ ω α β τ ρ) (t : @& τ) (v : @& ω) (items : @& Array α)
    (i hi : Nat) (before : NodeId) (slot tag : Nat) (out : Array ρ) : BaseIO (Array ρ) := do
  if h : i < hi ∧ i < items.size then
    let r ← l.m.mount t (l.make v items[i]) before slot tag
    mountRun l t v items (i + 1) hi before (slot + 1) tag (out.push r)
  else return out

@[nospecialize] private partial def disposeRun (l : @& Each σ μ ω α β τ ρ) (t : @& τ) (old : @& Array ρ) (lo hi : Nat) (detach : Bool) : BaseIO Unit := do
  if h : lo < hi ∧ lo < old.size then l.m.dispose t old[lo] detach; disposeRun l t old (lo + 1) hi detach

@[nospecialize] private partial def hashes (hashKey : @& (α → Nat)) (xs : @& Array α) (lo hi : Nat) (out : UInt32Array) : UInt32Array :=
  if h : lo < hi ∧ lo < xs.size then hashes hashKey xs (lo + 1) hi (out.push (hashKey xs[lo]).toUInt32) else out

@[nospecialize] private def pairKeys (eqKey : @& (α → α → Bool)) (hashKey : @& (α → Nat))
    (oldItems items : @& Array α) (a ol nl : Nat) : UInt32Array :=
  matchHashes (hashes hashKey oldItems a (a + ol) (.mkEmpty ol.toUInt32))
    (hashes hashKey items a (a + nl) (.mkEmpty nl.toUInt32))
    fun j i => match oldItems[a + j]?, items[a + i]? with
      | some ox, some nx => same ox nx || eqKey ox nx
      | _, _ => false

@[nospecialize] private def clearRun (l : @& Each σ μ ω α β τ ρ) (t : @& τ) (old : @& Array ρ) (anchor : NodeId) : BaseIO Unit := do
  let first := old[0]?.map l.r.first
  disposeRun l t old 0 old.size false
  if let some first := first then op 8; u32 first.raw.toUInt32; u32 anchor.raw.toUInt32

@[nospecialize] private def removeRun (l : @& Each σ μ ω α β τ ρ) (t : @& τ) (rows : Array ρ) (a ol : Nat) (anchor : NodeId) : BaseIO (Array ρ) := do
  if ol == rows.size then
    clearRun l t rows anchor
    return #[]
  disposeRun l t rows a (a + ol) true
  return arraySplice rows a.toUInt32 ol.toUInt32 #[] false

@[nospecialize] private partial def dropRest (l : @& Each σ μ ω α β τ ρ) (t : @& τ) (old : @& Array ρ) (a : Nat) (taken : @& UInt32Array) (k : UInt32) : BaseIO Unit := do
  if k < taken.size then
    if taken.uget k == 0 then
      if let some r := old[a + k.toNat]? then l.m.dispose t r true
    dropRest l t old a taken (k + 1)

private unsafe def takeAtImpl {α : Type} (xs : Array α) (i : Nat) (h : i < xs.size) : α × Array α :=
  let a := xs[i]
  (a, xs.set i (unsafeCast (0 : Nat)))

@[implemented_by takeAtImpl, inline]
private def takeAt {α : Type} (xs : Array α) (i : Nat) (h : i < xs.size) : α × Array α :=
  (xs[i], xs)

@[nospecialize, noinline] private partial def place (l : @& Each σ μ ω α β τ ρ) (t : @& τ)
    (ov v : @& ω) (still : Bool) (tag : Nat)
    (src keep : @& UInt32Array) (oldItems : @& Array α) (old : Array ρ) (items : @& Array α)
    (a : Nat) (p : UInt32) (before : NodeId) (slot : Nat) (out : Array ρ) : BaseIO (Array ρ × Array ρ × Nat) := do
  if p == 0 then return (out, old, slot)
  let p := p - 1
  let some nx := items[a + p.toNat]? | return (out, old, slot)
  let si := (src.uget p).toNat
  let oi := a + si
  if h : oi < old.size ∧ oi < oldItems.size then
    let (r, old) := takeAt old oi h.1
    let ox := oldItems[oi]'h.2
    let r ← if l.eqItem.eq ox nx && (still || l.samePart ov v ox nx) then pure r else l.m.update t r (l.make v nx)
    if keep.uget p == 0 then move (l.r.first r) before
    place l t ov v still tag src keep oldItems old items a p ((l.r.first r).like before) slot (out.push r)
  else
    let r ← l.m.mount t (l.make v nx) before slot tag
    place l t ov v still tag src keep oldItems old items a p ((l.r.first r).like before) (slot + 1) (out.push r)

@[nospecialize] private partial def keysMatch (eqKey : @& (α → α → Bool)) (oldItems items : @& Array α) (i hi : Nat) : Bool :=
  if h : i < hi ∧ i < oldItems.size ∧ i < items.size then
    (same oldItems[i] items[i] || eqKey oldItems[i] items[i]) && keysMatch eqKey oldItems items (i + 1) hi
  else true

@[nospecialize] private def updateOne (l : @& Each σ μ ω α β τ ρ) (t : @& τ)
    (ov v : @& ω) (still : Bool) (rows : Array ρ) (idx : Nat) (ox nx : @& α) : BaseIO (Array ρ) :=
  if l.eqItem.eq ox nx && (still || l.samePart ov v ox nx) then pure rows
  else rows.modifyM idx (l.m.update t · (l.make v nx))

@[nospecialize, noinline] private def reconcileMiddle (l : @& Each σ μ ω α β τ ρ) (t : @& τ)
    (eqKey : @& (α → α → Bool)) (hashKey : @& (α → Nat)) (ov v : @& ω) (still : Bool) (tag : Nat)
    (oldItems items : @& Array α) (rows : Array ρ) (a ol nl : Nat) (before : NodeId) (next : Nat) :
    BaseIO (Array ρ × Nat) := do
  let z := a + ol - 1
  if ol == nl && ol ≥ 2 then
    match oldItems[z]?, items[a]?, oldItems[a]?, items[z]? with
    | some oz, some na, some oa, some nz =>
      if (same oz na || eqKey oz na) && (same oa nz || eqKey oa nz) && keysMatch eqKey oldItems items (a + 1) z then
        let rs := rows.swapIfInBounds a z
        let rs ← updateOne l t ov v still rs a oz na
        let rs ← updateOne l t ov v still rs z oa nz
        let (rs, _) ← if ol > 2 then showWhile l t none ov v still oldItems items rs (a + 1) (a + 1) false (ol - 2) else pure (rs, 0)
        if let (some ra, some rz) := (rs[a]?, rs[z]?) then
          move (l.r.first ra) (l.r.first rz)
          move (l.r.first rz) before
        return (rs, next)
    | _, _, _, _ => pure ()
  let src := pairKeys eqKey hashKey oldItems items a ol nl
  let taken := src.taken ol.toUInt32
  if taken.size == 0 then
    if ol == rows.size then
      clearRun l t rows before
      return (← mountRun l t v items 0 nl before next tag (.mkEmpty nl), next + nl)
    disposeRun l t rows a (a + ol) true
  else
    dropRest l t rows a taken 0
  let (out, rows, next) ← place l t ov v still tag src src.lis oldItems rows items a nl.toUInt32 before next (.mkEmpty nl)
  return (arraySplice rows a.toUInt32 ol.toUInt32 out true, next)

@[nospecialize] private def Rows.update (l : @& Each σ μ ω α β τ ρ) (st : Rows ω α ρ τ)
    (items : Array α) (v : ω) (still : Bool) : BaseIO (Rows ω α ρ τ) := do
  let { row := t, place := anchor, tag, seen := oldItems, outer := ov, rows := old, next } := st
  let (rows, next) ←
    if same oldItems items then
      pure (← updateOuter l t ov v items old 0, next)
    else do
      let n := items.size
      let m := old.size
      let ends := min n m
      match l.key with
      | none =>
        let (rows, _) ← if ends == 0 then pure (old, 0) else showWhile l t none ov v still oldItems items old 0 0 false ends
        if n > m then pure (← mountRun l t v items m n anchor next tag rows, next + (n - m))
        else if n < m then pure (← removeRun l t rows n (m - n) anchor, if n == 0 then 0 else next)
        else pure (rows, next)
      | some (eqKey, hashKey) =>
        let eq? := some eqKey
        let (rows, a) ← if ends == 0 then pure (old, 0) else showWhile l t eq? ov v still oldItems items old 0 0 false ends
        if a == n && a == m then pure (rows, next)
        else do
          let (rows, e) ← if a == ends then pure (rows, 0) else showWhile l t eq? ov v still oldItems items rows (m - 1) (n - 1) true (ends - a)
          let (ol, nl) := (m - e - a, n - e - a)
          let before := if e > 0 then (rows[m - e]?.map (l.r.first · |>.like anchor)).getD anchor else anchor
          if ol == 0 then
            if a == m then pure (← mountRun l t v items a (a + nl) before next tag rows, next + nl)
            else pure (arraySplice rows a.toUInt32 0 (← mountRun l t v items a (a + nl) before next tag (.mkEmpty nl)) false, next + nl)
          else if nl == 0 then
            pure (← removeRun l t rows a ol anchor, if n == 0 then 0 else next)
          else
            reconcileMiddle l t eqKey hashKey ov v still tag oldItems items rows a ol nl before next
  return { row := t, place := anchor, tag, seen := items, outer := v, rows, next }

end

@[nospecialize] private partial def scanSlot {ρ : Type} [Rooted ρ] (rows : @& Array ρ) (slot i : Nat) : Option ρ :=
  if h : i < rows.size then
    let r := rows[i]
    if Rooted.slot r == slot then some r else scanSlot rows slot (i + 1)
  else none

@[nospecialize] private def findSlot {ρ : Type} [Rooted ρ] (rows : @& Array ρ) (slot : Nat) : Option ρ :=
  if h0 : 0 < rows.size then
    let i := slot - Rooted.slot rows[0]
    match rows[i]? with
    | some r => if Rooted.slot r == slot then some r else fromBack rows slot
    | none => fromBack rows slot
  else none
where
  @[inline] fromBack (rows : @& Array ρ) (slot : Nat) : Option ρ :=
    if h : 0 < rows.size then
      let j := rows.size - 1 - (Rooted.slot rows[rows.size - 1] - slot)
      match rows[j]? with
      | some r => if Rooted.slot r == slot then some r else scanSlot rows slot 0
      | none => scanSlot rows slot 0
    else none

namespace Each
variable {σ ω α β τ ρ μ : Type}

@[nospecialize] private def mount (l : @& Each σ μ ω α β τ ρ) (s : σ) (place : NodeId) (_slot tag : Nat) :
    BaseIO (Rows ω α ρ τ) := do
  let row ← l.row
  let xs := l.items s
  let v := l.outer s
  let rows ← mountRun l row v xs 0 xs.size place 0 tag (.mkEmpty xs.size)
  return { row, place, tag, seen := xs, outer := v, rows, next := xs.size }

@[nospecialize] private def update (l : @& Each σ μ ω α β τ ρ) (st : Rows ω α ρ τ) (s : σ) :
    BaseIO (Rows ω α ρ τ) :=
  let xs := l.items s
  let v := l.outer s
  let still := l.eqOuter.eq st.outer v
  if still && same st.seen xs then pure st else Rows.update l st xs v still

@[nospecialize] private def dispatch (l : @& Each σ μ ω α β τ ρ) (st : @& Rows ω α ρ τ) (slot : Nat) (ev : Ev) :
    BaseIO (Option μ) :=
  letI := l.r
  match findSlot st.rows slot with
  | some r => l.m.dispatch st.row r slot ev
  | none => pure none

@[nospecialize] private def dispose (l : @& Each σ μ ω α β τ ρ) (st : @& Rows ω α ρ τ) (detach : Bool) : BaseIO Unit :=
  if detach && st.rows.size > 0 then clearRun l st.row st.rows st.place
  else disposeRun l st.row st.rows 0 st.rows.size false

end Each

instance {σ ω α β τ ρ μ : Type} :
    Mount (Each σ μ ω α β τ ρ) (Rows ω α ρ τ) σ μ :=
  ⟨Each.mount, Each.update, Each.dispatch, Each.dispose⟩

@[nospecialize, noinline] def keyBy {α κ : Type} [BEq κ] [Hashable κ] (key : α → κ) : (α → α → Bool) × (α → Nat) :=
  (fun a b => key a == key b, fun a => ((hash (key a)).toUInt32 &&& 0x3FFF_FFFF).toNat)

@[nospecialize] def listWith {σ μ ω α β τ ρ : Type} [eqOuter : PropsEq ω] [eqItem : PropsEq α] [m : Mount τ ρ β μ] [r : Rooted ρ]
    (items : σ → Array α) (key : Option ((α → α → Bool) × (α → Nat))) (outer : σ → ω)
    (make : ω → α → β) (samePart : ω → ω → α → α → Bool) (row : Spec β μ τ) :
    Spec σ μ (Each σ μ ω α β τ ρ) := show BaseIO _ from
  return { items, outer, key, make, samePart, eqOuter, eqItem, m, r, row := ← once row }

@[nospecialize, noinline] def list {σ μ α τ ρ : Type} [PropsEq α] [Mount τ ρ α μ] [Rooted ρ]
    (items : σ → Array α) (key : Option ((α → α → Bool) × (α → Nat))) (row : Spec α μ τ) :
    Spec σ μ (Each σ μ Unit α α τ ρ) :=
  listWith items key (fun _ => ()) (fun _ x => x) (fun _ _ _ _ => true) row

@[nospecialize, noinline] def listHole {σ μ α τ ρ : Type} [PropsEq α] [Mount τ ρ α μ] [Rooted ρ]
    (items : σ → Array α) (key : Option ((α → α → Bool) × (α → Nat))) (row : Spec α μ τ) : Spec σ μ (Erased σ μ) :=
  hole (list items key row)

@[nospecialize, noinline] def listViewHole {σ μ α : Type} [PropsEq α]
    (items : σ → Array α) (key : Option ((α → α → Bool) × (α → Nat))) (row : Unit → View α μ) : Spec σ μ (Erased σ μ) :=
  hole (list items key (Tpl.lazy row))

@[nospecialize, noinline] def listWithHole {σ μ ω α β τ ρ : Type} [PropsEq ω] [PropsEq α] [Mount τ ρ β μ] [Rooted ρ]
    (items : σ → Array α) (key : Option ((α → α → Bool) × (α → Nat))) (outer : σ → ω)
    (make : ω → α → β) (samePart : ω → ω → α → α → Bool) (row : Spec β μ τ) : Spec σ μ (Erased σ μ) :=
  hole (listWith items key outer make samePart row)

@[nospecialize, noinline] def listWithViewHole {σ μ ω α β : Type} [PropsEq ω] [PropsEq α]
    (items : σ → Array α) (key : Option ((α → α → Bool) × (α → Nat))) (outer : σ → ω)
    (make : ω → α → β) (samePart : ω → ω → α → α → Bool) (row : Unit → View β μ) : Spec σ μ (Erased σ μ) :=
  hole (listWith items key outer make samePart (Tpl.lazy row))

initialize nextCall : IO.Ref Nat ← IO.mkRef 1

abbrev Env := Array (Nat × BaseIO Unit)

def Env.set (env : Env) (id : Nat) (put : BaseIO Unit) : Env :=
  match env.findIdx? (·.1 == id) with
  | some i => env.set! i (id, put)
  | none => env.push (id, put)

initialize ambient : IO.Ref Env ← IO.mkRef #[]

abbrev REPLY : UInt32 := 0x8000_0000

structure Hooks (χ ν : Type) where
  pull    : Option (χ → BaseIO χ) := none
  before  : Option (Option ν → χ → χ → BaseIO χ) := none
  mounted : Option (Nat → χ → BaseIO Unit) := none
  after   : Option (Nat → Option ν → χ → χ → BaseIO Unit) := none
  reply   : Option (UInt32 → Ev → BaseIO (Option ν)) := none
  stop    : Option (Nat → χ → BaseIO Unit) := none

namespace Hooks
variable {χ ν : Type}

@[nospecialize] def onPull (h : Hooks χ ν) (f : χ → BaseIO χ) : Hooks χ ν :=
  { h with pull := some <| match h.pull with | none => f | some g => fun x => g x >>= f }

@[nospecialize] def onBefore (h : Hooks χ ν) (f : Option ν → χ → χ → BaseIO χ) : Hooks χ ν :=
  { h with before := some <| match h.before with | none => f | some g => fun m o n => do f m o (← g m o n) }

@[nospecialize] def onMounted (h : Hooks χ ν) (f : Nat → χ → BaseIO Unit) : Hooks χ ν :=
  { h with mounted := some <| match h.mounted with | none => f | some g => fun b x => do g b x; f b x }

@[nospecialize] def onAfter (h : Hooks χ ν) (f : Nat → Option ν → χ → χ → BaseIO Unit) : Hooks χ ν :=
  { h with after := some <| match h.after with | none => f | some g => fun b m o n => do g b m o n; f b m o n }

@[nospecialize] def onReply (h : Hooks χ ν) (f : UInt32 → Ev → BaseIO (Option ν)) : Hooks χ ν :=
  { h with reply := some <| match h.reply with
    | none => f
    | some g => fun id ev => do match ← g id ev with | some m => pure (some m) | none => f id ev }

@[nospecialize] def onStop (h : Hooks χ ν) (f : Nat → χ → BaseIO Unit) : Hooks χ ν :=
  { h with stop := some <| match h.stop with | none => f | some g => fun b x => do g b x; f b x }

end Hooks

inductive Wire (χ ν : Type) where
  | empty
  | one (run : Env → BaseIO Unit → χ × Hooks χ ν → BaseIO (χ × Hooks χ ν))
  | seq (a b : Wire χ ν)

namespace Wire
instance {χ ν : Type} : EmptyCollection (Wire χ ν) := ⟨.empty⟩
instance {χ ν : Type} : Inhabited (Wire χ ν) := ⟨.empty⟩
instance {χ ν : Type} : Append (Wire χ ν) := ⟨fun a b => match a, b with
  | .empty, b => b | a, .empty => a | a, b => .seq a b⟩

@[nospecialize] def start {χ ν : Type} (env : Env) (wake : BaseIO Unit) :
    Wire χ ν → χ × Hooks χ ν → BaseIO (χ × Hooks χ ν)
  | .empty, a => pure a
  | .one f, a => f env wake a
  | .seq x y, a => do start env wake y (← start env wake x a)

@[nospecialize] def before {χ ν : Type} (f : Option ν → χ → χ → BaseIO χ) : Wire χ ν :=
  .one fun _ _ (x, hs) => pure (x, hs.onBefore f)
end Wire

structure Component (π σ ν μ : Type) where
  init   : π → σ
  update : ν → π → σ → σ := fun _ _ s => s
  emit   : ν → π → σ → Option μ := fun _ _ _ => none
  view   : View (π × σ) ν
  on     : Wire (π × σ) ν := ∅

instance {π σ ν μ : Type} [Inhabited σ] : Inhabited (Component π σ ν μ) :=
  ⟨{ init := fun _ => default, view := default }⟩

structure Machine (π χ ν μ : Type) where
  init    : π → χ
  given   : π → χ → χ := fun _ x => x
  update  : ν → χ → χ
  emit    : ν → χ → Option μ := fun _ _ => none
  view    : View χ ν
  on      : Wire χ ν := ∅

structure App (σ μ : Type) where
  init   : σ
  update : μ → σ → σ
  view   : View σ μ
  on     : Wire σ μ := ∅

@[nospecialize] def Component.toMachine {π σ ν μ : Type} [PropsEq π] (c : Component π σ ν μ) :
    Machine π (π × σ) ν μ where
  view := c.view
  init p := (p, c.init p)
  given p x := if PropsEq.eq x.1 p then x else (p, x.2)
  update m x := let s := c.update m x.1 x.2; if same s x.2 then x else (x.1, s)
  emit m x := c.emit m x.1 x.2
  on := c.on

structure Comp (π χ ν μ : Type) where
  k : Machine π χ ν μ
  t : Tpl χ ν

structure Cell (χ ν : Type) where
  inst  : Inst χ ν
  hooks : Option (Hooks χ ν) := none
  env   : Env := #[]

structure Running (π χ ν : Type) where
  base : NodeId
  slot : Nat
  last : π
  cell : IO.Ref (Cell χ ν)

namespace Cell
variable {π χ ν μ : Type} (cell : @& IO.Ref (Cell χ ν))

@[noinline] private def step (t : @& Tpl χ ν) (m : Option ν) (old new : χ) : BaseIO Unit := do
  let st ← cell.get
  let hooks := st.hooks
  let base := st.inst.base.raw
  let outer ← ambient.get
  let swapEnv := !same outer st.env
  if swapEnv then ambient.set st.env
  let new ← match hooks with
    | some h => match h.before with | some f => f m old new | none => pure new
    | none => pure new
  modifyRef cell fun st => do
    let { inst, hooks, env } := st
    return { inst := ← inst.update t new, hooks, env }
  if let some h := hooks then
    if let some f := h.after then f base m old new
  if swapEnv then ambient.set outer

@[noinline] private def refresh (k : @& Machine π χ ν μ) (t : @& Tpl χ ν) (p : Option π) : BaseIO Unit := do
  let st ← cell.get
  let old := st.inst.last
  let mut x ← match p with
    | some p =>
      let x := k.given p old
      if same x old then return
      pure x
    | none => pure old
  if let some h := st.hooks then
    if let some f := h.pull then x ← f x
  if same x old then return
  step cell t none old x

@[noinline] private def dispatch (k : @& Machine π χ ν μ) (t : @& Tpl χ ν) (ev : Ev) : BaseIO (Option μ) := do
  let st ← cell.get
  let tag ← In.levelTag
  let m ← if tag &&& REPLY == 0 then st.inst.dispatch t ev
    else match st.hooks with
      | some h => match h.reply with | some r => r (tag ^^^ REPLY) ev | none => pure none
      | none => pure none
  let some msg := m | return none
  let old := st.inst.last
  step cell t m old (k.update msg old)
  return k.emit msg old

@[noinline] private def dispose (t : @& Tpl χ ν) (detach : Bool) : BaseIO Unit := do
  let st ← cell.get
  if let some h := st.hooks then
    if let some f := h.stop then f st.inst.base.raw st.inst.last
  st.inst.dispose t detach

@[noinline] private def mount (k : Machine π χ ν μ) (t : Tpl χ ν) (p : π) (place : NodeId) (slot tag : Nat) :
    BaseIO (Running π χ ν) := do
  let x := k.init p
  let cell ← IO.mkRef { inst := ⟨NodeId.none, slot, x, emptyCache, #[]⟩ : Cell χ ν }
  let outer ← ambient.get
  let (x, hooks) ← match k.on with
    | .empty => pure (x, none)
    | w => do let (x, h) ← w.start outer (refresh cell k t none) (x, {}); pure (x, some h)
  let env ← ambient.get
  let inst ← Inst.mount t x place slot tag
  cell.set { inst, hooks, env }
  ambient.set outer
  if let some h := hooks then
    if let some f := h.mounted then f inst.base.raw x
  return { base := inst.base, slot, last := p, cell }

end Cell

instance {π χ ν μ : Type} : Mount (Comp π χ ν μ) (Running π χ ν) π μ where
  mount c := Cell.mount c.k c.t
  update c r p := if same r.last p then pure r else do Cell.refresh r.cell c.k c.t (some p); return { r with last := p }
  dispatch c r _ ev := Cell.dispatch r.cell c.k c.t ev
  dispose c r := Cell.dispose r.cell c.t

instance {π χ ν : Type} : Rooted (Running π χ ν) := ⟨Running.base, Running.slot⟩

@[nospecialize] def Machine.spec {π χ ν μ : Type} (m : Unit → Machine π χ ν μ) : Spec π μ (Comp π χ ν μ) :=
  show BaseIO _ from do let k := m (); return { k, t := ← compile k.view }

@[nospecialize] def Component.spec {π σ ν μ : Type} [PropsEq π] (c : Unit → Component π σ ν μ) :
    Spec π μ (Comp π (π × σ) ν μ) :=
  Machine.spec fun _ => (c ()).toMachine

class IntoSpec (α : Type) (σ μ τ : outParam Type) where
  toSpec : (Unit → α) → Spec σ μ τ

instance {σ μ : Type} : IntoSpec (View σ μ) σ μ (Tpl σ μ) := ⟨Tpl.lazy⟩
instance {π σ ν μ : Type} [PropsEq π] : IntoSpec (Component π σ ν μ) π μ (Comp π (π × σ) ν μ) := ⟨Component.spec⟩
instance {π χ ν μ : Type} : IntoSpec (Machine π χ ν μ) π μ (Comp π χ ν μ) := ⟨Machine.spec⟩
instance {σ μ τ : Type} : IntoSpec (Spec σ μ τ) σ μ τ := ⟨fun f => show BaseIO _ from f ()⟩

@[nospecialize, noinline] def mountMapped {σ μ σ' μ' α τ ρ : Type} [PropsEq σ'] [IntoSpec α σ' μ' τ] [Mount τ ρ σ' μ']
    (state : σ → σ') (msg : μ' → μ) (target : Unit → α) : Spec σ μ (Mapped τ ρ σ' μ' σ μ) :=
  mapped state msg (IntoSpec.toSpec target)

@[nospecialize, noinline] def mountUnitSpec {σ μ α τ ρ : Type} [IntoSpec α Unit μ τ] [Mount τ ρ Unit μ]
    (target : Unit → α) : Spec σ μ (Mapped τ ρ Unit μ σ μ) :=
  mapped (fun _ => ()) id (IntoSpec.toSpec target)

@[nospecialize, noinline] def mountHole {σ μ σ' μ' α τ ρ : Type} [PropsEq σ'] [IntoSpec α σ' μ' τ] [Mount τ ρ σ' μ']
    (state : σ → σ') (msg : μ' → μ) (target : Unit → α) : Spec σ μ (Erased σ μ) :=
  hole (mapped state msg (IntoSpec.toSpec target))

@[nospecialize, noinline] def mountDirect {σ μ α τ ρ : Type} [IntoSpec α σ μ τ] [Mount τ ρ σ μ]
    (target : Unit → α) : Spec σ μ (Erased σ μ) :=
  hole (IntoSpec.toSpec target)

@[nospecialize, noinline] def mountUnit {σ μ α τ ρ : Type} [IntoSpec α Unit μ τ] [Mount τ ρ Unit μ]
    (target : Unit → α) : Spec σ μ (Erased σ μ) :=
  hole (mapped (fun _ => ()) id (IntoSpec.toSpec target))

@[nospecialize, noinline] def viewUnit {σ μ : Type} (v : Unit → View Unit μ) : Spec σ μ (Erased σ μ) :=
  hole (mapped (fun _ => ()) id (Tpl.lazy v))

@[nospecialize, noinline] def viewDirect {σ μ : Type} (v : Unit → View σ μ) : Spec σ μ (Erased σ μ) :=
  hole (Tpl.lazy v)

@[nospecialize, noinline] def viewHole {σ μ σ' μ' : Type} [PropsEq σ']
    (state : σ → σ') (msg : μ' → μ) (v : Unit → View σ' μ') : Spec σ μ (Erased σ μ) :=
  hole (mapped state msg (Tpl.lazy v))

@[nospecialize, noinline] def viewHoleId {σ μ σ' : Type} [PropsEq σ']
    (state : σ → σ') (v : Unit → View σ' μ) : Spec σ μ (Erased σ μ) :=
  hole (mapped state id (Tpl.lazy v))

@[nospecialize, noinline] def viewUnitSpec {σ μ : Type} (v : Unit → View Unit μ) :
    Spec σ μ (Mapped (Tpl Unit μ) (Inst Unit μ) Unit μ σ μ) :=
  mapped (fun _ => ()) id (Tpl.lazy v)

@[nospecialize, noinline] def viewMapped {σ μ σ' μ' : Type} [PropsEq σ']
    (state : σ → σ') (msg : μ' → μ) (v : Unit → View σ' μ') :
    Spec σ μ (Mapped (Tpl σ' μ') (Inst σ' μ') σ' μ' σ μ) :=
  mapped state msg (Tpl.lazy v)

@[nospecialize, noinline] def viewMappedId {σ μ σ' : Type} [PropsEq σ']
    (state : σ → σ') (v : Unit → View σ' μ) :
    Spec σ μ (Mapped (Tpl σ' μ) (Inst σ' μ) σ' μ σ μ) :=
  mapped state id (Tpl.lazy v)

@[nospecialize, noinline] def compUnit {σ μ σc ν : Type} (c : Unit → Component Unit σc ν μ) : Spec σ μ (Erased σ μ) :=
  hole (mapped (fun _ => ()) id (Component.spec c))

@[nospecialize, noinline] def compDirect {σ μ σc ν : Type} [PropsEq σ]
    (c : Unit → Component σ σc ν μ) : Spec σ μ (Erased σ μ) :=
  hole (Component.spec c)

@[nospecialize, noinline] def compHole {σ μ π σc ν μ' : Type} [PropsEq π]
    (props : σ → π) (msg : μ' → μ) (c : Unit → Component π σc ν μ') : Spec σ μ (Erased σ μ) :=
  hole (mapped props msg (Component.spec c))

@[nospecialize, noinline] def compHoleId {σ μ π σc ν : Type} [PropsEq π]
    (props : σ → π) (c : Unit → Component π σc ν μ) : Spec σ μ (Erased σ μ) :=
  hole (mapped props id (Component.spec c))

@[nospecialize, noinline] def compUnitSpec {σ μ σc ν : Type} (c : Unit → Component Unit σc ν μ) :
    Spec σ μ (Mapped (Comp Unit (Unit × σc) ν μ) (Running Unit (Unit × σc) ν) Unit μ σ μ) :=
  mapped (fun _ => ()) id (Component.spec c)

@[nospecialize, noinline] def compMapped {σ μ π σc ν μ' : Type} [PropsEq π]
    (props : σ → π) (msg : μ' → μ) (c : Unit → Component π σc ν μ') :
    Spec σ μ (Mapped (Comp π (π × σc) ν μ') (Running π (π × σc) ν) π μ' σ μ) :=
  mapped props msg (Component.spec c)

@[nospecialize, noinline] def compMappedId {σ μ π σc ν : Type} [PropsEq π]
    (props : σ → π) (c : Unit → Component π σc ν μ) :
    Spec σ μ (Mapped (Comp π (π × σc) ν μ) (Running π (π × σc) ν) π μ σ μ) :=
  mapped props id (Component.spec c)

initialize onInit : IO.Ref (NodeId → BaseIO Unit) ← IO.mkRef fun _ => pure ()
initialize onEvent : IO.Ref (Ev → Bool → BaseIO Unit) ← IO.mkRef fun _ _ => pure ()

@[noinline] private def App.runPlain {σ μ : Type} (init : σ) (update : μ → σ → σ) (view : View σ μ) (css : String) :
    BaseIO Unit :=
  onInit.set fun root => do
    unless css.isEmpty do op 12; str css
    let t ← compile view
    let r ← IO.mkRef (← Inst.mount t init ⟨root.raw ||| PARENT⟩ 0 0)
    OpBuf.flush
    onEvent.set fun ev more => do
      discard In.routeNext
      let m ← Inst.dispatch t (← r.get) ev
      if let some m := m then
        modifyRef r fun i => Inst.update t i (update m i.last)
      unless more do OpBuf.flush

@[noinline] private def App.runWired {σ μ : Type} (app : App σ μ) (css : String) : BaseIO Unit :=
  onInit.set fun root => do
    unless css.isEmpty do op 12; str css
    let k : Machine Unit σ μ Empty := { init := fun _ => app.init, update := app.update, view := app.view, on := app.on }
    let c : Comp Unit σ μ Empty := { k, t := ← compile app.view }
    let r ← Mount.mount c () ⟨root.raw ||| PARENT⟩ 0 0
    OpBuf.flush
    onEvent.set fun ev more => do
      discard In.routeNext
      discard <| Mount.dispatch c r 0 ev
      unless more do OpBuf.flush

@[inline] def App.run {σ μ : Type} (app : App σ μ) (css : String := "") : BaseIO Unit :=
  match app.on with
  | .empty => App.runPlain app.init app.update app.view css
  | _ => App.runWired app css

@[export shief_lean_init]
def leanInit (root : UInt32) : BaseIO Unit := do (← onInit.get) ⟨root.toNat⟩

@[export shief_lean_dispatch_event]
def leanDispatch (ev : Ev) (more : Bool) : BaseIO Unit := do (← onEvent.get) ev more

end Shief

