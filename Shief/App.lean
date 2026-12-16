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
instance : Value UInt32 := ⟨OpBuf.wireValU32⟩
instance : Value Bool := ⟨OpBuf.wireValBool⟩
instance : Value Float := ⟨OpBuf.wireValF64⟩
instance : Value Int32 := ⟨fun n => OpBuf.wireValF64 n.toFloat⟩
instance : Value Nat := ⟨fun n => if n < 0x100000000 then OpBuf.wireValU32 n.toUInt32 else OpBuf.wireValF64 n.toFloat⟩
instance {α : Type} [Value α] : Value (Option α) := ⟨fun | none => u32 4 | some v => Value.write v⟩
instance : Value Unit := ⟨fun _ => u32 4⟩
instance {α : Type} [Value α] : Value (Array α) := ⟨fun xs => do u32 6; u32 xs.size.toUInt32; xs.forM Value.write⟩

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

@[inline] def Arg.strAt (xs : Array Arg) (i : Nat) : String := match xs[i]? with | some (.str s) => s | _ => ""
@[inline] def Arg.numAt (xs : Array Arg) (i : Nat) : Float := match xs[i]? with | some (.num v) => v | _ => 0

namespace Ev
@[noinline] def readStr (e : Ev) (name : @& String) : String := Arg.strAt (e.read name) 0
@[noinline] def readNum (e : Ev) (name : @& String) : Float := Arg.numAt (e.read name) 0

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

@[inline] def patchBind {α : Type} [Value α] (tid base bind : UInt32) (v : α) : BaseIO Unit := do
  OpBuf.wireSet tid base bind; Value.write v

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

structure View (σ μ : Type) where
  spec     : String
  nodes    : UInt32
  hasUses  : Bool := false
  hasBinds : Bool := true
  mount    : σ → BaseIO Unit
  patch    : σ → σ → UInt32 → UInt32 → BaseIO Unit
  handlers : Array (σ → Ev → Option μ)
  lists    : Array (Nat × Spec σ μ (Erased σ μ))

instance {σ μ : Type} : Inhabited (View σ μ) :=
  ⟨{ spec := "0\x1f0\x1f\x1f\x1f<!---->", nodes := 1, hasBinds := false, mount := fun _ => pure ()
     patch := fun _ _ _ _ => pure (), handlers := #[], lists := #[] }⟩

structure Tpl (σ μ : Type) where
  id    : UInt32
  view  : View σ μ
  holes : Array (Nat × Erased σ μ)

initialize nextTpl : IO.Ref UInt32 ← IO.mkRef 0

def compile {σ μ : Type} (v : View σ μ) : BaseIO (Tpl σ μ) := do
  let id ← nextTpl.modifyGet fun n => (n, n + 1)
  op 1; u32 id; str v.spec
  let mut holes := Array.mkEmpty v.lists.size
  for (k, hole) in v.lists do holes := holes.push (k, ← show BaseIO _ from hole)
  return { id, view := v, holes }

@[extern "shief_ptr_eq"] opaque same {α : Type} (a b : @& α) : Bool

class PropsEq (α : Type) where
  eq : α → α → Bool

@[inline] instance (priority := low) {α : Type} : PropsEq α := ⟨same⟩
@[inline] instance (priority := default) {α : Type} [BEq α] : PropsEq α := ⟨fun a b => same a b || a == b⟩
@[inline] instance (priority := high) {α β : Type} [PropsEq α] [PropsEq β] : PropsEq (α × β) :=
  ⟨fun a b => same a b || (PropsEq.eq a.1 b.1 && PropsEq.eq a.2 b.2)⟩
@[inline] instance (priority := high) {α : Type} [PropsEq α] : PropsEq (Option α) :=
  ⟨fun | some a, some b => PropsEq.eq a b | none, none => true | _, _ => false⟩
@[inline] instance (priority := high) : PropsEq UInt8 := ⟨(· == ·)⟩
@[inline] instance (priority := high) : PropsEq UInt16 := ⟨(· == ·)⟩
@[inline] instance (priority := high) : PropsEq UInt32 := ⟨(· == ·)⟩
@[inline] instance (priority := high) : PropsEq UInt64 := ⟨(· == ·)⟩
@[inline] instance (priority := high) : PropsEq Int32 := ⟨(· == ·)⟩
@[inline] instance (priority := high) : PropsEq Nat := ⟨(· == ·)⟩
@[inline] instance (priority := high) : PropsEq Bool := ⟨(· == ·)⟩
@[inline] instance (priority := high) : PropsEq Char := ⟨(· == ·)⟩
@[inline] instance (priority := high) : PropsEq Float := ⟨(· == ·)⟩
@[inline] instance (priority := high) : PropsEq String := ⟨(· == ·)⟩

@[inline] def PropsEq.on {α β : Type} [PropsEq β] (f : α → β) (o n : α) : Bool := PropsEq.eq (f o) (f n)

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
  if t.view.hasBinds then t.view.mount s
  let baseNat := base.toNat
  if t.holes.isEmpty then return { base := ⟨baseNat⟩, slot, last := s, lists := #[] }
  let mut lists := Array.mkEmpty t.holes.size
  for (k, mountList) in t.holes do
    lists := lists.push (← mountList ⟨baseNat + k⟩ lists.size s)
  return { base := ⟨baseNat⟩, slot, last := s, lists }

@[noinline] private def updateBody (t : @& Tpl σ μ) (i : Inst σ μ) (s : σ) : BaseIO (Inst σ μ) := do
  let { base, slot, last, lists } := i
  if t.view.hasBinds then t.view.patch last s t.id base.raw.toUInt32
  let lists ← if lists.isEmpty then pure lists else updateLists lists s 0
  return { base, slot, last := s, lists }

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
    return (t.view.handlers[tag.toNat]?).bind (· i.last ev)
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

structure MappedInst (ρ σ' σ : Type) where
  inner : ρ
  proj  : σ'
  last  : σ

namespace Mapped
variable {τ ρ σ' μ' σ μ : Type}

@[nospecialize] private def mount (m : @& Mapped τ ρ σ' μ' σ μ) (s : σ) (place : NodeId) (slot tag : Nat) :
    BaseIO (MappedInst ρ σ' σ) := do
  let s' := m.state s
  return { inner := ← m.m.mount m.inner s' place slot tag, proj := s', last := s }

@[nospecialize] private def update (m : @& Mapped τ ρ σ' μ' σ μ) (mi : MappedInst ρ σ' σ) (s : σ) :
    BaseIO (MappedInst ρ σ' σ) := do
  if same mi.last s then return mi
  let s' := m.state s
  if m.eq mi.proj s' then return { mi with last := s }
  return { inner := ← m.m.update m.inner mi.inner s', proj := s', last := s }

@[nospecialize] private def dispatch (m : @& Mapped τ ρ σ' μ' σ μ) (mi : @& MappedInst ρ σ' σ) (slot : Nat) (ev : Ev) :
    BaseIO (Option μ) := do
  return (← m.m.dispatch m.inner mi.inner slot ev).map m.msg

@[nospecialize] private def dispose (m : @& Mapped τ ρ σ' μ' σ μ) (mi : @& MappedInst ρ σ' σ) (detach : Bool) : BaseIO Unit :=
  m.m.dispose m.inner mi.inner detach

end Mapped

instance {τ ρ σ' μ' σ μ : Type} :
    Mount (Mapped τ ρ σ' μ' σ μ) (MappedInst ρ σ' σ) σ μ :=
  ⟨Mapped.mount, Mapped.update, Mapped.dispatch, Mapped.dispose⟩

instance {ρ σ' σ : Type} [Rooted ρ] : Rooted (MappedInst ρ σ' σ) :=
  ⟨fun m => Rooted.first m.inner, fun m => Rooted.slot m.inner⟩

@[nospecialize] def mapped {σ μ σ' μ' τ ρ : Type} [PropsEq σ'] [m : Mount τ ρ σ' μ']
    (state : σ → σ') (msg : μ' → μ) (inner : Spec σ' μ' τ) : Spec σ μ (Mapped τ ρ σ' μ' σ μ) :=
  show BaseIO _ from return { inner := ← inner, eq := PropsEq.eq, m, state, msg }

structure Switch (σ μ κ τ ρ : Type) where
  key  : σ → κ
  eq   : κ → κ → Bool
  pick : κ → Nat
  m    : Mount τ ρ σ μ
  arms : Array τ

structure Shown (κ ρ : Type) where
  key   : κ
  arm   : Nat
  inst  : Option ρ
  place : NodeId
  tag   : Nat

namespace Switch
variable {σ μ κ τ ρ : Type}

@[nospecialize] private def mountArm (w : @& Switch σ μ κ τ ρ) (key : κ) (s : σ) (place : NodeId) (tag : Nat) : BaseIO (Shown κ ρ) := do
  let arm := w.pick key
  return { key, arm, place, tag, inst := ← w.arms[arm]?.mapM fun t => w.m.mount t s place 0 tag }

@[nospecialize] private def updateSame (w : @& Switch σ μ κ τ ρ) (sh : Shown κ ρ) (s : σ) : BaseIO (Shown κ ρ) := do
  let { key, arm, inst, place, tag } := sh
  let inst ← match inst, w.arms[arm]? with
    | some i, some t => pure (some (← w.m.update t i s))
    | inst, _ => pure inst
  return { key, arm, inst, place, tag }

@[nospecialize] private def update (w : @& Switch σ μ κ τ ρ) (sh : Shown κ ρ) (s : σ) : BaseIO (Shown κ ρ) := do
  let key := w.key s
  if same key sh.key || w.eq key sh.key then
    if sh.inst.isSome then updateSame w sh s else return sh
  else
    let { arm, inst, place, tag, .. } := sh
    if let (some i, some t) := (inst, w.arms[arm]?) then w.m.dispose t i true
    w.mountArm key s place tag

@[nospecialize] private def dispatch (w : @& Switch σ μ κ τ ρ) (sh : @& Shown κ ρ) (slot : Nat) (ev : Ev) : BaseIO (Option μ) := do
  match sh.inst, w.arms[sh.arm]? with | some i, some t => w.m.dispatch t i slot ev | _, _ => pure none

@[nospecialize] private def dispose (w : @& Switch σ μ κ τ ρ) (sh : @& Shown κ ρ) (detach : Bool) : BaseIO Unit := do
  if let (some i, some t) := (sh.inst, w.arms[sh.arm]?) then w.m.dispose t i detach

end Switch

instance {σ μ κ τ ρ : Type} : Mount (Switch σ μ κ τ ρ) (Shown κ ρ) σ μ :=
  ⟨fun w s place _ tag => w.mountArm (w.key s) s place tag, Switch.update, Switch.dispatch, Switch.dispose⟩

@[nospecialize] def switch {σ μ κ τ ρ : Type} [BEq κ] [m : Mount τ ρ σ μ] (key : σ → κ) (pick : κ → Nat) (arms : Array (Spec σ μ τ)) :
    Spec σ μ (Switch σ μ κ τ ρ) :=
  show BaseIO _ from return { key, eq := (· == ·), pick, m, arms := ← arms.mapM (show BaseIO τ from ·) }

@[nospecialize] def showing {σ μ τ ρ : Type} [Mount τ ρ σ μ] (cond : σ → Bool) (body : Spec σ μ τ) : Spec σ μ (Switch σ μ Nat τ ρ) :=
  switch (fun s => if cond s then 0 else 1) id #[body]

structure RowSwitch (σ μ κ τ ρ : Type) where
  key   : σ → κ
  eq    : κ → κ → Bool
  pick  : κ → Nat
  m     : Mount τ ρ σ μ
  r     : Rooted ρ
  arms  : Array (BaseIO τ)
  blank : BaseIO τ

structure RowShown (κ τ ρ : Type) where
  key  : κ
  tpl  : τ
  inst : ρ
  slot : Nat
  tag  : Nat

namespace RowSwitch
variable {σ μ κ τ ρ : Type}

@[noinline] private def armAt (w : @& RowSwitch σ μ κ τ ρ) (arm : Nat) : BaseIO τ :=
  if h : arm < w.arms.size then w.arms[arm] else w.blank

@[nospecialize] private def mount (w : @& RowSwitch σ μ κ τ ρ) (s : σ) (place : NodeId) (slot tag : Nat) :
    BaseIO (RowShown κ τ ρ) := do
  let key := w.key s
  let tpl ← w.armAt (w.pick key)
  return { key, tpl, slot, tag, inst := ← w.m.mount tpl s place slot tag }

@[nospecialize] private def update (w : @& RowSwitch σ μ κ τ ρ) (sh : RowShown κ τ ρ) (s : σ) : BaseIO (RowShown κ τ ρ) := do
  let { key := oldKey, tpl, inst, slot, tag } := sh
  let key := w.key s
  if same key oldKey || w.eq key oldKey then
    return { key := oldKey, tpl, inst := ← w.m.update tpl inst s, slot, tag }
  let tpl' ← w.armAt (w.pick key)
  let next ← w.m.mount tpl' s ⟨(w.r.first inst).raw ||| SIB⟩ slot tag
  w.m.dispose tpl inst true
  return { key, tpl := tpl', inst := next, slot, tag }

@[nospecialize] private def dispatch (w : @& RowSwitch σ μ κ τ ρ) (sh : @& RowShown κ τ ρ) (slot : Nat) (ev : Ev) :
    BaseIO (Option μ) :=
  w.m.dispatch sh.tpl sh.inst slot ev

@[nospecialize] private def dispose (w : @& RowSwitch σ μ κ τ ρ) (sh : @& RowShown κ τ ρ) (detach : Bool) : BaseIO Unit :=
  w.m.dispose sh.tpl sh.inst detach

end RowSwitch

instance {σ μ κ τ ρ : Type} : Mount (RowSwitch σ μ κ τ ρ) (RowShown κ τ ρ) σ μ :=
  ⟨RowSwitch.mount, RowSwitch.update, RowSwitch.dispatch, RowSwitch.dispose⟩

instance {κ τ ρ : Type} [Rooted ρ] : Rooted (RowShown κ τ ρ) := ⟨fun sh => Rooted.first sh.inst, RowShown.slot⟩

@[nospecialize] def rowSwitch {σ μ κ τ ρ : Type} [BEq κ] [m : Mount τ ρ σ μ] [r : Rooted ρ]
    (key : σ → κ) (pick : κ → Nat) (arms : Array (Spec σ μ τ)) (blank : Spec σ μ τ) :
    Spec σ μ (RowSwitch σ μ κ τ ρ) :=
  show BaseIO _ from return {
    key, eq := (· == ·), pick, m, r
    arms := ← arms.mapM fun a => once (show BaseIO τ from a)
    blank := ← once (show BaseIO τ from blank)
  }

@[inline] private def move (node before : NodeId) : BaseIO Unit :=
  OpBuf.wireMove node.raw.toUInt32 before.raw.toUInt32

@[extern "shief_array_erase_range"] private opaque eraseRange {β : Type} (rows : Array β) (lo hi : UInt32) : Array β

@[nospecialize] private partial def pushRev {β : Type} (dst : Array β) (src : @& Array β) (i : Nat) : Array β :=
  if 0 < i then
    let i' := i - 1
    if h : i' < src.size then pushRev (dst.push src[i']) src i' else dst
  else dst

@[nospecialize] private partial def pushSlice {β : Type} (dst : Array β) (src : @& Array β) (i hi : Nat) : Array β :=
  if h : i < hi ∧ i < src.size then pushSlice (dst.push src[i]) src (i + 1) hi else dst

@[nospecialize] private def spliceFwd {β : Type} (rows : Array β) (a : Nat) (mid : @& Array β) : Array β :=
  if a ≥ rows.size then pushSlice rows mid 0 mid.size
  else
    let out := pushSlice (.mkEmpty (rows.size + mid.size)) rows 0 a
    pushSlice (pushSlice out mid 0 mid.size) rows a rows.size

@[nospecialize] private def splice {β : Type} (rows : Array β) (a ol : Nat) (mid : @& Array β) : Array β :=
  let tail := a + ol
  if tail ≥ rows.size then pushRev (rows.shrink a) mid mid.size
  else
    let out := pushSlice (.mkEmpty (a + mid.size + (rows.size - tail))) rows 0 a
    pushSlice (pushRev out mid mid.size) rows tail rows.size

private partial def fill (n v : UInt32) (out : UInt32Array) : UInt32Array :=
  if out.size < n then fill n v (out.push v) else out

private partial def allInvalid (src : @& UInt32Array) (i : UInt32 := 0) : Bool :=
  i ≥ src.size || (src.uget i == INVALID_ID && allInvalid src (i + 1))

private partial def free (tab : @& UInt32Array) (mask p : UInt32) : UInt32 :=
  if tab.uget p == 0 then p else free tab mask ((p + 1) &&& mask)

private partial def enter (old : @& UInt32Array) (mask i : UInt32) (tab : UInt32Array) : UInt32Array :=
  if i < old.size then enter old mask (i + 1) (tab.uset (free tab mask (old.uget i &&& mask)) (i + 1)) else tab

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

private partial def tableSize (n : UInt32) (cap : UInt32 := 8) : UInt32 :=
  if cap < 2 * n then tableSize n (cap * 2) else cap

private def matchHashes (old new : @& UInt32Array) (same : @& (Nat → Nat → Bool)) : UInt32Array :=
  let cap := tableSize old.size
  pair old new same (cap - 1) 0 (enter old (cap - 1) 0 (fill cap 0 (.mkEmpty cap))) (.mkEmpty new.size)

private partial def named (src : @& UInt32Array) (i : UInt32) (out : UInt32Array) : UInt32Array :=
  if i < src.size then
    let v := src.uget i
    named src (i + 1) (if v == INVALID_ID then out else out.uset v 1)
  else out

private partial def lower (src tails : @& UInt32Array) (v lo hi : UInt32) : UInt32 :=
  if lo < hi then
    let mid := (lo + hi) >>> 1
    if src.uget (tails.uget mid) < v then lower src tails v (mid + 1) hi else lower src tails v lo mid
  else lo

private partial def runs (src : @& UInt32Array) (i : UInt32) (tails prev : UInt32Array) : UInt32Array × UInt32Array :=
  if i < src.size then
    let v := src.uget i
    if v == INVALID_ID then runs src (i + 1) tails (prev.push INVALID_ID) else
    let k := lower src tails v 0 tails.size
    let prev := prev.push (if k > 0 then tails.uget (k - 1) else INVALID_ID)
    runs src (i + 1) (if k == tails.size then tails.push i else tails.uset k i) prev
  else (tails, prev)

private partial def mark (prev : @& UInt32Array) (j : UInt32) (keep : UInt32Array) : UInt32Array :=
  if j == INVALID_ID then keep else mark prev (prev.uget j) (keep.uset j 1)

private def lis (src : @& UInt32Array) : UInt32Array :=
  let (tails, prev) := runs src 0 (.mkEmpty src.size) (.mkEmpty src.size)
  mark prev (if tails.size == 0 then INVALID_ID else tails.uget (tails.size - 1)) (fill src.size 0 (.mkEmpty src.size))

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

structure Rows (σ ω α ρ τ : Type) where
  row   : τ
  place : NodeId
  tag   : Nat
  last  : σ
  seen  : Array α
  outer : ω
  rows  : Array ρ
  next  : Nat

@[noinline] private def Rows.saw {σ ω α ρ τ : Type} (st : Rows σ ω α ρ τ) (s : σ) : Rows σ ω α ρ τ :=
  { st with last := s }

section
variable {ω α β μ τ ρ : Type} [PropsEq α] [Mount τ ρ β μ] [Rooted ρ]

@[nospecialize] private partial def updateOuter (t : @& τ) (make : @& (ω → α → β)) (samePart : @& (ω → ω → α → α → Bool))
    (ov v : @& ω) (items : @& Array α) (rows : Array ρ) (i : Nat) : BaseIO (Array ρ) := do
  if h : i < items.size ∧ i < rows.size then
    let x := items[i]
    let rows ← if samePart ov v x x then pure rows else rows.modifyM i (Mount.update t · (make v x))
    updateOuter t make samePart ov v items rows (i + 1)
  else return rows

@[nospecialize] private partial def showWhile (t : @& τ) (eqKey : @& Option (α → α → Bool))
    (make : @& (ω → α → β)) (samePart : @& (ω → ω → α → α → Bool)) (ov v : @& ω) (still : Bool)
    (oldItems items : @& Array α) (rows : Array ρ) (o i : Nat) (back : Bool) (n : Nat) (acc : Nat := 0) : BaseIO (Array ρ × Nat) := do
  if h : acc < n ∧ o < oldItems.size ∧ i < items.size ∧ o < rows.size then
    let ox := oldItems[o]
    let nx := items[i]
    let rows ←
      if same ox nx then
        if still || samePart ov v ox nx then pure rows
        else rows.modifyM o (Mount.update t · (make v nx))
      else
        if let some eq := eqKey then
          if !eq ox nx then return (rows, acc)
        if PropsEq.eq ox nx && (still || samePart ov v ox nx) then pure rows
        else rows.modifyM o (Mount.update t · (make v nx))
    if back then showWhile t eqKey make samePart ov v still oldItems items rows (o - 1) (i - 1) back n (acc + 1)
    else showWhile t eqKey make samePart ov v still oldItems items rows (o + 1) (i + 1) back n (acc + 1)
  else return (rows, acc)

@[nospecialize] private partial def mountRun (t : @& τ) (make : @& (ω → α → β)) (v : @& ω) (items : @& Array α) (i hi : Nat)
    (before : NodeId) (slot tag : Nat) (out : Array ρ) : BaseIO (Array ρ) := do
  if h : i < hi ∧ i < items.size then
    let r ← Mount.mount t (make v items[i]) before slot tag
    mountRun t make v items (i + 1) hi before (slot + 1) tag (out.push r)
  else return out

@[nospecialize] private partial def disposeRun (t : @& τ) (old : @& Array ρ) (lo hi : Nat) (detach : Bool) : BaseIO Unit := do
  if h : lo < hi ∧ lo < old.size then Mount.dispose t old[lo] detach; disposeRun t old (lo + 1) hi detach

@[nospecialize] private partial def hashes (hashKey : @& (α → Nat)) (xs : @& Array α) (lo hi : Nat) (out : UInt32Array) : UInt32Array :=
  if h : lo < hi ∧ lo < xs.size then hashes hashKey xs (lo + 1) hi (out.push (hashKey xs[lo]).toUInt32) else out

@[nospecialize] private def pairKeys (eqKey : @& (α → α → Bool)) (hashKey : @& (α → Nat))
    (oldItems items : @& Array α) (a ol nl : Nat) : UInt32Array :=
  matchHashes (hashes hashKey oldItems a (a + ol) (.mkEmpty ol.toUInt32))
    (hashes hashKey items a (a + nl) (.mkEmpty nl.toUInt32))
    fun j i => match oldItems[a + j]?, items[a + i]? with
      | some ox, some nx => same ox nx || eqKey ox nx
      | _, _ => false

@[nospecialize] private def clearRun (t : @& τ) (old : @& Array ρ) (anchor : NodeId) : BaseIO Unit := do
  let first := old[0]?.map Rooted.first
  disposeRun t old 0 old.size false
  if let some first := first then op 8; u32 first.raw.toUInt32; u32 anchor.raw.toUInt32

@[nospecialize] private def removeRun (t : @& τ) (rows : Array ρ) (a ol : Nat) (anchor : NodeId) : BaseIO (Array ρ) := do
  if ol == rows.size then
    clearRun t rows anchor
    return #[]
  disposeRun t rows a (a + ol) true
  return eraseRange rows a.toUInt32 (a + ol).toUInt32

@[nospecialize] private partial def dropRest (t : @& τ) (old : @& Array ρ) (a : Nat) (taken : @& UInt32Array) (k : UInt32) : BaseIO Unit := do
  if k < taken.size then
    if taken.uget k == 0 then
      if let some r := old[a + k.toNat]? then Mount.dispose t r true
    dropRest t old a taken (k + 1)

private unsafe def takeAtImpl {α : Type} (xs : Array α) (i : Nat) (h : i < xs.size) : α × Array α :=
  let a := xs[i]
  (a, xs.set i (unsafeCast (0 : Nat)))

@[implemented_by takeAtImpl, inline]
private def takeAt {α : Type} (xs : Array α) (i : Nat) (h : i < xs.size) : α × Array α :=
  (xs[i], xs)

@[nospecialize] private partial def place (t : @& τ) (make : @& (ω → α → β)) (samePart : @& (ω → ω → α → α → Bool))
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
    let r ← if (same ox nx || PropsEq.eq ox nx) && (still || samePart ov v ox nx) then pure r else Mount.update t r (make v nx)
    if keep.uget p == 0 then move (Rooted.first r) before
    place t make samePart ov v still tag src keep oldItems old items a p ((Rooted.first r).like before) slot (out.push r)
  else
    let r ← Mount.mount t (make v nx) before slot tag
    place t make samePart ov v still tag src keep oldItems old items a p ((Rooted.first r).like before) (slot + 1) (out.push r)

@[nospecialize] private partial def keysMatch (eqKey : @& (α → α → Bool)) (oldItems items : @& Array α) (i hi : Nat) : Bool :=
  if h : i < hi ∧ i < oldItems.size ∧ i < items.size then
    (same oldItems[i] items[i] || eqKey oldItems[i] items[i]) && keysMatch eqKey oldItems items (i + 1) hi
  else true

@[nospecialize] private def updateOne (t : @& τ) (make : @& (ω → α → β)) (samePart : @& (ω → ω → α → α → Bool))
    (ov v : @& ω) (still : Bool) (rows : Array ρ) (idx : Nat) (ox nx : @& α) : BaseIO (Array ρ) :=
  if (same ox nx || PropsEq.eq ox nx) && (still || samePart ov v ox nx) then pure rows
  else rows.modifyM idx (Mount.update t · (make v nx))

@[nospecialize] private def reconcileMiddle (t : @& τ) (eqKey : @& (α → α → Bool)) (hashKey : @& (α → Nat))
    (make : @& (ω → α → β)) (samePart : @& (ω → ω → α → α → Bool)) (ov v : @& ω) (still : Bool) (tag : Nat)
    (oldItems items : @& Array α) (rows : Array ρ) (a ol nl : Nat) (before : NodeId) (next : Nat) :
    BaseIO (Array ρ × Nat) := do
  let z := a + ol - 1
  if ol == nl && ol ≥ 2 then
    match oldItems[z]?, items[a]?, oldItems[a]?, items[z]? with
    | some oz, some na, some oa, some nz =>
      if (same oz na || eqKey oz na) && (same oa nz || eqKey oa nz) && keysMatch eqKey oldItems items (a + 1) z then
        let rs := rows.swapIfInBounds a z
        let rs ← updateOne t make samePart ov v still rs a oz na
        let rs ← updateOne t make samePart ov v still rs z oa nz
        let (rs, _) ← if ol > 2 then showWhile t none make samePart ov v still oldItems items rs (a + 1) (a + 1) false (ol - 2) else pure (rs, 0)
        if let (some ra, some rz) := (rs[a]?, rs[z]?) then
          move (Rooted.first ra) (Rooted.first rz)
          move (Rooted.first rz) before
        return (rs, next)
    | _, _, _, _ => pure ()
  let src := pairKeys eqKey hashKey oldItems items a ol nl
  if ol == rows.size && allInvalid src then
    clearRun t rows before
    return (← mountRun t make v items 0 nl before next tag (.mkEmpty nl), next + nl)
  dropRest t rows a (named src 0 (fill ol.toUInt32 0 (.mkEmpty ol.toUInt32))) 0
  let (out, rows, next) ← place t make samePart ov v still tag src (lis src) oldItems rows items a nl.toUInt32 before next (.mkEmpty nl)
  return (splice rows a ol out, next)

@[nospecialize] private def Rows.update {σ : Type} (l : @& Each σ μ ω α β τ ρ) (st : Rows σ ω α ρ τ)
    (s : σ) (items : Array α) (v : ω) (still : Bool) : BaseIO (Rows σ ω α ρ τ) := do
  let { row := t, place := anchor, tag, seen := oldItems, outer := ov, rows := old, next, .. } := st
  let make := l.make
  let sp := l.samePart
  let (rows, next) ←
    if same oldItems items then
      pure (← updateOuter t make sp ov v items old 0, next)
    else do
      let n := items.size
      let m := old.size
      let ends := min n m
      match l.key with
      | none =>
        let (rows, _) ← if ends == 0 then pure (old, 0) else showWhile t none make sp ov v still oldItems items old 0 0 false ends
        if n > m then pure (← mountRun t make v items m n anchor next tag rows, next + (n - m))
        else if n < m then pure (← removeRun t rows n (m - n) anchor, if n == 0 then 0 else next)
        else pure (rows, next)
      | some (eqKey, hashKey) =>
        let eq? := some eqKey
        let (rows, a) ← if ends == 0 then pure (old, 0) else showWhile t eq? make sp ov v still oldItems items old 0 0 false ends
        if a == n && a == m then pure (rows, next)
        else do
          let (rows, e) ← if a == ends then pure (rows, 0) else showWhile t eq? make sp ov v still oldItems items rows (m - 1) (n - 1) true (ends - a)
          let (ol, nl) := (m - e - a, n - e - a)
          let before := if e > 0 then (rows[m - e]?.map (Rooted.first · |>.like anchor)).getD anchor else anchor
          if ol == 0 then
            if a == m then pure (← mountRun t make v items a (a + nl) before next tag rows, next + nl)
            else pure (spliceFwd rows a (← mountRun t make v items a (a + nl) before next tag (.mkEmpty nl)), next + nl)
          else if nl == 0 then
            pure (← removeRun t rows a ol anchor, if n == 0 then 0 else next)
          else
            reconcileMiddle t eqKey hashKey make sp ov v still tag oldItems items rows a ol nl before next
  return { row := t, place := anchor, tag, last := s, seen := items, outer := v, rows, next }

end

@[nospecialize] private partial def scanSlot {ρ : Type} [Rooted ρ] (rows : @& Array ρ) (slot i : Nat) : Option ρ :=
  if h : i < rows.size then
    let r := rows[i]
    if Rooted.slot r == slot then some r else scanSlot rows slot (i + 1)
  else none

@[nospecialize] private def findSlot {ρ : Type} [Rooted ρ] (rows : @& Array ρ) (slot : Nat) : Option ρ :=
  if h0 : 0 < rows.size then
    let i := slot - Rooted.slot rows[0]
    if h1 : i < rows.size then
      if Rooted.slot rows[i] == slot then some rows[i]
      else checkBack rows slot
    else checkBack rows slot
  else none
where
  checkBack (rows : @& Array ρ) (slot : Nat) : Option ρ :=
    if h : 0 < rows.size then
      let backSlot := Rooted.slot rows[rows.size - 1]
      if backSlot >= slot then
        let j := (rows.size - 1) - (backSlot - slot)
        if hj : j < rows.size then
          if Rooted.slot rows[j] == slot then some rows[j] else scanSlot rows slot 0
        else scanSlot rows slot 0
      else scanSlot rows slot 0
    else none

namespace Each
variable {σ ω α β τ ρ μ : Type}

@[nospecialize] private def mount (l : @& Each σ μ ω α β τ ρ) (s : σ) (place : NodeId) (_slot tag : Nat) :
    BaseIO (Rows σ ω α ρ τ) :=
  letI := l.eqItem; letI := l.m; letI := l.r
  do
    let row ← l.row
    let xs := l.items s
    let v := l.outer s
    let rows ← mountRun row l.make v xs 0 xs.size place 0 tag (.mkEmpty xs.size)
    return { row, place, tag, last := s, seen := xs, outer := v, rows, next := xs.size }

@[nospecialize] private def update (l : @& Each σ μ ω α β τ ρ) (st : Rows σ ω α ρ τ) (s : σ) :
    BaseIO (Rows σ ω α ρ τ) :=
  if same st.last s then pure st else
  letI := l.eqItem; letI := l.m; letI := l.r
  let xs := l.items s
  let v := l.outer s
  let still := l.eqOuter.eq st.outer v
  if still && same st.seen xs then pure (Rows.saw st s) else Rows.update l st s xs v still

@[nospecialize] private def dispatch (l : @& Each σ μ ω α β τ ρ) (st : @& Rows σ ω α ρ τ) (slot : Nat) (ev : Ev) :
    BaseIO (Option μ) :=
  letI := l.r
  match findSlot st.rows slot with
  | some r => l.m.dispatch st.row r slot ev
  | none => pure none

@[nospecialize] private def dispose (l : @& Each σ μ ω α β τ ρ) (st : @& Rows σ ω α ρ τ) (detach : Bool) : BaseIO Unit :=
  letI := l.eqItem; letI := l.m; letI := l.r
  if detach && st.rows.size > 0 then clearRun st.row st.rows st.place
  else disposeRun st.row st.rows 0 st.rows.size false

end Each

instance {σ ω α β τ ρ μ : Type} :
    Mount (Each σ μ ω α β τ ρ) (Rows σ ω α ρ τ) σ μ :=
  ⟨Each.mount, Each.update, Each.dispatch, Each.dispose⟩

@[inline] def keyBy {α κ : Type} [BEq κ] [Hashable κ] (key : α → κ) : (α → α → Bool) × (α → Nat) :=
  (fun a b => key a == key b, fun a => ((hash (key a)).toUInt32 &&& 0x3FFF_FFFF).toNat)

@[nospecialize] def listWith {σ μ ω α β τ ρ : Type} [eqOuter : PropsEq ω] [eqItem : PropsEq α] [m : Mount τ ρ β μ] [r : Rooted ρ]
    (items : σ → Array α) (key : Option ((α → α → Bool) × (α → Nat))) (outer : σ → ω)
    (make : ω → α → β) (samePart : ω → ω → α → α → Bool) (row : Spec β μ τ) :
    Spec σ μ (Each σ μ ω α β τ ρ) := show BaseIO _ from
  return { items, outer, key, make, samePart, eqOuter, eqItem, m, r, row := ← once row }

@[inline] def list {σ μ α τ ρ : Type} [PropsEq α] [Mount τ ρ α μ] [Rooted ρ]
    (items : σ → Array α) (key : Option ((α → α → Bool) × (α → Nat))) (row : Spec α μ τ) :
    Spec σ μ (Each σ μ Unit α α τ ρ) :=
  listWith items key (fun _ => ()) (fun _ x => x) (fun _ _ _ _ => true) row

initialize nextCall : IO.Ref Nat ← IO.mkRef 1

abbrev Env := Array (Nat × BaseIO Unit)

initialize ambient : IO.Ref Env ← IO.mkRef #[]

abbrev REPLY : UInt32 := 0x8000_0000

structure Hooks (χ ν : Type) where
  pull    : Option (χ → BaseIO χ) := none
  before  : Option (Option ν → χ → χ → BaseIO χ) := none
  mounted : Option (Nat → χ → BaseIO Unit) := none
  after   : Option (Nat → Option ν → χ → χ → BaseIO Unit) := none
  reply   : Option (Nat → Ev → BaseIO (Option ν)) := none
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

@[nospecialize] def onReply (h : Hooks χ ν) (f : Nat → Ev → BaseIO (Option ν)) : Hooks χ ν :=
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
  let outer ← ambient.swap st.env
  let new ← match hooks with
    | some h => match h.before with | some f => f m old new | none => pure new
    | none => pure new
  modifyRef cell fun st => do
    let { inst, hooks, env } := st
    return { inst := ← inst.update t new, hooks, env }
  if let some h := hooks then
    if let some f := h.after then f base m old new
  ambient.set outer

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
      | some h => match h.reply with | some r => r (tag ^^^ REPLY).toNat ev | none => pure none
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
  let cell ← IO.mkRef { inst := ⟨NodeId.none, slot, x, #[]⟩ : Cell χ ν }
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

