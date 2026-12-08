/-
  Shief.Collection — keyed lists of component instances and the table API on top of them.
  `KeyedComps` is the one list type (every `<For>` and table). `Table` is what the compiler
  generates for a `table` clause. Operations destructure and rebuild `KeyedComps` so its arrays
  stay exclusive (`m_rc == 1`) and update in place.
  Slots: rows are numbered `slot0, slot0 + 1, …` and a number is never reused (not even after
  `clear`), so a stale `SlotId` is never live again.
-/
import Shief.Runtime.Types
import Shief.Runtime.OpBuf

namespace Shief.Collection

open Shief.Runtime

partial def clearArray {α : Type} (a : Array α) : Array α :=
  if a.size == 0 then a else clearArray a.pop

/-! ### Columns -/

/-- How values of type `α` are stored in a table column -/
class Columnar (α : Type) where
  Col   : Type
  empty : UInt32 → Col
  push  : Col → α → Col
  get   : @& Col → UInt32 → α
  set   : Col → UInt32 → α → Col
  clear : Col → Col

instance {α : Type} [c : Columnar α] : Inhabited c.Col := ⟨c.empty 0⟩

instance : Columnar UInt32 where
  Col := UInt32Array
  empty := UInt32Array.mkEmpty
  push := UInt32Array.push
  get c i := c.uget i
  set c i v := c.uset i v
  clear := UInt32Array.clear

instance : Columnar Int32 where
  Col := UInt32Array
  empty := UInt32Array.mkEmpty
  push c v := c.push v.toUInt32
  get c i := (c.uget i).toInt32
  set c i v := c.uset i v.toUInt32
  clear := UInt32Array.clear

instance : Columnar Bool where
  Col := UInt32Array
  empty := UInt32Array.mkEmpty
  push c v := c.push (if v then 1 else 0)
  get c i := c.uget i != 0
  set c i v := c.uset i (if v then 1 else 0)
  clear := UInt32Array.clear

instance : Columnar SlotId where
  Col := UInt32Array
  empty := UInt32Array.mkEmpty
  push c v := c.push v.raw
  get c i := ⟨c.uget i⟩
  set c i v := c.uset i v.raw
  clear := UInt32Array.clear

instance : Columnar UInt64 where
  Col := UInt64Array
  empty := UInt64Array.mkEmpty
  push := UInt64Array.push
  get c i := c.uget i
  set c i v := c.uset i v
  clear := UInt64Array.clear

instance : Columnar Float where
  Col := FloatArray
  empty n := FloatArray.emptyWithCapacity n.toNat
  push := FloatArray.push
  get c i := if h : i.toNat < c.size then c.get i.toNat h else 0
  set c i v := if h : i.toNat < c.size then c.set i.toNat v h else c
  clear _ := FloatArray.empty

instance (priority := low) {α : Type} [Inhabited α] : Columnar α where
  Col := Array α
  empty n := Array.mkEmpty n.toNat
  push := Array.push
  get c i := c[i.toNat]?.getD default
  set c i v := c.set! i.toNat v
  clear := clearArray

class RowStore (Cols : Type) (Row : outParam Type) where
  emptyCols : UInt32 → Cols
  pushRow   : Cols → Row → Cols
  clearCols : Cols → Cols
  getRow    : @& Cols → UInt32 → Row
  /-- Writes the row at index `i`; bit `k` of the result is set when field `k` changed. -/
  writeRow  : Cols → UInt32 → Row → Cols × UInt32

variable {Cols : Type}

structure ShowRow where
  deriving Inhabited

structure ShowRow.Columns where
  deriving Inhabited

instance : RowStore ShowRow.Columns ShowRow where
  emptyCols _ := {}
  pushRow c _ := c
  clearCols c := c
  getRow _ _ := {}
  writeRow c _ _ := (c, 0)

/-- The `State` of a component that is used (by itself, through a list) while it is being defined -/
abbrev AnyState := NonScalar

/-! ### Keyed lists of component instances -/

/-- A keyed list of component instances: row index `i` (into every array) and slot `slot0 + i`.
    `queued` holds dirty bits (non-zero while the index is in `dirty`); while `contiguous`, all
    handles lie in `[rangeBase, rangeEnd)`. Children of `parentNode` before `anchor`
    (`NodeId.none`: the list owns `parentNode`). -/
structure KeyedComps (Cols S : Type) where
  parentNode   : NodeId
  anchor       : NodeId
  slot0        : UInt32
  len          : UInt32
  /-- index → instance state (`default` once removed) -/
  states       : Array S
  /-- index → first handle of the instance -/
  bases        : UInt32Array
  /-- visual position → index -/
  order        : UInt32Array
  /-- index → visual position (`INVALID_ID` once removed) -/
  slotToVisual : UInt32Array
  cols         : Cols
  /-- index → dirty bits (non-zero while the index is in `dirty`) -/
  queued       : UInt32Array
  dirty        : UInt32Array
  hBase        : UInt32
  rangeBase    : UInt32
  rangeEnd     : UInt32
  contiguous   : Bool
  deriving Inhabited

variable {S : Type}

@[inline] def KeyedComps.empty {Row : Type} [RowStore Cols Row] (parent anchor : NodeId) (hBase : UInt32)
    (cap : UInt32 := 64) : KeyedComps Cols S :=
  ⟨parent, anchor, 0, 0, Array.mkEmpty cap.toNat, .mkEmpty cap, .mkEmpty cap, .mkEmpty cap,
   RowStore.emptyCols cap, .mkEmpty cap, .mkEmpty 16, hBase, 0, 0, true⟩

@[inline] def KeyedComps.index? (kc : @& KeyedComps Cols S) (slot : SlotId) : Option UInt32 :=
  let i := slot.raw - kc.slot0
  if slot.raw >= kc.slot0 && i < kc.slotToVisual.size && kc.slotToVisual.uget i != INVALID_ID then some i
  else none

@[inline] def KeyedComps.isLive (kc : @& KeyedComps Cols S) (slot : SlotId) : Bool :=
  (kc.index? slot).isSome

@[inline] def KeyedComps.size (kc : @& KeyedComps Cols S) : UInt32 := kc.len

@[inline] def KeyedComps.hasDirty (kc : @& KeyedComps Cols S) : Bool := kc.dirty.size != 0

@[inline] def KeyedComps.slotAt (kc : @& KeyedComps Cols S) (p : UInt32) : SlotId :=
  if p < kc.len then ⟨kc.slot0 + kc.order.uget p⟩ else .none

@[inline] def KeyedComps.getField {α : Type} [Columnar α] [Inhabited α] (col : Cols → Columnar.Col α)
    (kc : @& KeyedComps Cols S) (slot : SlotId) : α :=
  match kc.index? slot with
  | some i => Columnar.get (col kc.cols) i
  | none => default

@[inline] private def enqueue (q d : UInt32Array) (i bits : UInt32) : UInt32Array × UInt32Array :=
  let m := q.uget i
  if m == 0 then (q.uset i bits, d.push i) else (q.uset i (m ||| bits), d)

@[inline] private def touchAt [Inhabited S] (f : S → S) (bits : UInt32) (i : UInt32) (sts : Array S)
    (q d : UInt32Array) : Array S × UInt32Array × UInt32Array :=
  let st := sts[i.toNat]!
  let sts := sts.set! i.toNat default
  let (q, d) := enqueue q d i bits
  (sts.set! i.toNat (f st), q, d)

structure MountInfo where
  tmpl   : TemplateId
  stride : UInt32
  recU32 : UInt32
  recF64 : UInt32
  /-- Nothing to do after the record and nothing to release: no children, lists or mount hook. -/
  leaf   : Bool
  deriving Inhabited

private structure CompAcc (α Cols S : Type) where
  seed  : α
  sts   : Array S
  bases : UInt32Array
  ord   : UInt32Array
  s2v   : UInt32Array
  q     : UInt32Array
  cols  : Cols
  deriving Inhabited

@[specialize mount step]
private partial def compMountLoop {α Row : Type} [Inhabited S] [RowStore Cols Row]
    (mount : UInt32 → UInt32 → Row → BaseIO S) (step : α → UInt32 → α × Row)
    (i count base stride vis slot0 : UInt32) (seed : α)
    (sts : Array S) (bases ord s2v q : UInt32Array) (cols : Cols) : BaseIO (CompAcc α Cols S) := do
  if i < count then
    let (seed, row) := step seed i
    let idx := sts.size.toUInt32
    let slot := slot0 + idx
    OpBuf.wireU32 slot
    let st ← mount slot base row
    compMountLoop mount step (i + 1) count (base + stride) stride (vis + 1) slot0 seed
      (sts.push st) (bases.push base) (ord.push idx) (s2v.push vis) (q.push 0) (RowStore.pushRow cols row)
  else
    return ⟨seed, sts, bases, ord, s2v, q, cols⟩

@[specialize rest]
private partial def compRestLoop [Inhabited S] (rest : S → BaseIO S) (i n : Nat) (sts : Array S)
    : BaseIO (Array S) := do
  if i < n then
    let st := sts[i]!
    let sts := sts.set! i default
    let st ← rest st
    compRestLoop rest (i + 1) n (sts.set! i st)
  else
    return sts

/-- Mounts one instance per row produced by `step` (threading `seed`) at the end, in one `OP_MOUNT` -/
@[specialize mount rest step]
def KeyedComps.append {α Row : Type} [Inhabited S] [RowStore Cols Row] (mi : MountInfo)
    (mount : UInt32 → UInt32 → Row → BaseIO S) (rest : S → BaseIO S)
    (step : α → UInt32 → α × Row) (count : UInt32) (seed : α)
    (kc : KeyedComps Cols S) : BaseIO (α × KeyedComps Cols S) := do
  let ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  let first := sts.size
  if count == 0 then
    return (seed, ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩)
  let base ← OpBuf.allocNodes (count * mi.stride)
  let fresh := len == 0
  let rBase := if fresh then base else rBase
  let contig := fresh || (contig && base == rEnd)
  let rEnd := base + count * mi.stride
  OpBuf.mountHead mi.tmpl parent anchor count (OpBuf.MOUNT_LIST ||| mi.stride) ⟨base⟩ hBase
    (count * (1 + mi.recU32)) (count * mi.recF64)
  let acc ← compMountLoop mount step 0 count base mi.stride len slot0 seed sts bases ord s2v q cols
  OpBuf.mountEnd
  let sts ← if mi.leaf then pure acc.sts else compRestLoop rest first acc.sts.size acc.sts
  return (acc.seed, ⟨parent, anchor, slot0, len + count, sts, acc.bases, acc.ord, acc.s2v, acc.cols, acc.q, d,
          hBase, rBase, rEnd, contig⟩)

private partial def shiftDown (ord s2v : UInt32Array) (k last : UInt32) : UInt32Array × UInt32Array :=
  if k < last then
    let x := ord.uget (k + 1)
    shiftDown (ord.uset k x) (s2v.uset x k) (k + 1) last
  else (ord, s2v)

private partial def shiftUp (ord s2v : UInt32Array) (k first : UInt32) : UInt32Array × UInt32Array :=
  if k > first then
    let x := ord.uget (k - 1)
    shiftUp (ord.uset k x) (s2v.uset x k) (k - 1) first
  else (ord, s2v)

/-- Unmounts one instance; its handles may be reused, so the list is no longer `contiguous`. -/
@[specialize unmount]
def KeyedComps.removeSlot [Inhabited S] (unmount : UInt32 → S → BaseIO Unit) (slot : SlotId)
    (kc : KeyedComps Cols S) : BaseIO (KeyedComps Cols S) := do
  let idx? := kc.index? slot
  let ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  let some i := idx?
    | return ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩
  let st := sts[i.toNat]!
  let sts := sts.set! i.toNat default
  unmount (bases.uget i) st
  let vis := s2v.uget i
  let (ord, s2v) := shiftDown ord (s2v.uset i INVALID_ID) vis (len - 1)
  return ⟨parent, anchor, slot0, len - 1, sts, bases, ord.pop, s2v, cols, q, d, hBase, rBase, rEnd, false⟩

def KeyedComps.move (slot : SlotId) (to : UInt32) (kc : KeyedComps Cols S) : BaseIO (KeyedComps Cols S) := do
  let idx? := kc.index? slot
  let ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  let some i := idx?
    | return ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩
  let vis := s2v.uget i
  let to := if to >= len then len - 1 else to
  if vis == to then
    return ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩
  -- The node it goes before: the one now at `to` (moving up) or after it (moving down)
  let next := if to < vis then ⟨bases.uget (ord.uget to)⟩
    else if to + 1 < len then ⟨bases.uget (ord.uget (to + 1))⟩ else anchor
  OpBuf.insertBefore parent ⟨bases.uget i⟩ next
  let (ord, s2v) := if to < vis then shiftUp ord s2v vis to else shiftDown ord s2v vis to
  return ⟨parent, anchor, slot0, len, sts, bases, ord.uset to i, s2v.uset i to, cols, q, d, hBase, rBase, rEnd, contig⟩

@[specialize f]
private partial def compEachLoop [Inhabited S] (f : Bool → UInt32 → S → BaseIO Unit) (detach : Bool) (p len : UInt32)
    (ord : @& UInt32Array) (bases : @& UInt32Array) (sts : @& Array S) : BaseIO Unit := do
  if p < len then
    let i := ord.uget p
    f detach (bases.uget i) sts[i.toNat]!
    compEachLoop f detach (p + 1) len ord bases sts

/-- Runs `f detach base st` on every live instance (to release handles). -/
@[specialize f]
def KeyedComps.forEach [Inhabited S] (f : Bool → UInt32 → S → BaseIO Unit) (detach : Bool)
    (kc : @& KeyedComps Cols S) : BaseIO Unit :=
  compEachLoop f detach 0 kc.len kc.order kc.bases kc.states

/-- Removes every instance. -/
@[specialize unmount]
def KeyedComps.clear {Row : Type} [Inhabited S] [RowStore Cols Row] (leaf : Bool)
    (unmount : Bool → UInt32 → S → BaseIO Unit) (kc : KeyedComps Cols S) : BaseIO (KeyedComps Cols S) := do
  if kc.len == 0 then return kc
  let owns := kc.anchor == NodeId.none
  if owns && leaf && kc.contiguous then
    OpBuf.clearChildren kc.parentNode ⟨kc.rangeBase⟩ (kc.rangeEnd - kc.rangeBase)
    if kc.rangeEnd == (← OpBuf.nodesTop) then OpBuf.setNodesTop kc.rangeBase
  else
    if owns then OpBuf.clearChildren kc.parentNode ⟨0⟩ 0
    kc.forEach unmount !owns
  let ⟨parent, anchor, slot0, _, sts, bases, ord, s2v, cols, q, d, hBase, _, _, _⟩ := kc
  return ⟨parent, anchor, slot0 + sts.size.toUInt32, 0, clearArray sts, bases.clear, ord.clear, s2v.clear,
          RowStore.clearCols cols, q.clear, d.clear, hBase, 0, 0, true⟩

/-- Updates one field of one row. -/
@[specialize col setCol push f]
def KeyedComps.modifyField {α : Type} [Columnar α] [Inhabited S]
    (col : Cols → Columnar.Col α) (setCol : Cols → Columnar.Col α → Cols) (bits : UInt32)
    (push : Cols → UInt32 → UInt32 → S → S)
    (slot : SlotId) (f : α → α) (kc : KeyedComps Cols S) : BaseIO (KeyedComps Cols S) := do
  let idx? := kc.index? slot
  let ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  let some i := idx?
    | return ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩
  let c := col cols
  let cols := setCol cols default
  let v := f (Columnar.get c i)
  let cols := setCol cols (Columnar.set c i v)
  if bits == 0 then
    return ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩
  let (sts, q, d) := touchAt (push cols i slot.raw) bits i sts q d
  return ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩

@[specialize f]
def KeyedComps.modifyAt [Inhabited S] (f : S → S) (bits : UInt32) (slot : SlotId) (kc : KeyedComps Cols S)
    : KeyedComps Cols S :=
  let idx? := kc.index? slot
  let ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  match idx? with
  | none => ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩
  | some i =>
    let (sts, q, d) := touchAt f bits i sts q d
    ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩

/-- What a pass over a list's instances reads of its parent -/
structure Env (σ : Type) where
  st    : σ
  flags : UInt32

@[specialize f]
private partial def compMapLoop {E : Type} [Inhabited S] (env : E) (f : E → Cols → UInt32 → UInt32 → S → S)
    (bits slot0 : UInt32) (cols : @& Cols) (p len : UInt32) (ord : @& UInt32Array) (sts : Array S) (q d : UInt32Array)
    : Array S × UInt32Array × UInt32Array :=
  if p < len then
    let i := ord.uget p
    let (sts, q, d) := touchAt (f env cols i (slot0 + i)) bits i sts q d
    compMapLoop env f bits slot0 cols (p + 1) len ord sts q d
  else (sts, q, d)

/-- Applies `f env cols i slot` to every live instance and adds `bits` to their dirty bits. -/
@[specialize f]
def KeyedComps.mapLive {E : Type} [Inhabited S] (env : E) (f : E → Cols → UInt32 → UInt32 → S → S) (bits : UInt32)
    (kc : KeyedComps Cols S) : KeyedComps Cols S :=
  let ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  let (sts, q, d) := compMapLoop env f bits slot0 cols 0 len ord sts q d
  ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩

@[specialize flush]
private partial def compFlushLoop {E : Type} [Inhabited S] (env : E)
    (flush : E → Cols → UInt32 → UInt32 → UInt32 → UInt32 → S → BaseIO S) (p slot0 : UInt32) (cols : @& Cols)
    (d bases s2v : @& UInt32Array) (sts : Array S) (q : UInt32Array) : BaseIO (Array S × UInt32Array) := do
  if p < d.size then
    let i := d.uget p
    let bits := q.uget i
    let q := q.uset i 0
    if s2v.uget i != INVALID_ID then
      let st := sts[i.toNat]!
      let sts := sts.set! i.toNat default
      let st ← flush env cols i (slot0 + i) (bases.uget i) bits st
      compFlushLoop env flush (p + 1) slot0 cols d bases s2v (sts.set! i.toNat st) q
    else
      compFlushLoop env flush (p + 1) slot0 cols d bases s2v sts q
  else
    return (sts, q)

/-- Flushes the queued instances -/
@[specialize flush]
def KeyedComps.flushDirty {E : Type} [Inhabited S] (env : E)
    (flush : E → Cols → UInt32 → UInt32 → UInt32 → UInt32 → S → BaseIO S)
    (kc : KeyedComps Cols S) : BaseIO (KeyedComps Cols S) := do
  if kc.dirty.size == 0 then return kc
  let ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  let (sts, q) ← compFlushLoop env flush 0 slot0 cols d bases s2v sts q
  return ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d.clear, hBase, rBase, rEnd, contig⟩

/-- Runs `step cols i slot base st` (a child dispatch) on one instance; queues it when it is left dirty. -/
@[specialize step isDirty]
def KeyedComps.dispatch {β : Type} [Inhabited S] (step : Cols → UInt32 → UInt32 → UInt32 → S → BaseIO (β × S))
    (isDirty : S → Bool) (slot : SlotId) (kc : KeyedComps Cols S) : BaseIO (Option β × KeyedComps Cols S) := do
  let idx? := kc.index? slot
  let ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  let some i := idx?
    | return (none, ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩)
  let st := sts[i.toNat]!
  let sts := sts.set! i.toNat default
  let (b, st) ← step cols i slot.raw (bases.uget i) st
  let (q, d) := if isDirty st then enqueue q d i 1 else (q, d)
  return (some b, ⟨parent, anchor, slot0, len, sts.set! i.toNat st, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩)

/-! ### Keyed reconcile -/

/-- An open-addressing map from keys to instance indices (`EMPTY`: free, `TOMB`: taken). -/
private structure KeyIndex (K : Type) [Columnar K] where
  keys : Columnar.Col K
  vals : UInt32Array
  mask : UInt32

private def KeyIndex.EMPTY : UInt32 := INVALID_ID
private def KeyIndex.TOMB  : UInt32 := INVALID_ID - 1

private partial def fillU32 (a : UInt32Array) (v n : UInt32) : UInt32Array :=
  if a.size < n then fillU32 (a.push v) v n else a

private partial def pow2AtLeast (n c : UInt32) : UInt32 := if c < n then pow2AtLeast n (2 * c) else c

private partial def fillCol {K : Type} [Columnar K] [Inhabited K] (c : Columnar.Col K) (i n : UInt32) : Columnar.Col K :=
  if i < n then fillCol (Columnar.push c default) (i + 1) n else c

private def KeyIndex.new {K : Type} [Columnar K] [Inhabited K] (n : UInt32) : KeyIndex K :=
  let cap := pow2AtLeast (2 * n) 16
  ⟨fillCol (Columnar.empty cap) 0 cap, fillU32 (UInt32Array.mkEmpty cap) KeyIndex.EMPTY cap, cap - 1⟩

private partial def KeyIndex.slotOf {K : Type} [BEq K] [Columnar K] (m : @& KeyIndex K) (k : K) (h : UInt32) : UInt32 :=
  let v := m.vals.uget h
  if v == KeyIndex.EMPTY || (v != KeyIndex.TOMB && Columnar.get m.keys h == k) then h
  else m.slotOf k ((h + 1) &&& m.mask)

@[inline] private def KeyIndex.insert {K : Type} [BEq K] [Hashable K] [Columnar K] (m : KeyIndex K) (k : K) (i : UInt32)
    : KeyIndex K :=
  let h := m.slotOf k ((hash k).toUInt32 &&& m.mask)
  if m.vals.uget h != KeyIndex.EMPTY then m
  else
    let ⟨keys, vals, mask⟩ := m
    ⟨Columnar.set keys h k, vals.uset h i, mask⟩

@[inline] private def KeyIndex.take {K : Type} [BEq K] [Hashable K] [Columnar K] (m : KeyIndex K) (k : K)
    : UInt32 × KeyIndex K :=
  let h := m.slotOf k ((hash k).toUInt32 &&& m.mask)
  let v := m.vals.uget h
  if v == KeyIndex.EMPTY then (INVALID_ID, m)
  else
    let ⟨keys, vals, mask⟩ := m
    (v, ⟨keys, vals.uset h KeyIndex.TOMB, mask⟩)

private partial def lisSearch (xs tails : @& UInt32Array) (x lo hi : UInt32) : UInt32 :=
  if lo < hi then
    let mid := (lo + hi) / 2
    if xs.uget (tails.uget mid) < x then lisSearch xs tails x (mid + 1) hi else lisSearch xs tails x lo mid
  else lo

private partial def lisBuild (xs : @& UInt32Array) (p : UInt32) (tails prev : UInt32Array) : UInt32Array × UInt32Array :=
  if p < xs.size then
    let lo := lisSearch xs tails (xs.uget p) 0 tails.size
    let prev := prev.push (if lo == 0 then INVALID_ID else tails.uget (lo - 1))
    let tails := if lo == tails.size then tails.push p else tails.uset lo p
    lisBuild xs (p + 1) tails prev
  else (tails, prev)

private partial def lisMark (prev : @& UInt32Array) (p : UInt32) (marks : UInt32Array) : UInt32Array :=
  if p == INVALID_ID then marks else lisMark prev (prev.uget p) (marks.uset p 1)

/-- Which entries of `xs` are on a longest increasing subsequence (`1`), in `O(n log n)`. -/
private def lisMarks (xs : @& UInt32Array) : UInt32Array :=
  let (tails, prev) := lisBuild xs 0 (.mkEmpty 16) (.mkEmpty xs.size)
  let marks := fillU32 (.mkEmpty xs.size) 0 xs.size
  if tails.size == 0 then marks else lisMark prev (tails.uget (tails.size - 1)) marks

@[specialize key]
private partial def recIndex {K Row : Type} [BEq K] [Hashable K] [Columnar K] [RowStore Cols Row]
    (key : Row → K) (cols : @& Cols) (ord : @& UInt32Array) (p len : UInt32) (m : KeyIndex K) : KeyIndex K :=
  if p < len then
    let i := ord.uget p
    recIndex key cols ord (p + 1) len (m.insert (key (RowStore.getRow cols i)) i)
  else m

private structure RecAcc (K Cols S Row : Type) [Columnar K] where
  idx   : KeyIndex K
  sts   : Array S
  cols  : Cols
  q     : UInt32Array
  d     : UInt32Array
  want  : UInt32Array
  fresh : Array Row
  /-- `1` for each instance a row was matched to. -/
  used  : UInt32Array

@[specialize key refresh]
private partial def recMatch {K Row : Type} [BEq K] [Hashable K] [Columnar K] [Inhabited S] [Inhabited Row]
    [RowStore Cols Row] (key : Row → K) (refresh : Cols → UInt32 → UInt32 → S → UInt32 → S × UInt32)
    (slot0 : UInt32) (rows : @& Array Row) (j : Nat) (acc : RecAcc K Cols S Row) : RecAcc K Cols S Row :=
  if h : j < rows.size then
    let row := rows[j]
    let ⟨idx, sts, cols, q, d, want, fresh, used⟩ := acc
    let (i, idx) := idx.take (key row)
    if i == INVALID_ID then
      recMatch key refresh slot0 rows (j + 1) ⟨idx, sts, cols, q, d, want.push INVALID_ID, fresh.push row, used⟩
    else
      let used := used.uset i 1
      let (cols, fb) := RowStore.writeRow cols i row
      if fb == 0 then
        recMatch key refresh slot0 rows (j + 1) ⟨idx, sts, cols, q, d, want.push i, fresh, used⟩
      else
        let st := sts[i.toNat]!
        let sts := sts.set! i.toNat default
        let (st, m) := refresh cols i (slot0 + i) st fb
        let sts := sts.set! i.toNat st
        let (q, d) := if m != 0 then enqueue q d i m else (q, d)
        recMatch key refresh slot0 rows (j + 1) ⟨idx, sts, cols, q, d, want.push i, fresh, used⟩
  else acc

@[specialize unmount]
private partial def recRemove [Inhabited S] (unmount : Bool → UInt32 → S → BaseIO Unit)
    (ord bases used : @& UInt32Array) (p len : UInt32) (sts : Array S) (s2v keep : UInt32Array) (removed : Bool)
    : BaseIO (Array S × UInt32Array × UInt32Array × Bool) := do
  if p < len then
    let i := ord.uget p
    if used.uget i == 0 then
      let st := sts[i.toNat]!
      let sts := sts.set! i.toNat default
      unmount true (bases.uget i) st
      recRemove unmount ord bases used (p + 1) len sts (s2v.uset i INVALID_ID) keep true
    else
      recRemove unmount ord bases used (p + 1) len sts (s2v.uset i keep.size) (keep.push i) removed
  else return (sts, s2v, keep, removed)

private partial def recFill (want : UInt32Array) (j next : UInt32) : UInt32Array :=
  if j < want.size then
    if want.uget j == INVALID_ID then recFill (want.uset j next) (j + 1) (next + 1)
    else recFill want (j + 1) next
  else want

/-- `a[want[j]] := j` for every `j`. -/
private partial def recPositions (want : @& UInt32Array) (j : UInt32) (a : UInt32Array) : UInt32Array :=
  if j < want.size then recPositions want (j + 1) (a.uset (want.uget j) j) else a

/-- `out.push pos[ord[p]]`: the target positions, in DOM order. -/
private partial def recSeq (pos ord : @& UInt32Array) (p : UInt32) (out : UInt32Array) : UInt32Array :=
  if p < ord.size then recSeq pos ord (p + 1) (out.push (pos.uget (ord.uget p))) else out

/-- From the last row to the first: what is off the subsequence goes before its successor. -/
private partial def recMove (parent : NodeId) (want bases s2v stay : @& UInt32Array) (j : UInt32) (next : NodeId)
    : BaseIO Unit := do
  if j > 0 then
    let i := want.uget (j - 1)
    if stay.uget (s2v.uget i) == 0 then OpBuf.insertBefore parent ⟨bases.uget i⟩ next
    recMove parent want bases s2v stay (j - 1) ⟨bases.uget i⟩

/-- Makes the list show `rows`, in order, matching instances to rows by `key` -/
@[specialize mount rest unmount refresh key]
def KeyedComps.reconcile {K Row : Type} [BEq K] [Hashable K] [Columnar K] [Inhabited K] [Inhabited S]
    [Inhabited Row] [RowStore Cols Row] (mi : MountInfo)
    (mount : UInt32 → UInt32 → Row → BaseIO S) (rest : S → BaseIO S)
    (unmount : Bool → UInt32 → S → BaseIO Unit)
    (refresh : Cols → UInt32 → UInt32 → S → UInt32 → S × UInt32)
    (key : Row → K) (rows : Array Row) (kc : KeyedComps Cols S) : BaseIO (KeyedComps Cols S) := do
  if kc.len == 0 then
    return (← kc.append mi mount rest (fun () j => ((), rows[j.toNat]!)) rows.size.toUInt32 ()).2
  if rows.isEmpty then return ← kc.clear mi.leaf unmount
  let ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  let idx := recIndex key cols ord 0 len (KeyIndex.new len)
  let n := sts.size.toUInt32
  let ⟨_, sts, cols, q, d, want, fresh, used⟩ := recMatch key refresh slot0 rows 0
    ⟨idx, sts, cols, q, d, .mkEmpty rows.size.toUInt32, #[], fillU32 (.mkEmpty n) 0 n⟩
  let (sts, s2v, keep, removed) ← recRemove unmount ord bases used 0 len sts s2v (.mkEmpty len) false
  let first := sts.size.toUInt32
  let kc : KeyedComps Cols S :=
    ⟨parent, anchor, slot0, keep.size, sts, bases, keep, s2v, cols, q, d, hBase, rBase, rEnd, contig && !removed⟩
  let (_, kc) ← kc.append mi mount rest (fun () j => ((), fresh[j.toNat]!)) fresh.size.toUInt32 ()
  let want := recFill want 0 first
  let ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  let stay := lisMarks (recSeq (recPositions want 0 (fillU32 (.mkEmpty sts.size.toUInt32) 0 sts.size.toUInt32)) ord 0
    (.mkEmpty len))
  recMove parent want bases s2v stay want.size anchor
  return ⟨parent, anchor, slot0, len, sts, bases, want, recPositions want 0 s2v, cols, q, d, hBase, rBase, rEnd, contig⟩

/-- Updates the instances at visual positions `p … q - 1` with `rows[p] …` (their changed fields refreshed). -/
@[specialize refresh]
private partial def idxUpdate {Row : Type} [Inhabited S] [Inhabited Row] [RowStore Cols Row]
    (refresh : Cols → UInt32 → UInt32 → S → UInt32 → S × UInt32) (slot0 : UInt32) (rows : @& Array Row)
    (ord : @& UInt32Array) (p q : UInt32) (sts : Array S) (cols : Cols) (qd d : UInt32Array)
    : Array S × Cols × UInt32Array × UInt32Array :=
  if p < q then
    let i := ord.uget p
    let (cols, fb) := RowStore.writeRow cols i rows[p.toNat]!
    if fb == 0 then idxUpdate refresh slot0 rows ord (p + 1) q sts cols qd d
    else
      let st := sts[i.toNat]!
      let sts := sts.set! i.toNat default
      let (st, m) := refresh cols i (slot0 + i) st fb
      let sts := sts.set! i.toNat st
      let (qd, d) := if m != 0 then enqueue qd d i m else (qd, d)
      idxUpdate refresh slot0 rows ord (p + 1) q sts cols qd d
  else (sts, cols, qd, d)

@[specialize unmount]
private partial def idxRemove [Inhabited S] (unmount : Bool → UInt32 → S → BaseIO Unit)
    (ord bases : @& UInt32Array) (p q : UInt32) (sts : Array S) (s2v : UInt32Array)
    : BaseIO (Array S × UInt32Array) := do
  if p < q then
    let i := ord.uget p
    let st := sts[i.toNat]!
    let sts := sts.set! i.toNat default
    unmount true (bases.uget i) st
    idxRemove unmount ord bases (p + 1) q sts (s2v.uset i INVALID_ID)
  else return (sts, s2v)

private partial def popN (a : UInt32Array) (n : UInt32) : UInt32Array :=
  if n == 0 then a else popN a.pop (n - 1)

/-- Makes the list show `rows`, in order, matching rows to instances by position -/
@[specialize mount rest unmount refresh]
def KeyedComps.reconcileIndexed {Row : Type} [Inhabited S] [Inhabited Row] [RowStore Cols Row] (mi : MountInfo)
    (mount : UInt32 → UInt32 → Row → BaseIO S) (rest : S → BaseIO S)
    (unmount : Bool → UInt32 → S → BaseIO Unit)
    (refresh : Cols → UInt32 → UInt32 → S → UInt32 → S × UInt32)
    (rows : Array Row) (kc : KeyedComps Cols S) : BaseIO (KeyedComps Cols S) := do
  if kc.len == 0 then
    return (← kc.append mi mount rest (fun () j => ((), rows[j.toNat]!)) rows.size.toUInt32 ()).2
  if rows.isEmpty then return ← kc.clear mi.leaf unmount
  let m := rows.size.toUInt32
  let ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  let keep := if m < len then m else len
  let (sts, cols, q, d) := idxUpdate refresh slot0 rows ord 0 keep sts cols q d
  if m < len then
    let (sts, s2v) ← idxRemove unmount ord bases m len sts s2v
    return ⟨parent, anchor, slot0, m, sts, bases, popN ord (len - m), s2v, cols, q, d, hBase, rBase, rEnd, false⟩
  let kc : KeyedComps Cols S := ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩
  return (← kc.append mi mount rest (fun () j => ((), rows[(len + j).toNat]!)) (m - len) ()).2

/-! ### Tables -/

structure Table (σ Cols S Row : Type) where
  list    : σ → KeyedComps Cols S
  /-- Stores the list (and marks the state's "an instance below needs a flush" bit). -/
  setList : σ → KeyedComps Cols S → σ
  link    : BaseIO Link
  info    : Link → MountInfo
  /-- `mount st link slot base row`: an instance's record and state (reads `st`'s reactives). -/
  mount   : σ → Link → UInt32 → UInt32 → Row → BaseIO S
  /-- What each instance mounts after the batch (children, lists, its mount hook). -/
  rest    : S → BaseIO S
  /-- `unmount detach base st`: releases an instance's handles (and removes its DOM). -/
  unmount : Bool → UInt32 → S → BaseIO Unit
  /-- `refresh st cols i slot inst bits`: recomputes props marked in `bits`; returns dirty bits. -/
  refresh : σ → Cols → UInt32 → UInt32 → S → UInt32 → S × UInt32

/-- A field of a table's rows: its column, and which props of the row's instance read it. -/
structure Field (σ Cols S α : Type) [Columnar α] where
  col    : Cols → Columnar.Col α
  setCol : Cols → Columnar.Col α → Cols
  /-- The instance's dirty bits when the field changes (`0`: no prop reads it). -/
  bits   : UInt32
  /-- `push st cols i slot inst`: the instance with its props recomputed from the columns. -/
  push   : σ → Cols → UInt32 → UInt32 → S → S

@[specialize] private partial def rowsLoop {Row : Type} [RowStore Cols Row] (cols : @& Cols) (ord : @& UInt32Array)
    (p : UInt32) (out : Array Row) : Array Row :=
  if p < ord.size then rowsLoop cols ord (p + 1) (out.push (RowStore.getRow cols (ord.uget p))) else out

namespace Table

variable {σ Row : Type} [Inhabited Cols] [Inhabited S] [RowStore Cols Row]

/-- Runs `f` on the list taken out of the state first, so its arrays stay exclusive (no copy). -/
@[inline] def withList {α : Type} (t : Table σ Cols S Row)
    (f : σ → KeyedComps Cols S → BaseIO (α × KeyedComps Cols S)) : StateT σ BaseIO α := fun st => do
  let kc := t.list st
  let st := t.setList st default
  let (a, kc) ← f st kc
  pure (a, t.setList st kc)

@[inline] def modifyList (t : Table σ Cols S Row) (f : KeyedComps Cols S → BaseIO (KeyedComps Cols S))
    : StateT σ BaseIO Unit :=
  t.withList fun _ kc => return ((), ← f kc)

@[inline] def size (t : Table σ Cols S Row) : StateT σ BaseIO UInt32 := fun st => pure ((t.list st).size, st)
@[inline] def slotAt (t : Table σ Cols S Row) (p : UInt32) : StateT σ BaseIO SlotId :=
  fun st => pure ((t.list st).slotAt p, st)
@[inline] def isLive (t : Table σ Cols S Row) (slot : SlotId) : StateT σ BaseIO Bool :=
  fun st => pure ((t.list st).isLive slot, st)

/-- Adds `count` rows made by `step` (which threads `seed`) at the end, mounted in one batch. -/
@[inline] def append {α : Type} [Inhabited α] (t : Table σ Cols S Row) (count : UInt32) (seed : α)
    (step : α → UInt32 → α × Row) : StateT σ BaseIO α := fun st => do
  let link ← t.link
  t.withList (fun st kc => kc.append (t.info link) (t.mount st link) t.rest step count seed) st

@[inline] def appendN (t : Table σ Cols S Row) (count : UInt32) (gen : UInt32 → Row) : StateT σ BaseIO Unit :=
  fun st => do
    let ((), st) ← t.append count () (fun u i => (u, gen i)) st
    pure ((), st)

@[inline] def add (t : Table σ Cols S Row) (r : Row) : StateT σ BaseIO SlotId := fun st => do
  let kc := t.list st
  let s : SlotId := ⟨kc.slot0 + kc.states.size.toUInt32⟩
  let ((), st) ← t.append 1 () (fun u _ => (u, r)) st
  pure (s, st)

@[inline] def push (t : Table σ Cols S Row) (r : Row) : StateT σ BaseIO Unit :=
  t.append 1 () (fun u _ => (u, r))

@[inline] def clear (t : Table σ Cols S Row) : StateT σ BaseIO Unit := fun st => do
  let link ← t.link
  t.modifyList (KeyedComps.clear (t.info link).leaf t.unmount) st

@[inline] def remove (t : Table σ Cols S Row) (slot : SlotId) : StateT σ BaseIO Unit :=
  t.modifyList (KeyedComps.removeSlot (t.unmount true) slot)

@[inline] def move (t : Table σ Cols S Row) (slot : SlotId) (to : UInt32) : StateT σ BaseIO Unit :=
  t.modifyList (KeyedComps.move slot to)

@[inline] def toArray (t : Table σ Cols S Row) : StateT σ BaseIO (Array Row) := fun st => do
  let kc := t.list st
  pure (rowsLoop kc.cols kc.order 0 (Array.mkEmpty kc.len.toNat), st)

/-- Makes the table hold `rows`, in order, keeping the instance (and DOM) of each row whose `key` it already had -/
@[inline] def setAll {K : Type} [BEq K] [Hashable K] [Columnar K] [Inhabited K] [Inhabited Row] (t : Table σ Cols S Row)
    (rows : Array Row) (key : Row → K) : StateT σ BaseIO Unit := fun st => do
  let link ← t.link
  t.withList (fun st kc => return ((),
    ← kc.reconcile (t.info link) (t.mount st link) t.rest t.unmount (t.refresh st) key rows)) st

/-- Makes the table hold `rows`, in order, matching them to its rows by position -/
@[inline] def setAllIndexed [Inhabited Row] (t : Table σ Cols S Row) (rows : Array Row) : StateT σ BaseIO Unit :=
  fun st => do
    let link ← t.link
    t.withList (fun st kc => return ((),
      ← kc.reconcileIndexed (t.info link) (t.mount st link) t.rest t.unmount (t.refresh st) rows)) st

@[inline] def get {α : Type} [Columnar α] [Inhabited α] (t : Table σ Cols S Row) (f : Field σ Cols S α)
    (slot : SlotId) : StateT σ BaseIO α :=
  fun st => pure ((t.list st).getField f.col slot, st)

@[inline] def modify {α : Type} [Columnar α] (t : Table σ Cols S Row) (f : Field σ Cols S α)
    (slot : SlotId) (g : α → α) : StateT σ BaseIO Unit :=
  t.withList fun st kc => return ((), ← kc.modifyField f.col f.setCol f.bits (f.push st) slot g)

@[inline] def set {α : Type} [Columnar α] (t : Table σ Cols S Row) (f : Field σ Cols S α)
    (slot : SlotId) (v : α) : StateT σ BaseIO Unit :=
  t.modify f slot fun _ => v

end Table

end Shief.Collection
