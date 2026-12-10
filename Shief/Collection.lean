import Shief.Runtime.Types
import Shief.Runtime.OpBuf
import Shief.Runtime.Host

namespace Shief.Collection

open Shief.Runtime

partial def clearArray {α : Type} (a : Array α) : Array α :=
  if a.size == 0 then a else clearArray a.pop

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
  -- Bit `k` of the result is set when field `k` changed.
  writeRow  : Cols → UInt32 → Row → Cols × UInt32

class _root_.Shief.Store (Row : Type) where
  Cols : Type
  [rowStore : RowStore Cols Row]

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

-- The `State` of a component used (by itself, through a list) while it is being defined.
abbrev AnyState := NonScalar

-- Every operation destructures and rebuilds it so the arrays stay exclusive and update in place.
-- Slot `slot0 + i` is never reused (not even after `clear`), so a stale `SlotId` is never live again.
structure KeyedComps (Cols S : Type) where
  parentNode   : NodeId
  anchor       : NodeId
  slot0        : UInt32
  len          : UInt32
  states       : Array S
  bases        : UInt32Array
  order        : UInt32Array
  slotToVisual : UInt32Array
  cols         : Cols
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
  if bits == 0 then (q, d) else
  let m := q.uget i
  if m == 0 then (q.uset i bits, d.push i) else (q.uset i (m ||| bits), d)

abbrev Touch (E Cols S : Type) := E → Cols → UInt32 → UInt32 → UInt32 → S → S × UInt32

@[inline] private def touchAt {E : Type} [Inhabited S] (env : E) (touch : Touch E Cols S) (cols : @& Cols)
    (slot0 bits i : UInt32) (sts : Array S) (q d : UInt32Array) : Array S × UInt32Array × UInt32Array :=
  let st := sts[i.toNat]!
  let sts := sts.set! i.toNat default
  let (st, m) := touch env cols i (slot0 + i) bits st
  let (q, d) := enqueue q d i m
  (sts.set! i.toNat st, q, d)

structure MountInfo where
  tmpl   : TemplateId
  stride : UInt32
  recU32 : UInt32
  recF64 : UInt32
  -- No children, lists or mount hook: nothing to do after the record and nothing to release.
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

abbrev Mount (E Cols S : Type) := E → Cols → UInt32 → UInt32 → UInt32 → BaseIO S

@[specialize mount step]
private partial def compMountLoop {α Row E : Type} [Inhabited S] [RowStore Cols Row] (env : E)
    (mount : Mount E Cols S) (step : α → UInt32 → α × Row)
    (i count base stride vis slot0 : UInt32) (seed : α)
    (sts : Array S) (bases ord s2v q : UInt32Array) (cols : Cols) : BaseIO (CompAcc α Cols S) := do
  if i < count then
    let (seed, row) := step seed i
    let idx := sts.size.toUInt32
    let slot := slot0 + idx
    OpBuf.wireU32 slot
    let cols := RowStore.pushRow cols row
    let st ← mount env cols idx slot base
    compMountLoop env mount step (i + 1) count (base + stride) stride (vis + 1) slot0 seed
      (sts.push st) (bases.push base) (ord.push idx) (s2v.push vis) (q.push 0) cols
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

@[specialize mount rest step]
def KeyedComps.append {α Row E : Type} [Inhabited S] [RowStore Cols Row] (mi : MountInfo) (env : E)
    (mount : Mount E Cols S) (rest : S → BaseIO S)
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
  let acc ← compMountLoop env mount step 0 count base mi.stride len slot0 seed sts bases ord s2v q cols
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

-- Its handles may be reused, so the list is no longer `contiguous`.
@[specialize unmount]
def KeyedComps.removeSlot [Inhabited S] (unmount : Bool → UInt32 → S → BaseIO Unit) (slot : SlotId)
    (kc : KeyedComps Cols S) : BaseIO (KeyedComps Cols S) := do
  let idx? := kc.index? slot
  let ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  let some i := idx?
    | return ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩
  let st := sts[i.toNat]!
  let sts := sts.set! i.toNat default
  unmount true (bases.uget i) st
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

@[specialize f]
def KeyedComps.forEach [Inhabited S] (f : Bool → UInt32 → S → BaseIO Unit) (detach : Bool)
    (kc : @& KeyedComps Cols S) : BaseIO Unit :=
  compEachLoop f detach 0 kc.len kc.order kc.bases kc.states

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

@[specialize col setCol touch f]
def KeyedComps.modifyField {α E : Type} [Columnar α] [Inhabited S]
    (col : Cols → Columnar.Col α) (setCol : Cols → Columnar.Col α → Cols) (bits : UInt32)
    (env : E) (touch : Touch E Cols S) (slot : SlotId) (f : α → α) (kc : KeyedComps Cols S) : KeyedComps Cols S :=
  let idx? := kc.index? slot
  let ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  match idx? with
  | none => ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩
  | some i =>
    let c := col cols
    let cols := setCol cols default
    let cols := setCol cols (Columnar.set c i (f (Columnar.get c i)))
    let (sts, q, d) := if bits == 0 then (sts, q, d) else touchAt env touch cols slot0 bits i sts q d
    ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩

@[specialize touch]
def KeyedComps.touchSlot {E : Type} [Inhabited S] (env : E) (touch : Touch E Cols S) (bits : UInt32) (slot : SlotId)
    (kc : KeyedComps Cols S) : KeyedComps Cols S :=
  let idx? := kc.index? slot
  let ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  match idx? with
  | none => ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩
  | some i =>
    let (sts, q, d) := touchAt env touch cols slot0 bits i sts q d
    ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩

@[specialize touch]
private partial def compTouchLoop {E : Type} [Inhabited S] (env : E) (touch : Touch E Cols S)
    (bits slot0 : UInt32) (cols : @& Cols) (p len : UInt32) (ord : @& UInt32Array) (sts : Array S) (q d : UInt32Array)
    : Array S × UInt32Array × UInt32Array :=
  if p < len then
    let (sts, q, d) := touchAt env touch cols slot0 bits (ord.uget p) sts q d
    compTouchLoop env touch bits slot0 cols (p + 1) len ord sts q d
  else (sts, q, d)

@[specialize touch]
def KeyedComps.touchAll {E : Type} [Inhabited S] (env : E) (touch : Touch E Cols S) (bits : UInt32)
    (kc : KeyedComps Cols S) : KeyedComps Cols S :=
  let ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  let (sts, q, d) := compTouchLoop env touch bits slot0 cols 0 len ord sts q d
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

@[specialize flush]
def KeyedComps.flushDirty {E : Type} [Inhabited S] (env : E)
    (flush : E → Cols → UInt32 → UInt32 → UInt32 → UInt32 → S → BaseIO S)
    (kc : KeyedComps Cols S) : BaseIO (KeyedComps Cols S) := do
  if kc.dirty.size == 0 then return kc
  let ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  let (sts, q) ← compFlushLoop env flush 0 slot0 cols d bases s2v sts q
  return ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d.clear, hBase, rBase, rEnd, contig⟩

@[specialize step]
def KeyedComps.dispatch {β E : Type} [Inhabited S] (env : E)
    (step : E → Cols → UInt32 → UInt32 → UInt32 → S → BaseIO (β × S × Bool))
    (slot : SlotId) (kc : KeyedComps Cols S) : BaseIO (Option β × KeyedComps Cols S) := do
  let idx? := kc.index? slot
  let ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  let some i := idx?
    | return (none, ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩)
  let st := sts[i.toNat]!
  let sts := sts.set! i.toNat default
  let (b, st, dirty) ← step env cols i slot.raw (bases.uget i) st
  let (q, d) := enqueue q d i (if dirty then 1 else 0)
  return (some b, ⟨parent, anchor, slot0, len, sts.set! i.toNat st, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩)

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
  used  : UInt32Array

@[specialize key refresh]
private partial def recMatch {K Row E : Type} [BEq K] [Hashable K] [Columnar K] [Inhabited S] [Inhabited Row]
    [RowStore Cols Row] (key : Row → K) (env : E) (refresh : Touch E Cols S)
    (slot0 : UInt32) (rows : @& Array Row) (j : Nat) (acc : RecAcc K Cols S Row) : RecAcc K Cols S Row :=
  if h : j < rows.size then
    let row := rows[j]
    let ⟨idx, sts, cols, q, d, want, fresh, used⟩ := acc
    let (i, idx) := idx.take (key row)
    if i == INVALID_ID then
      recMatch key env refresh slot0 rows (j + 1) ⟨idx, sts, cols, q, d, want.push INVALID_ID, fresh.push row, used⟩
    else
      let used := used.uset i 1
      let (cols, fb) := RowStore.writeRow cols i row
      let (sts, q, d) := if fb == 0 then (sts, q, d) else touchAt env refresh cols slot0 fb i sts q d
      recMatch key env refresh slot0 rows (j + 1) ⟨idx, sts, cols, q, d, want.push i, fresh, used⟩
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

private partial def recPositions (want : @& UInt32Array) (j : UInt32) (a : UInt32Array) : UInt32Array :=
  if j < want.size then recPositions want (j + 1) (a.uset (want.uget j) j) else a

private partial def recSeq (pos ord : @& UInt32Array) (p : UInt32) (out : UInt32Array) : UInt32Array :=
  if p < ord.size then recSeq pos ord (p + 1) (out.push (pos.uget (ord.uget p))) else out

private partial def recMove (parent : NodeId) (want bases s2v stay : @& UInt32Array) (j : UInt32) (next : NodeId)
    : BaseIO Unit := do
  if j > 0 then
    let i := want.uget (j - 1)
    if stay.uget (s2v.uget i) == 0 then OpBuf.insertBefore parent ⟨bases.uget i⟩ next
    recMove parent want bases s2v stay (j - 1) ⟨bases.uget i⟩

@[specialize mount rest unmount refresh key]
def KeyedComps.reconcile {K Row E : Type} [BEq K] [Hashable K] [Columnar K] [Inhabited K] [Inhabited S]
    [Inhabited Row] [RowStore Cols Row] (mi : MountInfo) (env : E)
    (mount : Mount E Cols S) (rest : S → BaseIO S) (unmount : Bool → UInt32 → S → BaseIO Unit)
    (refresh : Touch E Cols S) (key : Row → K) (rows : Array Row) (kc : KeyedComps Cols S)
    : BaseIO (KeyedComps Cols S) := do
  if kc.len == 0 then
    return (← kc.append mi env mount rest (fun () j => ((), rows[j.toNat]!)) rows.size.toUInt32 ()).2
  if rows.isEmpty then return ← kc.clear mi.leaf unmount
  let ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  let idx := recIndex key cols ord 0 len (KeyIndex.new len)
  let n := sts.size.toUInt32
  let ⟨_, sts, cols, q, d, want, fresh, used⟩ := recMatch key env refresh slot0 rows 0
    ⟨idx, sts, cols, q, d, .mkEmpty rows.size.toUInt32, #[], fillU32 (.mkEmpty n) 0 n⟩
  let (sts, s2v, keep, removed) ← recRemove unmount ord bases used 0 len sts s2v (.mkEmpty len) false
  let first := sts.size.toUInt32
  let kc : KeyedComps Cols S :=
    ⟨parent, anchor, slot0, keep.size, sts, bases, keep, s2v, cols, q, d, hBase, rBase, rEnd, contig && !removed⟩
  let (_, kc) ← kc.append mi env mount rest (fun () j => ((), fresh[j.toNat]!)) fresh.size.toUInt32 ()
  let want := recFill want 0 first
  let ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  let stay := lisMarks (recSeq (recPositions want 0 (fillU32 (.mkEmpty sts.size.toUInt32) 0 sts.size.toUInt32)) ord 0
    (.mkEmpty len))
  recMove parent want bases s2v stay want.size anchor
  return ⟨parent, anchor, slot0, len, sts, bases, want, recPositions want 0 s2v, cols, q, d, hBase, rBase, rEnd, contig⟩

@[specialize refresh]
private partial def idxUpdate {Row E : Type} [Inhabited S] [Inhabited Row] [RowStore Cols Row]
    (env : E) (refresh : Touch E Cols S) (slot0 : UInt32) (rows : @& Array Row)
    (ord : @& UInt32Array) (p q : UInt32) (sts : Array S) (cols : Cols) (qd d : UInt32Array)
    : Array S × Cols × UInt32Array × UInt32Array :=
  if p < q then
    let i := ord.uget p
    let (cols, fb) := RowStore.writeRow cols i rows[p.toNat]!
    let (sts, qd, d) := if fb == 0 then (sts, qd, d) else touchAt env refresh cols slot0 fb i sts qd d
    idxUpdate env refresh slot0 rows ord (p + 1) q sts cols qd d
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

@[specialize mount rest unmount refresh]
def KeyedComps.reconcileIndexed {Row E : Type} [Inhabited S] [Inhabited Row] [RowStore Cols Row] (mi : MountInfo)
    (env : E) (mount : Mount E Cols S) (rest : S → BaseIO S) (unmount : Bool → UInt32 → S → BaseIO Unit)
    (refresh : Touch E Cols S) (rows : Array Row) (kc : KeyedComps Cols S) : BaseIO (KeyedComps Cols S) := do
  if kc.len == 0 then
    return (← kc.append mi env mount rest (fun () j => ((), rows[j.toNat]!)) rows.size.toUInt32 ()).2
  if rows.isEmpty then return ← kc.clear mi.leaf unmount
  let m := rows.size.toUInt32
  let ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  let keep := if m < len then m else len
  let (sts, cols, q, d) := idxUpdate env refresh slot0 rows ord 0 keep sts cols q d
  if m < len then
    let (sts, s2v) ← idxRemove unmount ord bases m len sts s2v
    return ⟨parent, anchor, slot0, m, sts, bases, popN ord (len - m), s2v, cols, q, d, hBase, rBase, rEnd, false⟩
  let kc : KeyedComps Cols S := ⟨parent, anchor, slot0, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩
  return (← kc.append mi env mount rest (fun () j => ((), rows[(len + j).toNat]!)) (m - len) ()).2

-- A list of a stateless type keeps no `S`: `recordP`, `patch` and `release` stand in for `record`, `flush` and `unmount`.
structure Kid (S P O : Type) where
  link     : BaseIO Link
  info     : Link → MountInfo
  init     : UInt32 → UInt32 → Link → P → S
  record   : S → BaseIO Unit
  rest     : S → BaseIO S
  setProps : S → P → S
  flush    : S → BaseIO S
  dispatch : UInt32 → S → BaseIO (Unit × S)
  takeOut  : S → Array O × S
  dirty    : S → Bool
  unmount  : S → Bool → BaseIO Unit
  recordP  : P → BaseIO Unit := fun _ => pure ()
  patch    : UInt32 → UInt32 → UInt64 → P → BaseIO Unit := fun _ _ _ _ => pure ()
  release  : UInt32 → Bool → BaseIO Unit := fun _ _ => pure ()

instance {S P O : Type} [Inhabited S] : Inhabited (Kid S P O) :=
  ⟨{ link := pure {}, info := fun _ => default, init := fun _ _ _ _ => default, record := fun _ => pure ()
     rest := fun s => pure s, setProps := fun s _ => s, flush := fun s => pure s, dispatch := fun _ s => pure ((), s)
     takeOut := fun s => (#[], s), dirty := fun _ => false, unmount := fun _ _ => pure () }⟩

@[inline] def Kid.mount {P O : Type} (k : Kid S P O) (parent anchor : NodeId) (hBase : UInt32) (p : P)
    : BaseIO S := do
  let link ← k.link
  let mi := k.info link
  let base ← OpBuf.allocNodesReuse mi.stride
  OpBuf.mountHead mi.tmpl parent anchor 1 mi.stride ⟨base⟩ hBase mi.recU32 mi.recF64
  let st := k.init base hBase link p
  k.record st
  OpBuf.mountEnd
  k.rest st

structure Table (σ Cols I O : Type) where
  list      : σ → KeyedComps Cols I
  -- `true` also marks the parent's "an instance below needs a flush" bit.
  setList   : σ → KeyedComps Cols I → Bool → σ
  link      : BaseIO Link
  info      : Link → MountInfo
  fieldBits : UInt32 → UInt32
  mount     : Mount (σ × Link) Cols I
  rest      : I → BaseIO I
  unmount   : Bool → UInt32 → I → BaseIO Unit
  touch     : Touch σ Cols I
  flush     : σ × Link → Cols → UInt32 → UInt32 → UInt32 → UInt32 → I → BaseIO I
  step      : σ × Link → Cols → UInt32 → UInt32 → UInt32 → I → BaseIO (Array O × I × Bool)

structure Field (Cols α : Type) [Columnar α] where
  col    : Cols → Columnar.Col α
  setCol : Cols → Columnar.Col α → Cols
  bit    : UInt32

@[specialize] private partial def rowsLoop {Row : Type} [RowStore Cols Row] (cols : @& Cols) (ord : @& UInt32Array)
    (p : UInt32) (out : Array Row) : Array Row :=
  if p < ord.size then rowsLoop cols ord (p + 1) (out.push (RowStore.getRow cols (ord.uget p))) else out

namespace Table

@[inline] def stateful {σ P O : Type} [Inhabited S] (list : σ → KeyedComps Cols S)
    (setList : σ → KeyedComps Cols S → Bool → σ) (k : Kid S P O)
    (props : σ → Cols → UInt32 → UInt32 → P) (fieldBits : UInt32 → UInt32) : Table σ Cols S O where
  list := list
  setList := setList
  link := k.link
  info := k.info
  fieldBits := fieldBits
  mount env cols i slot base := do
    let c := k.init base 0 env.2 (props env.1 cols i slot)
    k.record c
    pure c
  rest := k.rest
  unmount d _ c := k.unmount c d
  touch st cols i slot _ c :=
    let c := k.setProps c (props st cols i slot)
    (c, if k.dirty c then 1 else 0)
  flush _ _ _ _ _ _ c := k.flush c
  step _ _ _ _ _ c := do
    let ((), c) ← k.dispatch (← In.levelTag) c
    let (out, c) := k.takeOut c
    pure (out, c, k.dirty c)

@[inline] def stateless {σ P O : Type} (list : σ → KeyedComps Cols Unit)
    (setList : σ → KeyedComps Cols Unit → Bool → σ) (k : Kid S P O)
    (props : σ → Cols → UInt32 → UInt32 → P) (fieldBits : UInt32 → UInt32) : Table σ Cols Unit O where
  list := list
  setList := setList
  link := k.link
  info := k.info
  fieldBits := fieldBits
  mount env cols i slot _ := k.recordP (props env.1 cols i slot)
  rest u := pure u
  unmount d base _ := k.release base d
  touch _ _ _ _ bits u := (u, bits)
  flush env cols i slot base bits _ := k.patch base env.2.patchBase bits.toUInt64 (props env.1 cols i slot)
  step env cols i slot base u := do
    let c := k.init base 0 env.2 (props env.1 cols i slot)
    let ((), c) ← k.dispatch (← In.levelTag) c
    pure ((k.takeOut c).1, u, false)

variable {σ I O Row : Type} [Inhabited Cols] [Inhabited I] [RowStore Cols Row]

-- Takes the list out of the state first, so its arrays stay exclusive (no copy).
@[inline] def withList {α : Type} (t : Table σ Cols I O)
    (f : σ → KeyedComps Cols I → BaseIO (α × KeyedComps Cols I)) : StateT σ BaseIO α := fun st => do
  let kc := t.list st
  let st := t.setList st default false
  let (a, kc) ← f st kc
  pure (a, t.setList st kc true)

@[inline] def modifyList (t : Table σ Cols I O) (f : KeyedComps Cols I → BaseIO (KeyedComps Cols I))
    : StateT σ BaseIO Unit :=
  t.withList fun _ kc => return ((), ← f kc)

@[inline] def size (t : Table σ Cols I O) : StateT σ BaseIO UInt32 := fun st => pure ((t.list st).size, st)
@[inline] def slotAt (t : Table σ Cols I O) (p : UInt32) : StateT σ BaseIO SlotId :=
  fun st => pure ((t.list st).slotAt p, st)
@[inline] def isLive (t : Table σ Cols I O) (slot : SlotId) : StateT σ BaseIO Bool :=
  fun st => pure ((t.list st).isLive slot, st)

@[inline] def append {α : Type} [Inhabited α] (t : Table σ Cols I O) (count : UInt32) (seed : α)
    (step : α → UInt32 → α × Row) : StateT σ BaseIO α := fun st => do
  let link ← t.link
  t.withList (fun st kc => kc.append (t.info link) (st, link) t.mount t.rest step count seed) st

@[inline] def appendN (t : Table σ Cols I O) (count : UInt32) (gen : UInt32 → Row) : StateT σ BaseIO Unit :=
  fun st => do
    let ((), st) ← t.append count () (fun u i => (u, gen i)) st
    pure ((), st)

@[inline] def add (t : Table σ Cols I O) (r : Row) : StateT σ BaseIO SlotId := fun st => do
  let kc := t.list st
  let s : SlotId := ⟨kc.slot0 + kc.states.size.toUInt32⟩
  let ((), st) ← t.append 1 () (fun u _ => (u, r)) st
  pure (s, st)

@[inline] def push (t : Table σ Cols I O) (r : Row) : StateT σ BaseIO Unit :=
  t.append 1 () (fun u _ => (u, r))

@[inline] def clear (t : Table σ Cols I O) : StateT σ BaseIO Unit := fun st => do
  let link ← t.link
  t.modifyList (KeyedComps.clear (t.info link).leaf t.unmount) st

@[inline] def remove (t : Table σ Cols I O) (slot : SlotId) : StateT σ BaseIO Unit :=
  t.modifyList (KeyedComps.removeSlot t.unmount slot)

@[inline] def move (t : Table σ Cols I O) (slot : SlotId) (to : UInt32) : StateT σ BaseIO Unit :=
  t.modifyList (KeyedComps.move slot to)

@[inline] def toArray (t : Table σ Cols I O) : StateT σ BaseIO (Array Row) := fun st => do
  let kc := t.list st
  pure (rowsLoop kc.cols kc.order 0 (Array.mkEmpty kc.len.toNat), st)

@[inline] def refresh (t : Table σ Cols I O) (env : σ × Link) (cols : Cols) (i slot fb : UInt32) (c : I) : I × UInt32 :=
  let b := t.fieldBits fb
  if b == 0 then (c, 0) else t.touch env.1 cols i slot b c

@[inline] def setAll {K : Type} [BEq K] [Hashable K] [Columnar K] [Inhabited K] [Inhabited Row]
    (t : Table σ Cols I O) (rows : Array Row) (key : Row → K) : StateT σ BaseIO Unit := fun st => do
  let link ← t.link
  t.withList (fun st kc => return ((),
    ← kc.reconcile (t.info link) (st, link) t.mount t.rest t.unmount t.refresh key rows)) st

@[inline] def setAllIndexed [Inhabited Row] (t : Table σ Cols I O) (rows : Array Row) : StateT σ BaseIO Unit :=
  fun st => do
    let link ← t.link
    t.withList (fun st kc => return ((),
      ← kc.reconcileIndexed (t.info link) (st, link) t.mount t.rest t.unmount t.refresh rows)) st

@[inline] def get {α : Type} [Columnar α] [Inhabited α] (t : Table σ Cols I O) (f : Field Cols α)
    (slot : SlotId) : StateT σ BaseIO α :=
  fun st => pure ((t.list st).getField f.col slot, st)

@[inline] def modify {α : Type} [Columnar α] (t : Table σ Cols I O) (f : Field Cols α)
    (slot : SlotId) (g : α → α) : StateT σ BaseIO Unit :=
  t.withList fun st kc => pure ((), kc.modifyField f.col f.setCol (t.fieldBits f.bit) st t.touch slot g)

@[inline] def set {α : Type} [Columnar α] (t : Table σ Cols I O) (f : Field Cols α)
    (slot : SlotId) (v : α) : StateT σ BaseIO Unit :=
  t.modify f slot fun _ => v

@[inline] def touchSlot (t : Table σ Cols I O) (slot : SlotId) (bits : UInt32) (st : σ) : σ :=
  let kc := t.list st
  let st := t.setList st default false
  t.setList st (kc.touchSlot st t.touch bits slot) false

@[inline] def touchAll (t : Table σ Cols I O) (bits : UInt32) (st : σ) : σ :=
  let kc := t.list st
  let st := t.setList st default false
  t.setList st (kc.touchAll st t.touch bits) false

@[inline] def flushDirty (t : Table σ Cols I O) (st : σ) : BaseIO σ := do
  if !(t.list st).hasDirty then return st
  let link ← t.link
  let kc := t.list st
  let st := t.setList st default false
  let kc ← kc.flushDirty (st, link) t.flush
  return t.setList st kc false

partial def flushAllLoop {E Cols S : Type} [Inhabited S]
    (env : E) (flush : E → Cols → UInt32 → UInt32 → UInt32 → UInt32 → S → BaseIO S)
    (cols : @& Cols) (bases order : @& UInt32Array)
    (slot0 len p : UInt32) (sts : Array S) : BaseIO (Array S) := do
  if p >= len then return sts
  let i := order.uget p
  let base := bases.uget i
  let st := sts[i.toNat]!
  let sts := sts.set! i.toNat default
  let st ← flush env cols i (slot0 + i) base 0 st
  flushAllLoop env flush cols bases order slot0 len (p + 1) (sts.set! i.toNat st)

@[inline] def flushAll (t : Table σ Cols I O) (st : σ) : BaseIO σ := do
  if (t.list st).len == 0 then return st
  let link ← t.link
  let kc := t.list st
  let st := t.setList st default false
  let ⟨parentNode, anchor, slot0, len, states, bases, order, slotToVisual, cols, queued, dirty,
       hBase, rangeBase, rangeEnd, contiguous⟩ := kc
  let states ← flushAllLoop (st, link) t.flush cols bases order slot0 len 0 states
  let kc : KeyedComps Cols I := ⟨parentNode, anchor, slot0, len, states, bases, order, slotToVisual,
    cols, queued, dirty, hBase, rangeBase, rangeEnd, contiguous⟩
  return t.setList st kc false

@[inline] def dispatchSlot (t : Table σ Cols I O) (slot : SlotId) : StateT σ BaseIO (Option (Array O)) := fun st => do
  let link ← t.link
  let kc := t.list st
  let st := t.setList st default false
  let (r, kc) ← kc.dispatch (st, link) t.step slot
  return (r, t.setList st kc kc.hasDirty)

@[inline] def release (t : Table σ Cols I O) (st : σ) : BaseIO Unit :=
  (t.list st).forEach t.unmount false

end Table

inductive TableOp where
  | clear
  | append (first count : UInt32)
  | remove (idx : UInt32)
  | move (idx beforeIdx : UInt32)
  deriving Inhabited

structure TableData (Cols : Type) where
  slot0        : UInt32 := 0
  len          : UInt32 := 0
  count        : UInt32 := 0
  order        : UInt32Array := UInt32Array.empty
  slotToVisual : UInt32Array := UInt32Array.empty
  cols         : Cols
  dirtyFields  : UInt32Array := UInt32Array.empty
  dirtyList    : UInt32Array := UInt32Array.empty
  ops          : Array TableOp := #[]
  deriving Inhabited

@[inline] def TableData.empty {Cols Row : Type} [RowStore Cols Row] (cap : UInt32 := 64) : TableData Cols :=
  ⟨0, 0, 0, .mkEmpty cap, .mkEmpty cap, RowStore.emptyCols cap, .mkEmpty cap, .mkEmpty 16, #[]⟩

@[inline] def TableData.index? {Cols : Type} (td : @& TableData Cols) (slot : SlotId) : Option UInt32 :=
  let i := slot.raw - td.slot0
  if slot.raw >= td.slot0 && i < td.slotToVisual.size && td.slotToVisual.uget i != INVALID_ID then some i
  else none

@[inline] def TableData.isLive {Cols : Type} (td : @& TableData Cols) (slot : SlotId) : Bool :=
  (td.index? slot).isSome

@[inline] def TableData.size {Cols : Type} (td : @& TableData Cols) : UInt32 := td.len

@[inline] def TableData.hasPending {Cols : Type} (td : @& TableData Cols) : Bool :=
  !td.ops.isEmpty || td.dirtyList.size != 0

@[inline] def TableData.slotAt {Cols : Type} (td : @& TableData Cols) (p : UInt32) : SlotId :=
  if p < td.len then ⟨td.slot0 + td.order.uget p⟩ else .none

@[inline] def TableData.getField {Cols α : Type} [Columnar α] [Inhabited α] (col : Cols → Columnar.Col α)
    (td : @& TableData Cols) (slot : SlotId) : α :=
  match td.index? slot with
  | some i => Columnar.get (col td.cols) i
  | none => default

private structure TdAppendAcc (α Cols : Type) where
  seed : α
  ord  : UInt32Array
  s2v  : UInt32Array
  cols : Cols
  df   : UInt32Array
  deriving Inhabited

@[specialize step]
private partial def tdAppendLoop {α Cols Row : Type} [RowStore Cols Row]
    (step : α → UInt32 → α × Row) (i count idx vis : UInt32) (seed : α)
    (ord s2v : UInt32Array) (cols : Cols) (df : UInt32Array) : TdAppendAcc α Cols :=
  if i < count then
    let (seed, row) := step seed i
    tdAppendLoop step (i + 1) count (idx + 1) (vis + 1) seed
      (ord.push idx) (s2v.push vis) (RowStore.pushRow cols row) (df.push 0)
  else
    ⟨seed, ord, s2v, cols, df⟩

@[specialize step]
def TableData.append {α Cols Row : Type} [RowStore Cols Row]
    (step : α → UInt32 → α × Row) (count : UInt32) (seed : α)
    (td : TableData Cols) : α × TableData Cols :=
  let ⟨slot0, len, cnt, ord, s2v, cols, df, dl, ops⟩ := td
  if count == 0 then
    (seed, ⟨slot0, len, cnt, ord, s2v, cols, df, dl, ops⟩)
  else
    let acc := tdAppendLoop step 0 count cnt len seed ord s2v cols df
    (acc.seed, ⟨slot0, len + count, cnt + count, acc.ord, acc.s2v, acc.cols, acc.df, dl, ops.push (.append cnt count)⟩)

def TableData.clear {Cols Row : Type} [RowStore Cols Row] (td : TableData Cols) : TableData Cols :=
  let ⟨slot0, len, cnt, ord, s2v, cols, df, dl, ops⟩ := td
  if len == 0 && cnt == 0 && ops.isEmpty then
    ⟨slot0, len, cnt, ord, s2v, cols, df, dl, ops⟩
  else
    ⟨slot0 + cnt, 0, 0, ord.clear, s2v.clear, RowStore.clearCols cols, df.clear, dl.clear, #[.clear]⟩

def TableData.removeSlot {Cols : Type} (slot : SlotId) (td : TableData Cols) : TableData Cols :=
  let idx? := td.index? slot
  let ⟨slot0, len, cnt, ord, s2v, cols, df, dl, ops⟩ := td
  match idx? with
  | none => ⟨slot0, len, cnt, ord, s2v, cols, df, dl, ops⟩
  | some i =>
    let vis := s2v.uget i
    let (ord, s2v) := shiftDown ord (s2v.uset i INVALID_ID) vis (len - 1)
    ⟨slot0, len - 1, cnt, ord.pop, s2v, cols, df, dl, ops.push (.remove i)⟩

def TableData.move {Cols : Type} (slot : SlotId) (to : UInt32) (td : TableData Cols) : TableData Cols :=
  let idx? := td.index? slot
  let ⟨slot0, len, cnt, ord, s2v, cols, df, dl, ops⟩ := td
  match idx? with
  | none => ⟨slot0, len, cnt, ord, s2v, cols, df, dl, ops⟩
  | some i =>
    let vis := s2v.uget i
    let to := if to >= len then len - 1 else to
    if vis == to then
      ⟨slot0, len, cnt, ord, s2v, cols, df, dl, ops⟩
    else
      let beforeIdx := if to < vis then ord.uget to
        else if to + 1 < len then ord.uget (to + 1) else INVALID_ID
      let (ord, s2v) := if to < vis then shiftUp ord s2v vis to else shiftDown ord s2v vis to
      ⟨slot0, len, cnt, ord.uset to i, s2v.uset i to, cols, df, dl, ops.push (.move i beforeIdx)⟩

@[specialize col setCol f]
def TableData.modifyField {Cols α : Type} [Columnar α]
    (col : Cols → Columnar.Col α) (setCol : Cols → Columnar.Col α → Cols) (fieldBit : UInt32)
    (slot : SlotId) (f : α → α) (td : TableData Cols) : TableData Cols :=
  let idx? := td.index? slot
  let ⟨slot0, len, cnt, ord, s2v, cols, df, dl, ops⟩ := td
  match idx? with
  | none => ⟨slot0, len, cnt, ord, s2v, cols, df, dl, ops⟩
  | some i =>
    let c := col cols
    let cols := setCol cols default
    let cols := setCol cols (Columnar.set c i (f (Columnar.get c i)))
    let (df, dl) := enqueue df dl i fieldBit
    ⟨slot0, len, cnt, ord, s2v, cols, df, dl, ops⟩

private structure TdRecAcc (K Cols Row : Type) [Columnar K] where
  idx   : KeyIndex K
  cols  : Cols
  df    : UInt32Array
  dl    : UInt32Array
  want  : UInt32Array
  fresh : Array Row
  used  : UInt32Array

@[specialize key]
private partial def tdRecMatch {K Cols Row : Type} [BEq K] [Hashable K] [Columnar K] [Inhabited Row]
    [RowStore Cols Row] (key : Row → K) (rows : @& Array Row) (j : Nat)
    (acc : TdRecAcc K Cols Row) : TdRecAcc K Cols Row :=
  if h : j < rows.size then
    let row := rows[j]
    let ⟨idx, cols, df, dl, want, fresh, used⟩ := acc
    let (i, idx) := idx.take (key row)
    if i == INVALID_ID then
      tdRecMatch key rows (j + 1) ⟨idx, cols, df, dl, want.push INVALID_ID, fresh.push row, used⟩
    else
      let used := used.uset i 1
      let (cols, fb) := RowStore.writeRow cols i row
      let (df, dl) := enqueue df dl i fb
      tdRecMatch key rows (j + 1) ⟨idx, cols, df, dl, want.push i, fresh, used⟩
  else acc

private partial def tdRecRemove (ord used : @& UInt32Array) (p len : UInt32)
    (s2v keep : UInt32Array) (ops : Array TableOp) : UInt32Array × UInt32Array × Array TableOp :=
  if p < len then
    let i := ord.uget p
    if used.uget i == 0 then
      tdRecRemove ord used (p + 1) len (s2v.uset i INVALID_ID) keep (ops.push (.remove i))
    else
      tdRecRemove ord used (p + 1) len (s2v.uset i keep.size) (keep.push i) ops
  else (s2v, keep, ops)

private partial def tdRecMove (want s2v stay : @& UInt32Array) (j : UInt32) (next : UInt32)
    (ops : Array TableOp) : Array TableOp :=
  if j > 0 then
    let i := want.uget (j - 1)
    let ops := if stay.uget (s2v.uget i) == 0 then ops.push (.move i next) else ops
    tdRecMove want s2v stay (j - 1) i ops
  else ops

@[specialize key]
def TableData.reconcile {K Cols Row : Type} [BEq K] [Hashable K] [Columnar K] [Inhabited K]
    [Inhabited Row] [RowStore Cols Row] (key : Row → K) (rows : Array Row) (td : TableData Cols)
    : TableData Cols :=
  if td.len == 0 then
    if rows.isEmpty then td
    else (td.append (fun () j => ((), rows[j.toNat]!)) rows.size.toUInt32 ()).2
  else if rows.isEmpty then
    td.clear
  else
    let ⟨slot0, len, cnt, ord, s2v, cols, df, dl, ops⟩ := td
    let idx := recIndex key cols ord 0 len (KeyIndex.new len)
    let ⟨_, cols, df, dl, want, fresh, used⟩ := tdRecMatch key rows 0
      ⟨idx, cols, df, dl, .mkEmpty rows.size.toUInt32, #[], fillU32 (.mkEmpty cnt) 0 cnt⟩
    let (s2v, keep, ops) := tdRecRemove ord used 0 len s2v (.mkEmpty len) ops
    let first := cnt
    let td1 : TableData Cols := ⟨slot0, keep.size, cnt, keep, s2v, cols, df, dl, ops⟩
    let (_, td2) := td1.append (fun () j => ((), fresh[j.toNat]!)) fresh.size.toUInt32 ()
    let want := recFill want 0 first
    let ⟨slot0, len, cnt, ord, s2v, cols, df, dl, ops⟩ := td2
    let stay := lisMarks (recSeq (recPositions want 0 (fillU32 (.mkEmpty cnt) 0 cnt)) ord 0 (.mkEmpty len))
    let ops := tdRecMove want s2v stay want.size INVALID_ID ops
    ⟨slot0, len, cnt, want, recPositions want 0 s2v, cols, df, dl, ops⟩

-- `update` destructures `M` directly so `TableData Cols` stays exclusive (in-place mutation).
structure ModelTable (M Cols Row : Type) where
  getData : M → TableData Cols
  update  : ∀ {α : Type}, (TableData Cols → α × TableData Cols) → M → α × M

namespace ModelTable

variable {M Cols Row : Type} [Inhabited Cols] [RowStore Cols Row]

@[inline] def withData {α : Type} (t : ModelTable M Cols Row) (f : TableData Cols → α × TableData Cols)
    : StateT M BaseIO α := fun m => pure (t.update f m)

@[inline] def modifyData (t : ModelTable M Cols Row) (f : TableData Cols → TableData Cols)
    : StateT M BaseIO Unit :=
  t.withData fun td => ((), f td)

@[inline] def size (t : ModelTable M Cols Row) : StateT M BaseIO UInt32 :=
  fun m => pure ((t.getData m).size, m)

@[inline] def slotAt (t : ModelTable M Cols Row) (p : UInt32) : StateT M BaseIO SlotId :=
  fun m => pure ((t.getData m).slotAt p, m)

@[inline] def isLive (t : ModelTable M Cols Row) (slot : SlotId) : StateT M BaseIO Bool :=
  fun m => pure ((t.getData m).isLive slot, m)

@[inline] def append {α : Type} (t : ModelTable M Cols Row) (count : UInt32) (seed : α)
    (step : α → UInt32 → α × Row) : StateT M BaseIO α :=
  t.withData (TableData.append step count seed)

@[inline] def appendN (t : ModelTable M Cols Row) (count : UInt32) (gen : UInt32 → Row)
    : StateT M BaseIO Unit :=
  t.modifyData fun td => (td.append (fun () i => ((), gen i)) count ()).2

@[inline] def add (t : ModelTable M Cols Row) (r : Row) : StateT M BaseIO SlotId :=
  t.withData fun td =>
    let s : SlotId := ⟨td.slot0 + td.count⟩
    (s, (td.append (fun () _ => ((), r)) 1 ()).2)

@[inline] def push (t : ModelTable M Cols Row) (r : Row) : StateT M BaseIO Unit :=
  t.modifyData fun td => (td.append (fun () _ => ((), r)) 1 ()).2

@[inline] def clear (t : ModelTable M Cols Row) : StateT M BaseIO Unit :=
  t.modifyData TableData.clear

@[inline] def remove (t : ModelTable M Cols Row) (slot : SlotId) : StateT M BaseIO Unit :=
  t.modifyData (TableData.removeSlot slot)

@[inline] def move (t : ModelTable M Cols Row) (slot : SlotId) (to : UInt32) : StateT M BaseIO Unit :=
  t.modifyData (TableData.move slot to)

@[inline] def toArray (t : ModelTable M Cols Row) : StateT M BaseIO (Array Row) := fun m =>
  let td := t.getData m
  pure (rowsLoop td.cols td.order 0 (Array.mkEmpty td.len.toNat), m)

@[inline] def setAll {K : Type} [BEq K] [Hashable K] [Columnar K] [Inhabited K] [Inhabited Row]
    (t : ModelTable M Cols Row) (rows : Array Row) (key : Row → K) : StateT M BaseIO Unit :=
  t.modifyData (TableData.reconcile key rows)

@[inline] def get {α : Type} [Columnar α] [Inhabited α] (t : ModelTable M Cols Row)
    (f : Field Cols α) (slot : SlotId) : StateT M BaseIO α :=
  fun m => pure ((t.getData m).getField f.col slot, m)

@[inline] def modify {α : Type} [Columnar α] (t : ModelTable M Cols Row)
    (f : Field Cols α) (slot : SlotId) (g : α → α) : StateT M BaseIO Unit :=
  t.modifyData (TableData.modifyField f.col f.setCol f.bit slot g)

@[inline] def set {α : Type} [Columnar α] (t : ModelTable M Cols Row)
    (f : Field Cols α) (slot : SlotId) (v : α) : StateT M BaseIO Unit :=
  t.modify f slot fun _ => v

end ModelTable

structure TableDom (S : Type) where
  parentNode : NodeId := NodeId.none
  anchor     : NodeId := NodeId.none
  hBase      : UInt32 := 0
  len        : UInt32 := 0
  states     : Array S := #[]
  bases      : UInt32Array := UInt32Array.empty
  queued     : UInt32Array := UInt32Array.empty
  dirty      : UInt32Array := UInt32Array.empty
  rangeBase  : UInt32 := 0
  rangeEnd   : UInt32 := 0
  contiguous : Bool := true
  deriving Inhabited

@[inline] def TableDom.empty {S : Type} (parent anchor : NodeId) (hBase : UInt32) (cap : UInt32 := 64)
    : TableDom S :=
  ⟨parent, anchor, hBase, 0, Array.mkEmpty cap.toNat, .mkEmpty cap, .mkEmpty cap, .mkEmpty 16, 0, 0, true⟩

@[specialize f]
private partial def domEachLiveLoop {S : Type} [Inhabited S] (f : Bool → UInt32 → S → BaseIO Unit)
    (detach : Bool) (i n : UInt32) (bases : @& UInt32Array) (sts : @& Array S) : BaseIO Unit := do
  if i < n then
    let b := bases.uget i
    if b != INVALID_ID then f detach b sts[i.toNat]!
    domEachLiveLoop f detach (i + 1) n bases sts

@[specialize mount]
private partial def domMountLoop {Cols S E : Type} [Inhabited S] (env : E)
    (mount : Mount E Cols S) (cols : @& Cols) (first k count base stride slot0 : UInt32)
    (sts : Array S) (bases q : UInt32Array) : BaseIO (Array S × UInt32Array × UInt32Array) := do
  if k < count then
    let idx := first + k
    let slot := slot0 + idx
    OpBuf.wireU32 slot
    let st ← mount env cols idx slot base
    domMountLoop env mount cols first (k + 1) count (base + stride) stride slot0
      (sts.push st) (bases.push base) (q.push 0)
  else
    return (sts, bases, q)

@[specialize touch fieldBits]
private partial def domApplyFieldDirty {Cols S E : Type} [Inhabited S]
    (env : E) (touch : Touch E Cols S) (fieldBits : UInt32 → UInt32) (cols : @& Cols)
    (slot0 freshFrom p n : UInt32) (dl bases : @& UInt32Array)
    (df : UInt32Array) (sts : Array S) (q d : UInt32Array)
    : UInt32Array × Array S × UInt32Array × UInt32Array :=
  if p < n then
    let i := dl.uget p
    let fb := df.uget i
    let df := df.uset i 0
    if i < freshFrom && i < bases.size && bases.uget i != INVALID_ID then
      let bits := fieldBits fb
      if bits != 0 then
        let (sts, q, d) := touchAt env touch cols slot0 bits i sts q d
        domApplyFieldDirty env touch fieldBits cols slot0 freshFrom (p + 1) n dl bases df sts q d
      else
        domApplyFieldDirty env touch fieldBits cols slot0 freshFrom (p + 1) n dl bases df sts q d
    else
      domApplyFieldDirty env touch fieldBits cols slot0 freshFrom (p + 1) n dl bases df sts q d
  else (df, sts, q, d)

@[specialize flush]
private partial def domFlushLoop {Cols S E : Type} [Inhabited S] (env : E)
    (flush : E → Cols → UInt32 → UInt32 → UInt32 → UInt32 → S → BaseIO S) (p slot0 : UInt32)
    (cols : @& Cols) (d bases : @& UInt32Array) (sts : Array S) (q : UInt32Array)
    : BaseIO (Array S × UInt32Array) := do
  if p < d.size then
    let i := d.uget p
    let bits := q.uget i
    let q := q.uset i 0
    if i < bases.size && bases.uget i != INVALID_ID then
      let st := sts[i.toNat]!
      let sts := sts.set! i.toNat default
      let st ← flush env cols i (slot0 + i) (bases.uget i) bits st
      domFlushLoop env flush (p + 1) slot0 cols d bases (sts.set! i.toNat st) q
    else
      domFlushLoop env flush (p + 1) slot0 cols d bases sts q
  else
    return (sts, q)

structure ViewTable (σ Cols I O : Type) where
  getData   : σ → TableData Cols
  setData   : σ → TableData Cols → σ
  getDom    : σ → TableDom I
  setDom    : σ → TableDom I → Bool → σ
  link      : BaseIO Link
  info      : Link → MountInfo
  fieldBits : UInt32 → UInt32
  mount     : Mount (σ × Link) Cols I
  rest      : I → BaseIO I
  unmount   : Bool → UInt32 → I → BaseIO Unit
  touch     : Touch σ Cols I
  flush     : σ × Link → Cols → UInt32 → UInt32 → UInt32 → UInt32 → I → BaseIO I
  step      : σ × Link → Cols → UInt32 → UInt32 → UInt32 → I → BaseIO (Array O × I × Bool)

namespace ViewTable

@[inline] def stateful {σ Cols S P O : Type} [Inhabited S]
    (getData : σ → TableData Cols) (setData : σ → TableData Cols → σ)
    (getDom : σ → TableDom S) (setDom : σ → TableDom S → Bool → σ)
    (k : Kid S P O) (props : σ → Cols → UInt32 → UInt32 → P) (fieldBits : UInt32 → UInt32)
    : ViewTable σ Cols S O where
  getData := getData
  setData := setData
  getDom := getDom
  setDom := setDom
  link := k.link
  info := k.info
  fieldBits := fieldBits
  mount env cols i slot base := do
    let c := k.init base 0 env.2 (props env.1 cols i slot)
    k.record c
    pure c
  rest := k.rest
  unmount d _ c := k.unmount c d
  touch st cols i slot _ c :=
    let c := k.setProps c (props st cols i slot)
    (c, if k.dirty c then 1 else 0)
  flush _ _ _ _ _ _ c := k.flush c
  step _ _ _ _ _ c := do
    let ((), c) ← k.dispatch (← In.levelTag) c
    let (out, c) := k.takeOut c
    pure (out, c, k.dirty c)

@[inline] def stateless {σ Cols S P O : Type}
    (getData : σ → TableData Cols) (setData : σ → TableData Cols → σ)
    (getDom : σ → TableDom Unit) (setDom : σ → TableDom Unit → Bool → σ)
    (k : Kid S P O) (props : σ → Cols → UInt32 → UInt32 → P) (fieldBits : UInt32 → UInt32)
    : ViewTable σ Cols Unit O where
  getData := getData
  setData := setData
  getDom := getDom
  setDom := setDom
  link := k.link
  info := k.info
  fieldBits := fieldBits
  mount env cols i slot _ := k.recordP (props env.1 cols i slot)
  rest u := pure u
  unmount d base _ := k.release base d
  touch _ _ _ _ bits u := (u, bits)
  flush env cols i slot base bits _ := k.patch base env.2.patchBase bits.toUInt64 (props env.1 cols i slot)
  step env cols i slot base u := do
    let c := k.init base 0 env.2 (props env.1 cols i slot)
    let ((), c) ← k.dispatch (← In.levelTag) c
    pure ((k.takeOut c).1, u, false)

variable {σ Cols I O : Type} [Inhabited Cols] [Inhabited I]

@[inline] def touchSlot (t : ViewTable σ Cols I O) (slot : SlotId) (bits : UInt32) (st : σ) : σ :=
  let td := t.getData st
  match td.index? slot with
  | none => st
  | some i =>
    let dom := t.getDom st
    if i < dom.bases.size && dom.bases.uget i != INVALID_ID then
      let st := t.setDom st default false
      let ⟨parent, anchor, hBase, len, sts, bases, q, d, rBase, rEnd, contig⟩ := dom
      let (sts, q, d) := touchAt st t.touch td.cols td.slot0 bits i sts q d
      t.setDom st ⟨parent, anchor, hBase, len, sts, bases, q, d, rBase, rEnd, contig⟩ false
    else st

@[specialize touch]
private partial def domTouchAllLoop {Cols S E : Type} [Inhabited S] (env : E) (touch : Touch E Cols S)
    (bits slot0 : UInt32) (cols : @& Cols) (p len : UInt32) (ord bases : @& UInt32Array)
    (sts : Array S) (q d : UInt32Array) : Array S × UInt32Array × UInt32Array :=
  if p < len then
    let i := ord.uget p
    if i < bases.size && bases.uget i != INVALID_ID then
      let (sts, q, d) := touchAt env touch cols slot0 bits i sts q d
      domTouchAllLoop env touch bits slot0 cols (p + 1) len ord bases sts q d
    else
      domTouchAllLoop env touch bits slot0 cols (p + 1) len ord bases sts q d
  else (sts, q, d)

@[inline] def touchAll (t : ViewTable σ Cols I O) (bits : UInt32) (st : σ) : σ :=
  let td := t.getData st
  let dom := t.getDom st
  let st := t.setDom st default false
  let ⟨parent, anchor, hBase, len, sts, bases, q, d, rBase, rEnd, contig⟩ := dom
  let (sts, q, d) := domTouchAllLoop st t.touch bits td.slot0 td.cols 0 td.len td.order bases sts q d
  t.setDom st ⟨parent, anchor, hBase, len, sts, bases, q, d, rBase, rEnd, contig⟩ false

private structure DomSyncRes (S : Type) where
  dom       : TableDom S
  freshFrom : UInt32
  deriving Inhabited

@[specialize mount rest unmount]
private partial def domSyncOpsLoop {Cols S E : Type} [Inhabited S]
    (mi : MountInfo) (env : E) (mount : Mount E Cols S) (rest : S → BaseIO S)
    (unmount : Bool → UInt32 → S → BaseIO Unit) (cols : @& Cols) (slot0 : UInt32)
    (ops : @& Array TableOp) (k : Nat) (freshFrom : UInt32) (dom : TableDom S)
    : BaseIO (DomSyncRes S) := do
  if h : k < ops.size then
    let ⟨parent, anchor, hBase, len, sts, bases, q, d, rBase, rEnd, contig⟩ := dom
    match ops[k] with
    | .clear =>
      if len > 0 then
        let owns := anchor == NodeId.none
        if owns && mi.leaf && contig then
          OpBuf.clearChildren parent ⟨rBase⟩ (rEnd - rBase)
          if rEnd == (← OpBuf.nodesTop) then OpBuf.setNodesTop rBase
        else
          if owns then OpBuf.clearChildren parent ⟨0⟩ 0
          domEachLiveLoop unmount (!owns) 0 bases.size bases sts
      domSyncOpsLoop mi env mount rest unmount cols slot0 ops (k + 1) 0
        ⟨parent, anchor, hBase, 0, clearArray sts, bases.clear, q.clear, d.clear, 0, 0, true⟩
    | .append first count =>
      if count > 0 then
        let base ← OpBuf.allocNodes (count * mi.stride)
        let fresh := len == 0
        let rBase := if fresh then base else rBase
        let contig := fresh || (contig && base == rEnd)
        let rEnd := base + count * mi.stride
        OpBuf.mountHead mi.tmpl parent anchor count (OpBuf.MOUNT_LIST ||| mi.stride) ⟨base⟩ hBase
          (count * (1 + mi.recU32)) (count * mi.recF64)
        let prevSz := sts.size
        let (sts', bases', q') ← domMountLoop env mount cols first 0 count base mi.stride slot0 sts bases q
        OpBuf.mountEnd
        let sts' ← if mi.leaf then pure sts' else compRestLoop rest prevSz sts'.size sts'
        domSyncOpsLoop mi env mount rest unmount cols slot0 ops (k + 1) freshFrom
          ⟨parent, anchor, hBase, len + count, sts', bases', q', d, rBase, rEnd, contig⟩
      else
        domSyncOpsLoop mi env mount rest unmount cols slot0 ops (k + 1) freshFrom
          ⟨parent, anchor, hBase, len, sts, bases, q, d, rBase, rEnd, contig⟩
    | .remove idx =>
      if idx < bases.size && bases.uget idx != INVALID_ID then
        let inst := sts[idx.toNat]!
        let sts := sts.set! idx.toNat default
        unmount true (bases.uget idx) inst
        domSyncOpsLoop mi env mount rest unmount cols slot0 ops (k + 1) freshFrom
          ⟨parent, anchor, hBase, len - 1, sts, bases.uset idx INVALID_ID, q, d, rBase, rEnd, false⟩
      else
        domSyncOpsLoop mi env mount rest unmount cols slot0 ops (k + 1) freshFrom
          ⟨parent, anchor, hBase, len, sts, bases, q, d, rBase, rEnd, contig⟩
    | .move idx beforeIdx =>
      if idx < bases.size && bases.uget idx != INVALID_ID then
        let next := if beforeIdx == INVALID_ID then anchor else ⟨bases.uget beforeIdx⟩
        OpBuf.insertBefore parent ⟨bases.uget idx⟩ next
      domSyncOpsLoop mi env mount rest unmount cols slot0 ops (k + 1) freshFrom
        ⟨parent, anchor, hBase, len, sts, bases, q, d, rBase, rEnd, contig⟩
  else
    return ⟨dom, freshFrom⟩

@[inline] def sync (t : ViewTable σ Cols I O) (st : σ) : BaseIO σ := do
  let td0 := t.getData st
  let dom0 := t.getDom st
  if td0.ops.isEmpty && td0.dirtyList.size == 0 && dom0.dirty.size == 0 then
    return st
  let link ← t.link
  let mi := t.info link
  let st := t.setData st default
  let st := t.setDom st default false
  let ⟨slot0, tdLen, cnt, ord, s2v, cols, df, dl, ops⟩ := td0
  let res : DomSyncRes I ←
    if ops.isEmpty then pure ⟨dom0, dom0.bases.size⟩
    else domSyncOpsLoop mi (st, link) t.mount t.rest t.unmount cols slot0 ops 0 dom0.bases.size dom0
  let ⟨⟨parent, anchor, hBase, len, sts, bases, q, d, rBase, rEnd, contig⟩, freshFrom⟩ := res
  let (df, sts, q, d) :=
    if dl.size != 0 then domApplyFieldDirty st t.touch t.fieldBits cols slot0 freshFrom 0 dl.size dl bases df sts q d
    else (df, sts, q, d)
  let (sts, q, d) ←
    if d.size != 0 then
      let (sts', q') ← domFlushLoop (st, link) t.flush 0 slot0 cols d bases sts q
      pure (sts', q', d.clear)
    else pure (sts, q, d)
  let td1 : TableData Cols := ⟨slot0, tdLen, cnt, ord, s2v, cols, df, dl.clear, #[]⟩
  let dom1 : TableDom I := ⟨parent, anchor, hBase, len, sts, bases, q, d, rBase, rEnd, contig⟩
  return t.setDom (t.setData st td1) dom1 false

@[inline] def flushAll (t : ViewTable σ Cols I O) (st : σ) : BaseIO σ := do
  let td := t.getData st
  if td.len == 0 then return st
  let link ← t.link
  let dom := t.getDom st
  let st := t.setDom st default false
  let ⟨parent, anchor, hBase, len, sts, bases, q, d, rBase, rEnd, contig⟩ := dom
  let sts ← Table.flushAllLoop (st, link) t.flush td.cols bases td.order td.slot0 td.len 0 sts
  return t.setDom st ⟨parent, anchor, hBase, len, sts, bases, q, d, rBase, rEnd, contig⟩ false

@[inline] def dispatchSlot (t : ViewTable σ Cols I O) (slot : SlotId) : StateT σ BaseIO (Option (Array O)) := fun st => do
  let td := t.getData st
  match td.index? slot with
  | none => return (none, st)
  | some i =>
    let dom := t.getDom st
    if i >= dom.bases.size || dom.bases.uget i == INVALID_ID then
      return (none, st)
    let link ← t.link
    let st := t.setDom st default false
    let ⟨parent, anchor, hBase, len, sts, bases, q, d, rBase, rEnd, contig⟩ := dom
    let inst := sts[i.toNat]!
    let sts := sts.set! i.toNat default
    let (out, inst, dirty) ← t.step (st, link) td.cols i slot.raw (bases.uget i) inst
    let (q, d) := enqueue q d i (if dirty then 1 else 0)
    let dom1 : TableDom I := ⟨parent, anchor, hBase, len, sts.set! i.toNat inst, bases, q, d, rBase, rEnd, contig⟩
    return (some out, t.setDom st dom1 (d.size != 0))

@[inline] def release (t : ViewTable σ Cols I O) (st : σ) : BaseIO Unit :=
  let dom := t.getDom st
  domEachLiveLoop t.unmount false 0 dom.bases.size dom.bases dom.states

end ViewTable

end Shief.Collection
