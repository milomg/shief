/-
  Shief.Collection — the keyed row table behind every `table` / `<For>` pair.

  Written once here and specialized per row type: the compiler only generates
  a row writer (`Row → wire`) and per-field DOM emitters for each `<For>`.
  Every operation destructures `KeyedList` explicitly and rebuilds it, so the
  arrays inside stay exclusive (`m_rc == 1`) and are updated in place.
-/
import Shief.Runtime.Types
import Shief.Runtime.OpBuf

namespace Shief.Collection

open Shief.Runtime

/-- Row ↔ structure-of-arrays columns. Implemented by `shief_store`. -/
class RowStore (Cols : Type) (Row : outParam Type) where
  emptyCols : UInt32 → Cols
  pushRow   : Cols → Row → Cols
  clearCols : Cols → Cols
  /-- The row stored at `slot`. -/
  getRow    : @& Cols → UInt32 → Row

/-- Empties an array in place, keeping its capacity. -/
partial def clearArray {α : Type} (a : Array α) : Array α :=
  if a.size == 0 then a else clearArray a.pop

/-- In-place element update for one column representation. `emit` sees the new
    value before it is stored, so scalar values never escape into a boxed tuple. -/
class Column (Col : Type) (α : Type) where
  modify : Col → UInt32 → (α → α) → (α → BaseIO Unit) → BaseIO Col
  get    : @& Col → UInt32 → α

@[inline] private def modifyU32 (c : UInt32Array) (i : UInt32) (f : UInt32 → UInt32)
    (emit : UInt32 → BaseIO Unit) : BaseIO UInt32Array := do
  let v := f (c.uget i)
  emit v
  pure (c.uset i v)

@[inline] private def modifyBool (c : UInt32Array) (i : UInt32) (f : Bool → Bool)
    (emit : Bool → BaseIO Unit) : BaseIO UInt32Array := do
  let v := f (c.uget i != 0)
  emit v
  pure (c.uset i (if v then 1 else 0))

@[inline] private def modifyU64 (c : UInt64Array) (i : UInt32) (f : UInt64 → UInt64)
    (emit : UInt64 → BaseIO Unit) : BaseIO UInt64Array := do
  let v := f (c.uget i)
  emit v
  pure (c.uset i v)

@[inline] private def modifyF64 (c : FloatArray) (i : UInt32) (f : Float → Float)
    (emit : Float → BaseIO Unit) : BaseIO FloatArray := do
  if h : i.toNat < c.size then
    let v := f (c.get i.toNat h)
    emit v
    pure (c.set i.toNat v h)
  else
    pure c

@[inline] private def modifyStr (c : Array String) (i : UInt32) (f : String → String)
    (emit : String → BaseIO Unit) : BaseIO (Array String) :=
  c.modifyM i.toNat fun old => do
    let v := f old
    emit v
    pure v

instance : Column UInt32Array UInt32 := ⟨modifyU32, fun c i => c.uget i⟩
instance : Column UInt32Array Bool := ⟨modifyBool, fun c i => c.uget i != 0⟩
instance : Column UInt64Array UInt64 := ⟨modifyU64, fun c i => c.uget i⟩
instance : Column FloatArray Float := ⟨modifyF64, fun c i =>
  if h : i.toNat < c.size then c.get i.toNat h else 0⟩
instance : Column (Array String) String := ⟨modifyStr, fun c i => c[i.toNat]?.getD ""⟩

/-- A keyed, reorderable list of rows rendered from one `<For>` template.
    Slots are stable row identities; `order` maps visual position → slot. -/
structure KeyedList (Cols : Type) where
  parentNode   : NodeId
  len          : UInt32
  /-- slot → first DOM handle of the row -/
  rowDomBase   : UInt32Array
  /-- visual index → slot -/
  order        : UInt32Array
  /-- slot → visual index (`INVALID_ID` once removed) -/
  slotToVisual : UInt32Array
  cols         : Cols
  /-- While `contiguous`, every row handle lies in `[rangeBase, rangeEnd)`. -/
  rangeBase    : UInt32
  rangeEnd     : UInt32
  contiguous   : Bool
  prevSel      : SlotId
  currSel      : SlotId
  tmpl         : TemplateId
  stride       : UInt32
  wordsPerRow  : UInt32
  hBase        : UInt32
  strBase      : UInt32
  deriving Inhabited

variable {Cols : Type}

@[inline] def KeyedList.empty {Row : Type} [RowStore Cols Row] (parent : NodeId) (tmpl : TemplateId)
    (stride wordsPerRow hBase strBase : UInt32) (cap : UInt32 := 64) : KeyedList Cols :=
  ⟨parent, 0, .mkEmpty cap, .mkEmpty cap, .mkEmpty cap, RowStore.emptyCols cap,
   0, 0, true, .none, .none, tmpl, stride, wordsPerRow, hBase, strBase⟩

/-- `slot` names a row that is still mounted. -/
@[inline] def KeyedList.isLive (kl : @& KeyedList Cols) (slot : SlotId) : Bool :=
  slot.raw < kl.slotToVisual.size && kl.slotToVisual.uget slot.raw != INVALID_ID

private partial def freeRowsLoop (dom ord : @& UInt32Array) (k n stride : UInt32) : BaseIO Unit := do
  if k < n then
    OpBuf.freeNodes ⟨dom.uget (ord.uget k)⟩ stride
    freeRowsLoop dom ord (k + 1) n stride

/-- Removes every row (one `CLEAR_CHILDREN`); reclaims the handle range when it is on top. -/
def KeyedList.clear {Row : Type} [RowStore Cols Row] (kl : KeyedList Cols) : BaseIO (KeyedList Cols) := do
  let ⟨parent, len, dom, ord, s2v, cols, rBase, rEnd, contig, prevSel, currSel,
       tmpl, stride, wpr, hBase, strBase⟩ := kl
  if len == 0 then
    return ⟨parent, len, dom, ord, s2v, cols, rBase, rEnd, contig, prevSel, currSel,
            tmpl, stride, wpr, hBase, strBase⟩
  if contig then
    OpBuf.clearChildren parent ⟨rBase⟩ (rEnd - rBase)
    if rEnd == (← OpBuf.nodesTop) then OpBuf.setNodesTop rBase
  else
    OpBuf.clearChildren parent ⟨0⟩ 0
    freeRowsLoop dom ord 0 len stride
  return ⟨parent, 0, dom.clear, ord.clear, s2v.clear, RowStore.clearCols cols, 0, 0, true,
          .none, .none, tmpl, stride, wpr, hBase, strBase⟩

private structure AppendAcc (α Cols : Type) where
  seed : α
  dom  : UInt32Array
  ord  : UInt32Array
  s2v  : UInt32Array
  cols : Cols
  deriving Inhabited

@[specialize write step]
private partial def appendLoop {α Row : Type} [Inhabited α] [Inhabited Cols] [RowStore Cols Row]
    (write : UInt32 → Row → BaseIO Unit) (step : α → UInt32 → α × Row)
    (i count base stride vis : UInt32) (seed : α)
    (dom ord s2v : UInt32Array) (cols : Cols) : BaseIO (AppendAcc α Cols) := do
  if i < count then
    let (seed, row) := step seed i
    let slot := dom.size
    write slot row
    appendLoop write step (i + 1) count (base + stride) stride (vis + 1) seed
      (dom.push base) (ord.push slot) (s2v.push vis) (RowStore.pushRow cols row)
  else
    return ⟨seed, dom, ord, s2v, cols⟩

/-- Appends `count` rows produced by `step` (threading `seed`) in one `MOUNT_LIST_BATCH`.
    With `replace`, clears the list first. `write slot row` puts the row's batch fields on the wire. -/
@[specialize write step]
def KeyedList.append {α Row : Type} [Inhabited α] [Inhabited Cols] [RowStore Cols Row] (write : UInt32 → Row → BaseIO Unit)
    (step : α → UInt32 → α × Row) (count : UInt32) (replace : Bool) (seed : α)
    (kl : KeyedList Cols) : BaseIO (α × KeyedList Cols) := do
  let kl ← if replace then kl.clear else pure kl
  let ⟨parent, len, dom, ord, s2v, cols, rBase, rEnd, contig, prevSel, currSel,
       tmpl, stride, wpr, hBase, strBase⟩ := kl
  if count == 0 then
    return (seed, ⟨parent, len, dom, ord, s2v, cols, rBase, rEnd, contig, prevSel, currSel,
                   tmpl, stride, wpr, hBase, strBase⟩)
  let base ← OpBuf.allocNodes (count * stride)
  let fresh := len == 0
  let rBase := if fresh then base else rBase
  let contig := fresh || (contig && base == rEnd)
  let rEnd := base + count * stride
  OpBuf.mountHead tmpl parent NodeId.none count (((1 : UInt32) <<< 16) ||| stride) ⟨base⟩ hBase (count * wpr) 0
  let acc ← appendLoop write step 0 count base stride len seed dom ord s2v cols
  OpBuf.mountEnd
  return (acc.seed, ⟨parent, len + count, acc.dom, acc.ord, acc.s2v, acc.cols, rBase, rEnd, contig,
                     prevSel, currSel, tmpl, stride, wpr, hBase, strBase⟩)

/-- Swaps the rows at visual positions `i` and `j` (one `SWAP_NODES`). -/
def KeyedList.swapVisual (i j : UInt32) (kl : KeyedList Cols) : BaseIO (KeyedList Cols) := do
  let ⟨parent, len, dom, ord, s2v, cols, rBase, rEnd, contig, prevSel, currSel,
       tmpl, stride, wpr, hBase, strBase⟩ := kl
  if i < len && j < len && i != j then
    let a := ord.uget i
    let b := ord.uget j
    OpBuf.swapNodes parent ⟨dom.uget a⟩ ⟨dom.uget b⟩
    return ⟨parent, len, dom, (ord.uset i b).uset j a, (s2v.uset a j).uset b i, cols,
            rBase, rEnd, contig, prevSel, currSel, tmpl, stride, wpr, hBase, strBase⟩
  return ⟨parent, len, dom, ord, s2v, cols, rBase, rEnd, contig, prevSel, currSel,
          tmpl, stride, wpr, hBase, strBase⟩

private partial def eraseVisualLoop (ord s2v : UInt32Array) (k last : UInt32)
    : UInt32Array × UInt32Array :=
  if k < last then
    let sl := ord.uget (k + 1)
    eraseVisualLoop (ord.uset k sl) (s2v.uset sl k) (k + 1) last
  else
    (ord.pop, s2v)

/-- Unmounts one row. Its slot is tombstoned, so stale events for it are ignored. -/
def KeyedList.removeSlot (slot : SlotId) (kl : KeyedList Cols) : BaseIO (KeyedList Cols) := do
  let live := kl.isLive slot
  let ⟨parent, len, dom, ord, s2v, cols, rBase, rEnd, contig, prevSel, currSel,
       tmpl, stride, wpr, hBase, strBase⟩ := kl
  if !live then
    return ⟨parent, len, dom, ord, s2v, cols, rBase, rEnd, contig, prevSel, currSel,
            tmpl, stride, wpr, hBase, strBase⟩
  let vis := s2v.uget slot.raw
  let root : NodeId := ⟨dom.uget slot.raw⟩
  OpBuf.removeNode root
  OpBuf.freeNodes root stride
  let (ord, s2v) := eraseVisualLoop ord (s2v.uset slot.raw INVALID_ID) vis (len - 1)
  let prevSel := if prevSel == slot then .none else prevSel
  let currSel := if currSel == slot then .none else currSel
  return ⟨parent, len - 1, dom, ord, s2v, cols, rBase, rEnd, contig, prevSel, currSel,
          tmpl, stride, wpr, hBase, strBase⟩

/-- Marks `slot` selected; the DOM is patched by `flushSelection`. -/
@[inline] def KeyedList.select (slot : SlotId) (kl : KeyedList Cols) : KeyedList Cols :=
  let ⟨parent, len, dom, ord, s2v, cols, rBase, rEnd, contig, prevSel, _,
       tmpl, stride, wpr, hBase, strBase⟩ := kl
  ⟨parent, len, dom, ord, s2v, cols, rBase, rEnd, contig, prevSel, slot,
   tmpl, stride, wpr, hBase, strBase⟩

/-- O(1) selection patch: un-marks the previous row and marks the current one.
    `off` is the handle offset of the bound element inside a row. With `useToggle`,
    toggles class `active`; otherwise sets the class to `active` / `inactive`. -/
@[inline] def KeyedList.flushSelection (off : UInt32) (useToggle : Bool) (active inactive : UInt32)
    (kl : KeyedList Cols) : BaseIO (KeyedList Cols) := do
  let prevLive := kl.isLive kl.prevSel
  let currLive := kl.isLive kl.currSel
  let ⟨parent, len, dom, ord, s2v, cols, rBase, rEnd, contig, prevSel, currSel,
       tmpl, stride, wpr, hBase, strBase⟩ := kl
  if prevSel != currSel then
    let act : StrId := ⟨(strBase + active).toUInt16⟩
    let inact : StrId := ⟨(strBase + inactive).toUInt16⟩
    if prevLive then
      let n : NodeId := ⟨dom.uget prevSel.raw + off⟩
      if useToggle then OpBuf.toggleClass n act false else OpBuf.setClassStatic n inact
    if currLive then
      let n : NodeId := ⟨dom.uget currSel.raw + off⟩
      if useToggle then OpBuf.toggleClass n act true else OpBuf.setClassStatic n act
  return ⟨parent, len, dom, ord, s2v, cols, rBase, rEnd, contig, currSel, currSel,
          tmpl, stride, wpr, hBase, strBase⟩

/-- Updates one field of one row. `col`/`setCol` select the column inside `Cols`;
    `emit strBase rowBase v` patches the row's DOM bindings for that field. -/
@[specialize col setCol emit f]
def KeyedList.modifyField {Col α : Type} [Inhabited Col] [Column Col α]
    (col : Cols → Col) (setCol : Cols → Col → Cols)
    (emit : UInt32 → UInt32 → α → BaseIO Unit)
    (slot : SlotId) (f : α → α) (kl : KeyedList Cols) : BaseIO (KeyedList Cols) := do
  let live := kl.isLive slot
  let ⟨parent, len, dom, ord, s2v, cols, rBase, rEnd, contig, prevSel, currSel,
       tmpl, stride, wpr, hBase, strBase⟩ := kl
  if !live then
    return ⟨parent, len, dom, ord, s2v, cols, rBase, rEnd, contig, prevSel, currSel,
            tmpl, stride, wpr, hBase, strBase⟩
  let c := col cols
  let cols := setCol cols default
  let c ← Column.modify c slot.raw f (emit strBase (dom.uget slot.raw))
  return ⟨parent, len, dom, ord, s2v, setCol cols c, rBase, rEnd, contig, prevSel, currSel,
          tmpl, stride, wpr, hBase, strBase⟩

@[specialize emit f]
private partial def updateEveryLoop {Col α : Type} [Column Col α]
    (emit : UInt32 → α → BaseIO Unit) (f : α → α)
    (vis step len : UInt32) (ord dom : @& UInt32Array) (c : Col) : BaseIO Col := do
  if vis < len then
    let sl := ord.uget vis
    let c ← Column.modify c sl f (emit (dom.uget sl))
    updateEveryLoop emit f (vis + step) step len ord dom c
  else
    return c

/-- Updates one field of every `step`-th visible row, starting at the first. -/
@[specialize col setCol emit f]
def KeyedList.updateEvery {Col α : Type} [Inhabited Col] [Column Col α]
    (col : Cols → Col) (setCol : Cols → Col → Cols)
    (emit : UInt32 → UInt32 → α → BaseIO Unit)
    (step : UInt32) (f : α → α) (kl : KeyedList Cols) : BaseIO (KeyedList Cols) := do
  let ⟨parent, len, dom, ord, s2v, cols, rBase, rEnd, contig, prevSel, currSel,
       tmpl, stride, wpr, hBase, strBase⟩ := kl
  if step == 0 then
    return ⟨parent, len, dom, ord, s2v, cols, rBase, rEnd, contig, prevSel, currSel,
            tmpl, stride, wpr, hBase, strBase⟩
  let c := col cols
  let cols := setCol cols default
  let c ← updateEveryLoop (emit strBase) f 0 step len ord dom c
  return ⟨parent, len, dom, ord, s2v, setCol cols c, rBase, rEnd, contig, prevSel, currSel,
          tmpl, stride, wpr, hBase, strBase⟩

/-- Drops the host's references to every row's handles (the rows' DOM goes away with
    an ancestor; used when the owning component is unmounted). -/
def KeyedList.freeRows (kl : @& KeyedList Cols) : BaseIO Unit :=
  freeRowsLoop kl.rowDomBase kl.order 0 kl.len kl.stride

/-- Reads one field of a live row (`default` for a removed slot). -/
@[inline] def KeyedList.getField {Col α : Type} [Column Col α] [Inhabited α] (col : Cols → Col)
    (kl : @& KeyedList Cols) (slot : SlotId) : α :=
  if kl.isLive slot then Column.get (col kl.cols) slot.raw else default

/-- The slot shown at visual position `i` (`SlotId.none` past the end). -/
@[inline] def KeyedList.slotAt (kl : @& KeyedList Cols) (i : UInt32) : SlotId :=
  if i < kl.len then ⟨kl.order.uget i⟩ else .none

/-! ### Keyed lists of component instances -/

/-- A keyed list whose rows are component instances (`<For>` around a component).
    Each slot holds the child's `State`; row columns keep the data the child's props
    are bound to. `dirty` queues the slots whose child must be flushed. -/
structure KeyedComps (Cols S : Type) where
  parentNode   : NodeId
  len          : UInt32
  /-- slot → child state (`default` once removed) -/
  states       : Array S
  /-- visual index → slot -/
  order        : UInt32Array
  /-- slot → visual index (`INVALID_ID` once removed) -/
  slotToVisual : UInt32Array
  cols         : Cols
  /-- slot → 1 while the slot is in `dirty` -/
  queued       : UInt32Array
  dirty        : UInt32Array
  hBase        : UInt32
  deriving Inhabited

variable {S : Type}

@[inline] def KeyedComps.empty {Row : Type} [RowStore Cols Row] (parent : NodeId) (hBase : UInt32)
    (cap : UInt32 := 64) : KeyedComps Cols S :=
  ⟨parent, 0, Array.mkEmpty cap.toNat, .mkEmpty cap, .mkEmpty cap, RowStore.emptyCols cap,
   .mkEmpty cap, .mkEmpty 16, hBase⟩

@[inline] def KeyedComps.isLive (kc : @& KeyedComps Cols S) (slot : SlotId) : Bool :=
  slot.raw < kc.slotToVisual.size && kc.slotToVisual.uget slot.raw != INVALID_ID

@[inline] def KeyedComps.size (kc : @& KeyedComps Cols S) : UInt32 := kc.len

@[inline] def KeyedComps.hasDirty (kc : @& KeyedComps Cols S) : Bool := kc.dirty.size != 0

@[inline] def KeyedComps.slotAt (kc : @& KeyedComps Cols S) (i : UInt32) : SlotId :=
  if i < kc.len then ⟨kc.order.uget i⟩ else .none

@[inline] def KeyedComps.getField {Col α : Type} [Column Col α] [Inhabited α] (col : Cols → Col)
    (kc : @& KeyedComps Cols S) (slot : SlotId) : α :=
  if kc.isLive slot then Column.get (col kc.cols) slot.raw else default

@[inline] private def enqueue (q d : UInt32Array) (slot : UInt32) : UInt32Array × UInt32Array :=
  if q.uget slot == 0 then (q.uset slot 1, d.push slot) else (q, d)

/-- How a component type is mounted (generated for each component, see `shiefInit`). -/
structure MountInfo where
  tmpl   : TemplateId
  stride : UInt32
  /-- Record size of one instance (`u32` words and `f64`s). -/
  recU32 : UInt32
  recF64 : UInt32
  /-- Nothing to do after the record: no children, lists or mount hook. -/
  leaf   : Bool

private structure CompAcc (α Cols S : Type) where
  seed : α
  sts  : Array S
  ord  : UInt32Array
  s2v  : UInt32Array
  q    : UInt32Array
  cols : Cols
  deriving Inhabited

@[specialize init record step]
private partial def compMountLoop {α Row : Type} [Inhabited S] [RowStore Cols Row]
    (init : UInt32 → UInt32 → Row → S) (record : S → BaseIO Unit) (step : α → UInt32 → α × Row)
    (i count base stride vis : UInt32) (seed : α)
    (sts : Array S) (ord s2v q : UInt32Array) (cols : Cols) : BaseIO (CompAcc α Cols S) := do
  if i < count then
    let (seed, row) := step seed i
    let slot := sts.size.toUInt32
    OpBuf.wireU32 slot
    let st := init slot base row
    record st
    compMountLoop init record step (i + 1) count (base + stride) stride (vis + 1) seed
      (sts.push st) (ord.push slot) (s2v.push vis) (q.push 0) (RowStore.pushRow cols row)
  else
    return ⟨seed, sts, ord, s2v, q, cols⟩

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

/-- Mounts one instance per row produced by `step` (threading `seed`) at the end of the
    list, in one `OP_MOUNT`: `init slot base row` builds an instance's state and `record`
    writes its first render. Then `rest` mounts what each instance contains (skipped for
    leaf types). Returns the seed and the first new slot. -/
@[specialize init record rest step]
def KeyedComps.append {α Row : Type} [Inhabited S] [RowStore Cols Row] (mi : MountInfo)
    (init : UInt32 → UInt32 → Row → S) (record : S → BaseIO Unit) (rest : S → BaseIO S)
    (step : α → UInt32 → α × Row) (count : UInt32) (seed : α)
    (kc : KeyedComps Cols S) : BaseIO (α × SlotId × KeyedComps Cols S) := do
  let ⟨parent, len, sts, ord, s2v, cols, q, d, hBase⟩ := kc
  let first := sts.size
  if count == 0 then return (seed, ⟨first.toUInt32⟩, ⟨parent, len, sts, ord, s2v, cols, q, d, hBase⟩)
  let base ← OpBuf.allocNodes (count * mi.stride)
  OpBuf.mountHead mi.tmpl parent NodeId.none count (OpBuf.MOUNT_LIST ||| mi.stride) ⟨base⟩ hBase
    (count * (1 + mi.recU32)) (count * mi.recF64)
  let acc ← compMountLoop init record step 0 count base mi.stride len seed sts ord s2v q cols
  OpBuf.mountEnd
  let sts ← if mi.leaf then pure acc.sts else compRestLoop rest first acc.sts.size acc.sts
  return (acc.seed, ⟨first.toUInt32⟩,
          ⟨parent, len + count, sts, acc.ord, acc.s2v, acc.cols, acc.q, d, hBase⟩)

/-- Unmounts one instance (`unmount` removes its DOM and releases its handles). -/
@[specialize unmount]
def KeyedComps.removeSlot [Inhabited S] (unmount : S → BaseIO Unit) (slot : SlotId)
    (kc : KeyedComps Cols S) : BaseIO (KeyedComps Cols S) := do
  let live := kc.isLive slot
  let ⟨parent, len, sts, ord, s2v, cols, q, d, hBase⟩ := kc
  if !live then return ⟨parent, len, sts, ord, s2v, cols, q, d, hBase⟩
  let st := sts[slot.raw.toNat]!
  let sts := sts.set! slot.raw.toNat default
  unmount st
  let vis := s2v.uget slot.raw
  let (ord, s2v) := eraseVisualLoop ord (s2v.uset slot.raw INVALID_ID) vis (len - 1)
  return ⟨parent, len - 1, sts, ord, s2v, cols, q, d, hBase⟩

@[specialize f]
private partial def compEachLoop [Inhabited S] (f : S → BaseIO Unit) (i len : UInt32)
    (ord : @& UInt32Array) (sts : @& Array S) : BaseIO Unit := do
  if i < len then
    f sts[(ord.uget i).toNat]!
    compEachLoop f (i + 1) len ord sts

/-- Runs `f` on every live instance (used to release the handles of a parent being unmounted). -/
@[specialize f]
def KeyedComps.forEach [Inhabited S] (f : S → BaseIO Unit) (kc : @& KeyedComps Cols S) : BaseIO Unit :=
  compEachLoop f 0 kc.len kc.order kc.states

/-- Removes every instance: one `CLEAR_CHILDREN`, then `release` on each instance's handles. -/
@[specialize release]
def KeyedComps.clear {Row : Type} [Inhabited S] [RowStore Cols Row] (release : S → BaseIO Unit)
    (kc : KeyedComps Cols S) : BaseIO (KeyedComps Cols S) := do
  if kc.len == 0 then return kc
  OpBuf.clearChildren kc.parentNode ⟨0⟩ 0
  kc.forEach release
  let ⟨parent, _, sts, ord, s2v, cols, q, d, hBase⟩ := kc
  return ⟨parent, 0, clearArray sts, ord.clear, s2v.clear, RowStore.clearCols cols, q.clear, d.clear, hBase⟩

/-- Updates one field of one row. When a prop of the instance reads the field (`bound`),
    `push cols slot st` recomputes those props from the updated columns, and the instance
    is queued for flush. -/
@[specialize col setCol push f]
def KeyedComps.modifyField {Col α : Type} [Inhabited Col] [Inhabited S] [Column Col α]
    (col : Cols → Col) (setCol : Cols → Col → Cols) (bound : Bool) (push : Cols → UInt32 → S → S)
    (slot : SlotId) (f : α → α) (kc : KeyedComps Cols S) : BaseIO (KeyedComps Cols S) := do
  let live := kc.isLive slot
  let ⟨parent, len, sts, ord, s2v, cols, q, d, hBase⟩ := kc
  if !live then return ⟨parent, len, sts, ord, s2v, cols, q, d, hBase⟩
  let c := col cols
  let cols := setCol cols default
  let c ← Column.modify c slot.raw f (fun _ => pure ())
  let cols := setCol cols c
  if !bound then return ⟨parent, len, sts, ord, s2v, cols, q, d, hBase⟩
  let i := slot.raw.toNat
  let st := sts[i]!
  let sts := sts.set! i default
  let sts := sts.set! i (push cols slot.raw st)
  let (q, d) := enqueue q d slot.raw
  return ⟨parent, len, sts, ord, s2v, cols, q, d, hBase⟩

/-- Applies `f` to the instance at `slot`, if it is live, and queues it. -/
@[specialize f]
def KeyedComps.modifyAt [Inhabited S] (f : S → S) (slot : UInt32) (kc : KeyedComps Cols S)
    : KeyedComps Cols S :=
  let live := kc.isLive ⟨slot⟩
  let ⟨parent, len, sts, ord, s2v, cols, q, d, hBase⟩ := kc
  if !live then ⟨parent, len, sts, ord, s2v, cols, q, d, hBase⟩ else
  let i := slot.toNat
  let st := sts[i]!
  let sts := sts.set! i default
  let (q, d) := enqueue q d slot
  ⟨parent, len, sts.set! i (f st), ord, s2v, cols, q, d, hBase⟩

@[specialize f]
private partial def compMapLoop [Inhabited S] (f : Cols → UInt32 → S → S) (cols : @& Cols)
    (i len : UInt32) (ord : @& UInt32Array) (sts : Array S) (q d : UInt32Array)
    : Array S × UInt32Array × UInt32Array :=
  if i < len then
    let slot := ord.uget i
    let st := sts[slot.toNat]!
    let sts := sts.set! slot.toNat default
    let sts := sts.set! slot.toNat (f cols slot st)
    let (q, d) := enqueue q d slot
    compMapLoop f cols (i + 1) len ord sts q d
  else (sts, q, d)

/-- Applies `f cols slot` to every live instance and queues them all (props that read
    the parent's reactives are pushed this way when those change). -/
@[specialize f]
def KeyedComps.mapLive [Inhabited S] (f : Cols → UInt32 → S → S) (kc : KeyedComps Cols S)
    : KeyedComps Cols S :=
  let ⟨parent, len, sts, ord, s2v, cols, q, d, hBase⟩ := kc
  let (sts, q, d) := compMapLoop f cols 0 len ord sts q d
  ⟨parent, len, sts, ord, s2v, cols, q, d, hBase⟩

@[specialize flush]
private partial def compFlushLoop [Inhabited S] (flush : S → BaseIO S) (i : UInt32)
    (d : @& UInt32Array) (s2v : @& UInt32Array) (sts : Array S) (q : UInt32Array)
    : BaseIO (Array S × UInt32Array) := do
  if i < d.size then
    let slot := d.uget i
    let q := q.uset slot 0
    if s2v.uget slot != INVALID_ID then
      let st := sts[slot.toNat]!
      let sts := sts.set! slot.toNat default
      let st ← flush st
      compFlushLoop flush (i + 1) d s2v (sts.set! slot.toNat st) q
    else
      compFlushLoop flush (i + 1) d s2v sts q
  else
    return (sts, q)

/-- Flushes the queued instances. -/
@[specialize flush]
def KeyedComps.flushDirty [Inhabited S] (flush : S → BaseIO S) (kc : KeyedComps Cols S)
    : BaseIO (KeyedComps Cols S) := do
  if kc.dirty.size == 0 then return kc
  let ⟨parent, len, sts, ord, s2v, cols, q, d, hBase⟩ := kc
  let (sts, q) ← compFlushLoop flush 0 d s2v sts q
  return ⟨parent, len, sts, ord, s2v, cols, q, d.clear, hBase⟩

/-- Runs `step` (a child dispatch) on one instance; queues it when it is left dirty.
    Returns what `step` returns (the child's outgoing messages), or `none` for a dead slot. -/
@[specialize step isDirty]
def KeyedComps.dispatch {β : Type} [Inhabited S] (step : S → BaseIO (β × S)) (isDirty : S → Bool)
    (slot : SlotId) (kc : KeyedComps Cols S) : BaseIO (Option β × KeyedComps Cols S) := do
  let live := kc.isLive slot
  let ⟨parent, len, sts, ord, s2v, cols, q, d, hBase⟩ := kc
  if !live then return (none, ⟨parent, len, sts, ord, s2v, cols, q, d, hBase⟩)
  let i := slot.raw.toNat
  let st := sts[i]!
  let sts := sts.set! i default
  let (b, st) ← step st
  let (q, d) := if isDirty st then enqueue q d slot.raw else (q, d)
  return (some b, ⟨parent, len, sts.set! i st, ord, s2v, cols, q, d, hBase⟩)

/-- Moves an instance to the end of the list (on top in SVG paint order). -/
@[specialize rootOf]
def KeyedComps.moveToEnd [Inhabited S] (rootOf : S → NodeId) (slot : SlotId) (kc : KeyedComps Cols S)
    : BaseIO (KeyedComps Cols S) := do
  let live := kc.isLive slot
  let ⟨parent, len, sts, ord, s2v, cols, q, d, hBase⟩ := kc
  if !live then return ⟨parent, len, sts, ord, s2v, cols, q, d, hBase⟩
  let vis := s2v.uget slot.raw
  if vis + 1 == len then return ⟨parent, len, sts, ord, s2v, cols, q, d, hBase⟩
  OpBuf.insertBefore parent (rootOf sts[slot.raw.toNat]!) NodeId.none
  let (ord, s2v) := eraseVisualLoop ord s2v vis (len - 1)
  return ⟨parent, len, sts, ord.push slot.raw, s2v.uset slot.raw (len - 1), cols, q, d, hBase⟩

end Shief.Collection
