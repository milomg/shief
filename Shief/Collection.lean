/-
  Shief.Collection — Zero-Closure SoA `KeyedTableMeta`, O(1) `Selector`,
  `NodeIdAllocator`, and 3-Tier Keyed Diff Helpers (Prefix/Suffix Trim,
  2-Swap Fast-Path, and O(M log M) Patience LIS on unboxed `UInt32Array`).
-/
import Shief.Runtime.Types
import Shief.Runtime.OpBuf

namespace Shief.Collection

open Shief.Runtime

/-! ### Synchronous WASM `NodeIdAllocator` -/

structure NodeIdAllocator where
  nextId       : UInt32      := 1
  freeRunsBase : UInt32Array := UInt32Array.empty
  freeRunsLen  : UInt32Array := UInt32Array.empty
  deriving Inhabited

@[inline] def NodeIdAllocator.allocContiguous (alloc : NodeIdAllocator) (count : UInt32)
    : NodeIdAllocator × NodeId :=
  let { nextId, freeRunsBase, freeRunsLen } := alloc
  let base : NodeId := ⟨nextId⟩
  ({ nextId := nextId + count, freeRunsBase, freeRunsLen }, base)

@[inline] def NodeIdAllocator.freeRange (alloc : NodeIdAllocator) (base : NodeId) (count : UInt32)
    : NodeIdAllocator :=
  let { nextId, freeRunsBase, freeRunsLen } := alloc
  if base.raw + count == nextId then
    { nextId := base.raw, freeRunsBase, freeRunsLen }
  else
    { nextId, freeRunsBase := freeRunsBase.push base.raw, freeRunsLen := freeRunsLen.push count }

/-! ### `KeyedTableMeta` SoA Layout (Exact Shief ABI v1.1 Columns) -/

/-- Tombstone marker for open-addressed `keyToSlotKeys` hash table. -/
def HASH_EMPTY     : UInt32 := 0xFFFF_FFFF
def HASH_TOMBSTONE : UInt32 := 0xFFFF_FFFE

structure KeyedTableMeta where
  len               : UInt32      := 0
  cap               : UInt32      := 0
  parentNode        : NodeId      := NodeId.none
  anchorNode        : NodeId      := NodeId.none
  tmplId            : TemplateId  := ⟨0⟩
  stride            : UInt16      := 0
  hasCleanup        : Bool        := false
  isContiguousRange : Bool        := true
  prevSelectedSlot  : SlotId      := SlotId.none
  currSelectedSlot  : SlotId      := SlotId.none
  -- Core unboxed SoA columns
  rowKeys           : UInt32Array := UInt32Array.empty
  rowDomBase        : UInt32Array := UInt32Array.empty
  order             : UInt32Array := UInt32Array.empty
  slotToVisual      : UInt32Array := UInt32Array.empty
  freeSlots         : UInt32Array := UInt32Array.empty
  dirtyBits         : UInt64Array := UInt64Array.empty
  -- Open-addressed Fibonacci hash table: key -> slotId
  keyToSlotKeys     : UInt32Array := UInt32Array.empty
  keyToSlotVals     : UInt32Array := UInt32Array.empty
  hashMask          : UInt32      := 0
  deriving Inhabited

/-- Pairs `KeyedTableMeta` with `Store`-generated parallel user columns. -/
structure KeyedTable (RowCols : Type) where
  hdr  : KeyedTableMeta
  cols : RowCols
  deriving Inhabited

/-! ### Open-Addressed Fibonacci Hash Table Helpers (`key -> slotId`) -/

@[inline] def hashKey (k : UInt32) (mask : UInt32) : UInt32 :=
  ((k * 2654435769) >>> 16) &&& mask

def hashLookup (keys vals : @& UInt32Array) (mask key : UInt32) : UInt32 := Id.run do
  if mask == 0 && keys.size == 0 then return INVALID_ID
  let mut idx := hashKey key mask
  let mut steps : UInt32 := 0
  let limit := mask + 1
  while steps < limit do
    let k := keys.uget idx
    if k == key then
      return vals.uget idx
    if k == HASH_EMPTY then
      return INVALID_ID
    idx := (idx + 1) &&& mask
    steps := steps + 1
  return INVALID_ID

def hashInsert (keys vals : UInt32Array) (mask key slot : UInt32)
    : UInt32Array × UInt32Array := Id.run do
  let mut ks := keys
  let mut vs := vals
  let mut idx := hashKey key mask
  let mut steps : UInt32 := 0
  let limit := mask + 1
  while steps < limit do
    let k := ks.uget idx
    if k == HASH_EMPTY || k == HASH_TOMBSTONE || k == key then
      ks := ks.uset idx key
      vs := vs.uset idx slot
      return (ks, vs)
    idx := (idx + 1) &&& mask
    steps := steps + 1
  return (ks, vs)

/-! ### Hot Structural Operations (FBIP Exclusive, Zero Allocations) -/

private partial def eraseVisualLoop (ord s2v : UInt32Array) (k last : UInt32)
    : UInt32Array × UInt32Array :=
  if k < last then
    let sl := ord.uget (k + 1)
    eraseVisualLoop (ord.uset k sl) (s2v.uset sl k) (k + 1) last
  else
    (ord.pop, s2v)

/-- Shifts `order[vis+1 .. len-1]` left by 1 and updates `slotToVisual` in one pass,
    preserving `m_rc == 1` on both `UInt32Array`s with zero scalar boxing. -/
@[inline] def KeyedTableMeta.eraseVisualAt (order slotToVisual : UInt32Array)
    (vis len : UInt32) : UInt32Array × UInt32Array :=
  eraseVisualLoop order slotToVisual vis (len - 1)

/-- Scans `dirtyBits : UInt64Array` word-by-word using branchless WASM `i64.ctz`. -/
@[inline] def KeyedTableMeta.forEachDirtyBit (dirtyBits : @& UInt64Array)
    (f : UInt32 → BaseIO Unit) : BaseIO Unit := do
  let nWords := dirtyBits.size
  let mut wordIdx : UInt32 := 0
  while wordIdx < nWords do
    let mut w := dirtyBits.uget wordIdx
    while w != 0 do
      let tz := UInt64.ctz w
      let slot := (wordIdx <<< 6) + tz
      f slot
      w := w &&& (w - 1)
    wordIdx := wordIdx + 1

/-! ### O(1) `Selector` Helper -/

structure Selector where
  prevSlot : SlotId := SlotId.none
  currSlot : SlotId := SlotId.none
  deriving Inhabited

/-- Flushes selection change in at most 2 `OP_SET_CLASS_STATIC` ops with liveness guard. -/
@[inline] def Selector.flush (sel : Selector) (rowDomBase slotToVisual : @& UInt32Array)
    (trOffset : UInt32) (emptyCls activeCls : StrId) : BaseIO Selector := do
  let prev := sel.prevSlot
  let curr := sel.currSlot
  if prev != curr then
    if prev.raw < rowDomBase.size && slotToVisual.uget prev.raw != INVALID_ID then
      OpBuf.setClassStatic ⟨rowDomBase.uget prev.raw + trOffset⟩ emptyCls
    if curr.raw < rowDomBase.size && slotToVisual.uget curr.raw != INVALID_ID then
      OpBuf.setClassStatic ⟨rowDomBase.uget curr.raw + trOffset⟩ activeCls
    return { prevSlot := curr, currSlot := curr }
  return sel

/-! ### 3-Tier Keyed Diff Helpers -/

/-- Tier 1: Common prefix & suffix trim over `oldKeys` and `newKeys`.
    Returns `(start, oldEnd, newEnd)` (exclusive end indices). -/
def trimPrefixSuffix (oldKeys newKeys : @& UInt32Array) : UInt32 × UInt32 × UInt32 := Id.run do
  let mut start : UInt32 := 0
  let mut oldEnd := oldKeys.size
  let mut newEnd := newKeys.size
  while start < oldEnd && start < newEnd && oldKeys.uget start == newKeys.uget start do
    start := start + 1
  while oldEnd > start && newEnd > start && oldKeys.uget (oldEnd - 1) == newKeys.uget (newEnd - 1) do
    oldEnd := oldEnd - 1
    newEnd := newEnd - 1
  return (start, oldEnd, newEnd)

/-- Tier 2: O(1) boundary 2-element swap detector after prefix/suffix trim.
    Returns `true` iff `[start .. oldEnd)` and `[start .. newEnd)` differ solely by swapping
    endpoints `start` and `oldEnd - 1`. -/
def detectTwoSwap (oldKeys newKeys : @& UInt32Array) (start oldEnd newEnd : UInt32) : Bool := Id.run do
  if oldEnd != newEnd || oldEnd <= start + 1 then
    return false
  let last := oldEnd - 1
  if oldKeys.uget start != newKeys.uget last || oldKeys.uget last != newKeys.uget start then
    return false
  let mut i := start + 1
  while i < last do
    if oldKeys.uget i != newKeys.uget i then
      return false
    i := i + 1
  return true

/-- Tier 3: O(M log M) Longest Increasing Subsequence (patience binary search) over `UInt32Array`.
    Entries equal to `INVALID_ID` represent newly inserted rows and are ignored.
    Returns a `UInt32Array` mask of length `seq.size` (`1` = member of LIS, `0` = must move). -/
def computeLISMask (seq : @& UInt32Array) : UInt32Array := Id.run do
  let n := seq.size
  let mut mask := UInt32Array.replicate n 0
  if n == 0 then return mask

  let mut tailIdx := UInt32Array.mkEmpty n
  let mut preds   := UInt32Array.replicate n INVALID_ID

  let mut i : UInt32 := 0
  while i < n do
    let v := seq.uget i
    if v != INVALID_ID then
      let mut lo : UInt32 := 0
      let mut hi : UInt32 := tailIdx.size
      while lo < hi do
        let mid := (lo + hi) >>> 1
        if seq.uget (tailIdx.uget mid) < v then
          lo := mid + 1
        else
          hi := mid
      if lo > 0 then
        preds := preds.uset i (tailIdx.uget (lo - 1))
      if lo == tailIdx.size then
        tailIdx := tailIdx.push i
      else
        tailIdx := tailIdx.uset lo i
    i := i + 1

  if tailIdx.size > 0 then
    let mut cur := tailIdx.uget (tailIdx.size - 1)
    while cur != INVALID_ID do
      mask := mask.uset cur 1
      cur := preds.uget cur
  return mask

end Shief.Collection
