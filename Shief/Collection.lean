/-
  Shief.Collection — the keyed list behind every `table` / `<For>` pair.

  Written once here and specialized per row and component type: the compiler only
  generates each component's mount, flush and dispatch functions and the functions that
  compute an instance's props from its row.
  Every operation destructures `KeyedComps` explicitly and rebuilds it, so the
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

variable {Cols : Type}

/-! ### Keyed lists of component instances -/

/-- A keyed list of component instances: the `<For>` behind every `table`. Each slot holds
    the instance's `State` (`Unit` for a stateless type, whose props are computed from the
    columns when it is patched) and the first handle of its DOM (`bases`). `queued` holds
    each slot's dirty bits (`1` for a stateful instance, which keeps its own), non-zero while
    the slot is in `dirty`. While `contiguous`, every instance's handles lie in
    `[rangeBase, rangeEnd)`, so a list of leaf instances is cleared with one op. -/
structure KeyedComps (Cols S : Type) where
  parentNode   : NodeId
  len          : UInt32
  /-- slot → instance state (`default` once removed) -/
  states       : Array S
  /-- slot → first handle of the instance -/
  bases        : UInt32Array
  /-- visual index → slot -/
  order        : UInt32Array
  /-- slot → visual index (`INVALID_ID` once removed) -/
  slotToVisual : UInt32Array
  cols         : Cols
  /-- slot → dirty bits (non-zero while the slot is in `dirty`) -/
  queued       : UInt32Array
  dirty        : UInt32Array
  hBase        : UInt32
  rangeBase    : UInt32
  rangeEnd     : UInt32
  contiguous   : Bool
  deriving Inhabited

variable {S : Type}

@[inline] def KeyedComps.empty {Row : Type} [RowStore Cols Row] (parent : NodeId) (hBase : UInt32)
    (cap : UInt32 := 64) : KeyedComps Cols S :=
  ⟨parent, 0, Array.mkEmpty cap.toNat, .mkEmpty cap, .mkEmpty cap, .mkEmpty cap,
   RowStore.emptyCols cap, .mkEmpty cap, .mkEmpty 16, hBase, 0, 0, true⟩

@[inline] def KeyedComps.isLive (kc : @& KeyedComps Cols S) (slot : SlotId) : Bool :=
  slot.raw < kc.slotToVisual.size && kc.slotToVisual.uget slot.raw != INVALID_ID

@[inline] def KeyedComps.size (kc : @& KeyedComps Cols S) : UInt32 := kc.len

@[inline] def KeyedComps.hasDirty (kc : @& KeyedComps Cols S) : Bool := kc.dirty.size != 0

/-- The slot shown at visual position `i` (`SlotId.none` past the end). -/
@[inline] def KeyedComps.slotAt (kc : @& KeyedComps Cols S) (i : UInt32) : SlotId :=
  if i < kc.len then ⟨kc.order.uget i⟩ else .none

/-- Reads one field of a live row (`default` for a removed slot). -/
@[inline] def KeyedComps.getField {Col α : Type} [Column Col α] [Inhabited α] (col : Cols → Col)
    (kc : @& KeyedComps Cols S) (slot : SlotId) : α :=
  if kc.isLive slot then Column.get (col kc.cols) slot.raw else default

/-- Adds dirty bits to a slot, queueing it if it was clean. -/
@[inline] private def enqueue (q d : UInt32Array) (slot bits : UInt32) : UInt32Array × UInt32Array :=
  let m := q.uget slot
  if m == 0 then (q.uset slot bits, d.push slot) else (q.uset slot (m ||| bits), d)

/-- Applies `f` to the state at slot `i` (kept exclusive) and adds `bits` to its dirty bits. -/
@[inline] private def touchAt [Inhabited S] (f : S → S) (bits : UInt32) (i : UInt32) (sts : Array S)
    (q d : UInt32Array) : Array S × UInt32Array × UInt32Array :=
  let st := sts[i.toNat]!
  let sts := sts.set! i.toNat default
  let (q, d) := enqueue q d i bits
  (sts.set! i.toNat (f st), q, d)

/-- How a component type is mounted (generated for each component, see `shiefInit`). -/
structure MountInfo where
  tmpl   : TemplateId
  stride : UInt32
  /-- Record size of one instance (`u32` words and `f64`s). -/
  recU32 : UInt32
  recF64 : UInt32
  /-- Nothing to do after the record and nothing to release: no children, lists or mount hook. -/
  leaf   : Bool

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
    (i count base stride vis : UInt32) (seed : α)
    (sts : Array S) (bases ord s2v q : UInt32Array) (cols : Cols) : BaseIO (CompAcc α Cols S) := do
  if i < count then
    let (seed, row) := step seed i
    let slot := sts.size.toUInt32
    OpBuf.wireU32 slot
    let st ← mount slot base row
    compMountLoop mount step (i + 1) count (base + stride) stride (vis + 1) seed
      (sts.push st) (bases.push base) (ord.push slot) (s2v.push vis) (q.push 0) (RowStore.pushRow cols row)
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

/-- Mounts one instance per row produced by `step` (threading `seed`) at the end of the
    list, in one `OP_MOUNT`: `mount slot base row` writes an instance's record and returns
    its state. Then `rest` mounts what each instance contains (skipped for leaf types).
    Returns the seed; the first new slot is `states.size` before the call. -/
@[specialize mount rest step]
def KeyedComps.append {α Row : Type} [Inhabited S] [RowStore Cols Row] (mi : MountInfo)
    (mount : UInt32 → UInt32 → Row → BaseIO S) (rest : S → BaseIO S)
    (step : α → UInt32 → α × Row) (count : UInt32) (seed : α)
    (kc : KeyedComps Cols S) : BaseIO (α × KeyedComps Cols S) := do
  let ⟨parent, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  let first := sts.size
  if count == 0 then
    return (seed, ⟨parent, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩)
  let base ← OpBuf.allocNodes (count * mi.stride)
  let fresh := len == 0
  let rBase := if fresh then base else rBase
  let contig := fresh || (contig && base == rEnd)
  let rEnd := base + count * mi.stride
  OpBuf.mountHead mi.tmpl parent NodeId.none count (OpBuf.MOUNT_LIST ||| mi.stride) ⟨base⟩ hBase
    (count * (1 + mi.recU32)) (count * mi.recF64)
  let acc ← compMountLoop mount step 0 count base mi.stride len seed sts bases ord s2v q cols
  OpBuf.mountEnd
  let sts ← if mi.leaf then pure acc.sts else compRestLoop rest first acc.sts.size acc.sts
  return (acc.seed,
          ⟨parent, len + count, sts, acc.bases, acc.ord, acc.s2v, acc.cols, acc.q, d, hBase, rBase, rEnd, contig⟩)

private partial def eraseVisualLoop (ord s2v : UInt32Array) (k last : UInt32)
    : UInt32Array × UInt32Array :=
  if k < last then
    let sl := ord.uget (k + 1)
    eraseVisualLoop (ord.uset k sl) (s2v.uset sl k) (k + 1) last
  else
    (ord.pop, s2v)

/-- Unmounts one instance (`unmount base st` removes its DOM and releases its handles, which
    may then be reused, so the list's handles are no longer one range it owns). Its slot is
    tombstoned, so stale events for it are ignored. -/
@[specialize unmount]
def KeyedComps.removeSlot [Inhabited S] (unmount : UInt32 → S → BaseIO Unit) (slot : SlotId)
    (kc : KeyedComps Cols S) : BaseIO (KeyedComps Cols S) := do
  let live := kc.isLive slot
  let ⟨parent, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  if !live then return ⟨parent, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩
  let st := sts[slot.raw.toNat]!
  let sts := sts.set! slot.raw.toNat default
  unmount (bases.uget slot.raw) st
  let vis := s2v.uget slot.raw
  let (ord, s2v) := eraseVisualLoop ord (s2v.uset slot.raw INVALID_ID) vis (len - 1)
  return ⟨parent, len - 1, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, false⟩

@[specialize f]
private partial def compEachLoop [Inhabited S] (f : UInt32 → S → BaseIO Unit) (i len : UInt32)
    (ord : @& UInt32Array) (bases : @& UInt32Array) (sts : @& Array S) : BaseIO Unit := do
  if i < len then
    let slot := ord.uget i
    f (bases.uget slot) sts[slot.toNat]!
    compEachLoop f (i + 1) len ord bases sts

/-- Runs `f base st` on every live instance (used to release the handles of a parent being
    unmounted). -/
@[specialize f]
def KeyedComps.forEach [Inhabited S] (f : UInt32 → S → BaseIO Unit) (kc : @& KeyedComps Cols S)
    : BaseIO Unit :=
  compEachLoop f 0 kc.len kc.order kc.bases kc.states

/-- Removes every instance. Leaf instances whose handles are one contiguous range go with
    one `CLEAR_CHILDREN` that also frees the range (and lowers the allocator's top when the
    range is on top); otherwise one `CLEAR_CHILDREN`, then `release` on each instance. -/
@[specialize release]
def KeyedComps.clear {Row : Type} [Inhabited S] [RowStore Cols Row] (leaf : Bool)
    (release : UInt32 → S → BaseIO Unit) (kc : KeyedComps Cols S) : BaseIO (KeyedComps Cols S) := do
  if kc.len == 0 then return kc
  if leaf && kc.contiguous then
    OpBuf.clearChildren kc.parentNode ⟨kc.rangeBase⟩ (kc.rangeEnd - kc.rangeBase)
    if kc.rangeEnd == (← OpBuf.nodesTop) then OpBuf.setNodesTop kc.rangeBase
  else
    OpBuf.clearChildren kc.parentNode ⟨0⟩ 0
    kc.forEach release
  let ⟨parent, _, sts, bases, ord, s2v, cols, q, d, hBase, _, _, _⟩ := kc
  return ⟨parent, 0, clearArray sts, bases.clear, ord.clear, s2v.clear, RowStore.clearCols cols,
          q.clear, d.clear, hBase, 0, 0, true⟩

/-- Updates one field of one row. When the instance reads the field (`bits != 0`), `push cols
    slot st` recomputes its state from the updated columns and `bits` are added to its dirty
    bits. -/
@[specialize col setCol push f]
def KeyedComps.modifyField {Col α : Type} [Inhabited Col] [Inhabited S] [Column Col α]
    (col : Cols → Col) (setCol : Cols → Col → Cols) (bits : UInt32) (push : Cols → UInt32 → S → S)
    (slot : SlotId) (f : α → α) (kc : KeyedComps Cols S) : BaseIO (KeyedComps Cols S) := do
  let live := kc.isLive slot
  let ⟨parent, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  if !live then return ⟨parent, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩
  let c := col cols
  let cols := setCol cols default
  let c ← Column.modify c slot.raw f (fun _ => pure ())
  let cols := setCol cols c
  if bits == 0 then return ⟨parent, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩
  let (sts, q, d) := touchAt (push cols slot.raw) bits slot.raw sts q d
  return ⟨parent, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩

@[specialize col setCol push f]
private partial def updateEveryLoop {Col α : Type} [Inhabited Col] [Inhabited S] [Column Col α]
    (col : Cols → Col) (setCol : Cols → Col → Cols) (bits : UInt32) (push : Cols → UInt32 → S → S)
    (f : α → α) (vis step len : UInt32) (ord : @& UInt32Array)
    (cols : Cols) (sts : Array S) (q d : UInt32Array) : BaseIO (Cols × Array S × UInt32Array × UInt32Array) := do
  if vis < len then
    let slot := ord.uget vis
    let c := col cols
    let cols := setCol cols default
    let c ← Column.modify c slot f (fun _ => pure ())
    let cols := setCol cols c
    if bits != 0 then
      let (sts, q, d) := touchAt (push cols slot) bits slot sts q d
      updateEveryLoop col setCol bits push f (vis + step) step len ord cols sts q d
    else
      updateEveryLoop col setCol bits push f (vis + step) step len ord cols sts q d
  else
    return (cols, sts, q, d)

/-- `modifyField` on every `step`-th visible row, starting at the first. -/
@[specialize col setCol push f]
def KeyedComps.updateEvery {Col α : Type} [Inhabited Col] [Inhabited S] [Column Col α]
    (col : Cols → Col) (setCol : Cols → Col → Cols) (bits : UInt32) (push : Cols → UInt32 → S → S)
    (step : UInt32) (f : α → α) (kc : KeyedComps Cols S) : BaseIO (KeyedComps Cols S) := do
  let ⟨parent, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  if step == 0 then return ⟨parent, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩
  let (cols, sts, q, d) ← updateEveryLoop col setCol bits push f 0 step len ord cols sts q d
  return ⟨parent, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩

/-- Applies `f` to the instance at `slot`, if it is live, and adds `bits` to its dirty bits. -/
@[specialize f]
def KeyedComps.modifyAt [Inhabited S] (f : S → S) (bits : UInt32) (slot : UInt32) (kc : KeyedComps Cols S)
    : KeyedComps Cols S :=
  let live := kc.isLive ⟨slot⟩
  let ⟨parent, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  if !live then ⟨parent, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ else
  let (sts, q, d) := touchAt f bits slot sts q d
  ⟨parent, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩

@[specialize f]
private partial def compMapLoop [Inhabited S] (f : Cols → UInt32 → S → S) (bits : UInt32) (cols : @& Cols)
    (i len : UInt32) (ord : @& UInt32Array) (sts : Array S) (q d : UInt32Array)
    : Array S × UInt32Array × UInt32Array :=
  if i < len then
    let slot := ord.uget i
    let (sts, q, d) := touchAt (f cols slot) bits slot sts q d
    compMapLoop f bits cols (i + 1) len ord sts q d
  else (sts, q, d)

/-- Applies `f cols slot` to every live instance and adds `bits` to their dirty bits (props
    that read the parent's reactives are pushed this way when those change). -/
@[specialize f]
def KeyedComps.mapLive [Inhabited S] (f : Cols → UInt32 → S → S) (bits : UInt32) (kc : KeyedComps Cols S)
    : KeyedComps Cols S :=
  let ⟨parent, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  let (sts, q, d) := compMapLoop f bits cols 0 len ord sts q d
  ⟨parent, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩

@[specialize flush]
private partial def compFlushLoop {E : Type} [Inhabited S] (env : E)
    (flush : E → Cols → UInt32 → UInt32 → UInt32 → S → BaseIO S) (i : UInt32) (cols : @& Cols) (d bases s2v : @& UInt32Array) (sts : Array S) (q : UInt32Array)
    : BaseIO (Array S × UInt32Array) := do
  if i < d.size then
    let slot := d.uget i
    let bits := q.uget slot
    let q := q.uset slot 0
    if s2v.uget slot != INVALID_ID then
      let st := sts[slot.toNat]!
      let sts := sts.set! slot.toNat default
      let st ← flush env cols slot (bases.uget slot) bits st
      compFlushLoop env flush (i + 1) cols d bases s2v (sts.set! slot.toNat st) q
    else
      compFlushLoop env flush (i + 1) cols d bases s2v sts q
  else
    return (sts, q)

/-- Flushes the queued instances: `flush env cols slot base bits st`. What `flush` needs
    besides the instance comes in `env`, so that `flush` closes over nothing and is
    specialized. -/
@[specialize flush]
def KeyedComps.flushDirty {E : Type} [Inhabited S] (env : E)
    (flush : E → Cols → UInt32 → UInt32 → UInt32 → S → BaseIO S)
    (kc : KeyedComps Cols S) : BaseIO (KeyedComps Cols S) := do
  if kc.dirty.size == 0 then return kc
  let ⟨parent, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  let (sts, q) ← compFlushLoop env flush 0 cols d bases s2v sts q
  return ⟨parent, len, sts, bases, ord, s2v, cols, q, d.clear, hBase, rBase, rEnd, contig⟩

/-- Runs `step cols slot base st` (a child dispatch) on one instance; queues it when it is
    left dirty. Returns what `step` returns (the child's outgoing messages), or `none` for a
    dead slot. -/
@[specialize step isDirty]
def KeyedComps.dispatch {β : Type} [Inhabited S] (step : Cols → UInt32 → UInt32 → S → BaseIO (β × S))
    (isDirty : S → Bool) (slot : SlotId) (kc : KeyedComps Cols S) : BaseIO (Option β × KeyedComps Cols S) := do
  let live := kc.isLive slot
  let ⟨parent, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  if !live then return (none, ⟨parent, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩)
  let i := slot.raw.toNat
  let st := sts[i]!
  let sts := sts.set! i default
  let (b, st) ← step cols slot.raw (bases.uget slot.raw) st
  let (q, d) := if isDirty st then enqueue q d slot.raw 1 else (q, d)
  return (some b, ⟨parent, len, sts.set! i st, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩)

/-- Moves an instance to the end of the list (on top in SVG paint order). -/
def KeyedComps.moveToEnd (slot : SlotId) (kc : KeyedComps Cols S) : BaseIO (KeyedComps Cols S) := do
  let live := kc.isLive slot
  let ⟨parent, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  if !live then return ⟨parent, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩
  let vis := s2v.uget slot.raw
  if vis + 1 == len then return ⟨parent, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩
  OpBuf.insertBefore parent ⟨bases.uget slot.raw⟩ NodeId.none
  let (ord, s2v) := eraseVisualLoop ord s2v vis (len - 1)
  return ⟨parent, len, sts, bases, ord.push slot.raw, s2v.uset slot.raw (len - 1), cols, q, d,
          hBase, rBase, rEnd, contig⟩

/-- Swaps the instances at visual positions `i` and `j` (one `SWAP_NODES`). -/
def KeyedComps.swapVisual (i j : UInt32) (kc : KeyedComps Cols S) : BaseIO (KeyedComps Cols S) := do
  let ⟨parent, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩ := kc
  if i < len && j < len && i != j then
    let a := ord.uget i
    let b := ord.uget j
    OpBuf.swapNodes parent ⟨bases.uget a⟩ ⟨bases.uget b⟩
    return ⟨parent, len, sts, bases, (ord.uset i b).uset j a, (s2v.uset a j).uset b i, cols, q, d,
            hBase, rBase, rEnd, contig⟩
  return ⟨parent, len, sts, bases, ord, s2v, cols, q, d, hBase, rBase, rEnd, contig⟩

end Shief.Collection
