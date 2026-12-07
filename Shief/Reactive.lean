/-
  Shief.Reactive — Scoped Topology (`Graph σ`, `Comp σ`, `Sig σ α`, `ReadSig σ α`),
  Flat SoA `ReactiveArena` (3-State `Clean`/`Check`/`Dirty` with `FLAG_QUEUED`,
  `depSeenVer`, `generations`), and Post-Stabilization `EffectQueue`.
-/
import Shief.Runtime.Types
import Shief.Runtime.OpBuf

namespace Shief.Reactive

open Shief.Runtime

/-! ### Scoped Topology Types (Bonsai.Cont / `ST s` Phantom-Region Pattern) -/

/-- Compile-time capability proving we are inside the setup phase of lexical scope `σ`.
    Runtime representation: single unboxed `OwnerId` (`UInt32`). -/
structure Graph (σ : Type) where
  owner : OwnerId
  deriving Inhabited

/-- Zero-cost lifetime witness: `σOuter` strictly outlives `σInner`. -/
structure Outlives (σOuter σInner : Type) : Prop where
  private mk ::

infixr:50 " ↪ " => Outlives

/-- Read-write signal scoped to region `σ`. Runtime representation: 4-byte unboxed `SignalId`. -/
structure Sig (σ : Type) (α : Type) where
  id : SignalId
  deriving BEq, Inhabited, DecidableEq

/-- Read-only reactive handle (signal, memo, or store field projection). -/
structure ReadSig (σ : Type) (α : Type) where
  id : SignalId
  deriving BEq, Inhabited, DecidableEq

abbrev Memo (σ : Type) (α : Type) := ReadSig σ α

@[inline] def Sig.asRead (s : Sig σ α) : ReadSig σ α := ⟨s.id⟩
@[inline] def ReadSig.inScope (s : ReadSig σOuter α) (_ : σOuter ↪ σInner) : ReadSig σInner α := ⟨s.id⟩

/-- A mounted DOM fragment bound to scope `σ`. -/
structure View (σ : Type) where
  rootNode : NodeId
  owner    : OwnerId
  deriving Inhabited

/-- Typed scoped context key with total default (never panics). -/
structure ContextKey (α : Type) where
  keyId   : UInt32
  default : α

/-! ### Post-Stabilization Effect Queue (Strict-Language Cycle Discipline) -/

inductive Effect where
  | focus    (node : NodeId)
  | dispatch (tag : HandlerTag) (slot : SlotId) (payload : UInt32)
  | custom   (run : BaseIO Unit)

structure EffectQueue where
  items : Array Effect := #[]
  deriving Inhabited

@[inline] def EffectQueue.empty : EffectQueue := { items := #[] }

@[inline] def EffectQueue.push (q : EffectQueue) (e : Effect) : EffectQueue :=
  let { items := arr } := q
  { items := arr.push e }

def EffectQueue.drain (q : EffectQueue)
    (onDispatch : HandlerTag → SlotId → UInt32 → BaseIO Unit) : BaseIO Unit := do
  for e in q.items do
    match e with
    | .focus n => OpBuf.focus n
    | .dispatch tag slot payload => onDispatch tag slot payload
    | .custom fn => fn

/-! ### Flat SoA `ReactiveArena` (Zero RC Cycles by Construction) -/

/-- Node state bitmask flags (in `states : ByteArray`). -/
abbrev STATE_CLEAN : UInt8 := 0x00
abbrev FLAG_CHECK  : UInt8 := 0x01
abbrev FLAG_DIRTY  : UInt8 := 0x02
abbrev FLAG_QUEUED : UInt8 := 0x04

/-- Node kind byte constants (in `kinds : ByteArray`). -/
abbrev KIND_SIGNAL   : UInt8 := 0
abbrev KIND_MEMO     : UInt8 := 1
abbrev KIND_EFFECT   : UInt8 := 2
abbrev KIND_DISPOSED : UInt8 := 3

/-- Value pool tag (in `valPoolKind : ByteArray`) avoiding wasm32 scalar boxing. -/
abbrev POOL_U32 : UInt8 := 0
abbrev POOL_F64 : UInt8 := 1
abbrev POOL_OBJ : UInt8 := 2

/-- Flat integer-indexed SoA reactive graph with 3-state push-pull stabilization,
    `FLAG_QUEUED` duplicate suppression, `depSeenVer` early cutoff, and `generations`
    liveness guards for escaped `ActionM` closures. -/
structure ReactiveArena where
  -- Per-node SoA metadata (indexed by node idx : UInt32)
  nodeCount        : UInt32      := 0
  states           : ByteArray   := ByteArray.empty
  kinds            : ByteArray   := ByteArray.empty
  valPoolKind      : ByteArray   := ByteArray.empty
  versions         : UInt32Array := UInt32Array.empty
  generations      : UInt32Array := UInt32Array.empty
  valSlot          : UInt32Array := UInt32Array.empty
  subsHead         : UInt32Array := UInt32Array.empty
  depsStart        : UInt32Array := UInt32Array.empty
  depsLen          : UInt32Array := UInt32Array.empty
  fnTag            : UInt32Array := UInt32Array.empty
  fnCtx            : UInt32Array := UInt32Array.empty
  freeSigHead      : UInt32      := INVALID_ID

  -- Intrusive subscriber edge pool (zero per-node Array allocs)
  edgeTarget       : UInt32Array := UInt32Array.empty
  edgeNext         : UInt32Array := UInt32Array.empty
  edgeFreeHead     : UInt32      := INVALID_ID

  -- Dependency source table for Check-phase version verification
  depSources       : UInt32Array := UInt32Array.empty
  depSeenVer       : UInt32Array := UInt32Array.empty
  depFreeHead      : UInt32      := INVALID_ID

  -- Typed unboxed value pools
  u32Vals          : UInt32Array := UInt32Array.empty
  f64Vals          : FloatArray  := FloatArray.empty

  -- Hierarchical OwnerId interval + child-tree table
  ownerCount       : UInt32      := 0
  ownerSigStart    : UInt32Array := UInt32Array.empty
  ownerSigEnd      : UInt32Array := UInt32Array.empty
  ownerNodeStart   : UInt32Array := UInt32Array.empty
  ownerNodeEnd     : UInt32Array := UInt32Array.empty
  ownerParent      : UInt32Array := UInt32Array.empty
  ownerFirstChild  : UInt32Array := UInt32Array.empty
  ownerNextSibling : UInt32Array := UInt32Array.empty
  ownerCleanupHd   : UInt32Array := UInt32Array.empty
  freeOwnerHead    : UInt32      := INVALID_ID

  -- Pre-allocated stabilization scratch buffers
  dirtyRoots       : UInt32Array := UInt32Array.empty
  workStack        : UInt32Array := UInt32Array.empty
  effectQueue      : UInt32Array := UInt32Array.empty
  hasDirty         : Bool        := false
  deriving Inhabited

@[inline] private def byteGet (ba : @& ByteArray) (i : UInt32) : UInt8 :=
  let idx := i.toNat
  if h : idx < ba.size then ba[idx] else 0

@[inline] private def byteSet (ba : ByteArray) (i : UInt32) (v : UInt8) : ByteArray :=
  let idx := i.toNat
  if h : idx < ba.size then ba.set idx v h else ba

/-- Pack 24-bit node index + 8-bit generation into a 32-bit `SignalId`. -/
@[inline] def packSignalId (idx gen : UInt32) : SignalId :=
  ⟨(idx &&& (0x00FF_FFFF : UInt32)) ||| ((gen &&& (0xFF : UInt32)) <<< 24)⟩

@[inline] def signalIdx (id : SignalId) : UInt32 := id.raw &&& 0x00FF_FFFF
@[inline] def signalGen (id : SignalId) : UInt32 := id.raw >>> 24

def ReactiveArena.empty : ReactiveArena := {}

/-- Checks liveness + generation match (guards escaped `ActionM` closures after unmount). -/
@[inline] def ReactiveArena.isLive (a : @& ReactiveArena) (id : SignalId) : Bool :=
  let idx := signalIdx id
  if idx < a.nodeCount then
    byteGet a.kinds idx != KIND_DISPOSED &&
      (a.generations.uget idx &&& (0xFF : UInt32)) == signalGen id
  else
    false

/-- Allocate a `UInt32` source signal (reusing a freed slot if available). -/
def ReactiveArena.allocSignalU32 (a : ReactiveArena) (init : UInt32) : ReactiveArena × SignalId :=
  let { nodeCount, states, kinds, valPoolKind, versions, generations, valSlot,
        subsHead, depsStart, depsLen, fnTag, fnCtx, freeSigHead,
        edgeTarget, edgeNext, edgeFreeHead, depSources, depSeenVer, depFreeHead,
        u32Vals, f64Vals, ownerCount, ownerSigStart, ownerSigEnd,
        ownerNodeStart, ownerNodeEnd, ownerParent, ownerFirstChild,
        ownerNextSibling, ownerCleanupHd, freeOwnerHead,
        dirtyRoots, workStack, effectQueue, hasDirty } := a
  if freeSigHead != INVALID_ID then
    let idx := freeSigHead
    let nextFree := valSlot.uget idx
    let gen := generations.uget idx
    let vSlot := u32Vals.size
    let a' : ReactiveArena := {
      nodeCount
      states := byteSet states idx STATE_CLEAN
      kinds := byteSet kinds idx KIND_SIGNAL
      valPoolKind := byteSet valPoolKind idx POOL_U32
      versions := versions.uset idx (versions.uget idx + 1)
      generations
      valSlot := valSlot.uset idx vSlot
      subsHead := subsHead.uset idx INVALID_ID
      depsStart := depsStart.uset idx 0
      depsLen := depsLen.uset idx 0
      fnTag := fnTag.uset idx 0
      fnCtx := fnCtx.uset idx 0
      freeSigHead := nextFree
      edgeTarget, edgeNext, edgeFreeHead, depSources, depSeenVer, depFreeHead
      u32Vals := u32Vals.push init
      f64Vals, ownerCount, ownerSigStart, ownerSigEnd,
      ownerNodeStart, ownerNodeEnd, ownerParent, ownerFirstChild,
      ownerNextSibling, ownerCleanupHd, freeOwnerHead,
      dirtyRoots, workStack, effectQueue, hasDirty
    }
    (a', packSignalId idx gen)
  else
    let idx := nodeCount
    let vSlot := u32Vals.size
    let a' : ReactiveArena := {
      nodeCount := nodeCount + 1
      states := states.push STATE_CLEAN
      kinds := kinds.push KIND_SIGNAL
      valPoolKind := valPoolKind.push POOL_U32
      versions := versions.push 1
      generations := generations.push 0
      valSlot := valSlot.push vSlot
      subsHead := subsHead.push INVALID_ID
      depsStart := depsStart.push 0
      depsLen := depsLen.push 0
      fnTag := fnTag.push 0
      fnCtx := fnCtx.push 0
      freeSigHead
      edgeTarget, edgeNext, edgeFreeHead, depSources, depSeenVer, depFreeHead
      u32Vals := u32Vals.push init
      f64Vals, ownerCount, ownerSigStart, ownerSigEnd,
      ownerNodeStart, ownerNodeEnd, ownerParent, ownerFirstChild,
      ownerNextSibling, ownerCleanupHd, freeOwnerHead,
      dirtyRoots, workStack, effectQueue, hasDirty
    }
    (a', packSignalId idx 0)

/-- Add an intrusive subscriber edge `producer -> consumer`. -/
def ReactiveArena.addSubEdge (a : ReactiveArena) (producer consumer : UInt32) : ReactiveArena :=
  let { nodeCount, states, kinds, valPoolKind, versions, generations, valSlot,
        subsHead, depsStart, depsLen, fnTag, fnCtx, freeSigHead,
        edgeTarget, edgeNext, edgeFreeHead, depSources, depSeenVer, depFreeHead,
        u32Vals, f64Vals, ownerCount, ownerSigStart, ownerSigEnd,
        ownerNodeStart, ownerNodeEnd, ownerParent, ownerFirstChild,
        ownerNextSibling, ownerCleanupHd, freeOwnerHead,
        dirtyRoots, workStack, effectQueue, hasDirty } := a
  let prevHead := subsHead.uget producer
  if edgeFreeHead != INVALID_ID then
    let eIdx := edgeFreeHead
    let nextFree := edgeNext.uget eIdx
    { nodeCount, states, kinds, valPoolKind, versions, generations, valSlot
      subsHead := subsHead.uset producer eIdx
      depsStart, depsLen, fnTag, fnCtx, freeSigHead
      edgeTarget := edgeTarget.uset eIdx consumer
      edgeNext := edgeNext.uset eIdx prevHead
      edgeFreeHead := nextFree
      depSources, depSeenVer, depFreeHead, u32Vals, f64Vals
      ownerCount, ownerSigStart, ownerSigEnd, ownerNodeStart, ownerNodeEnd
      ownerParent, ownerFirstChild, ownerNextSibling, ownerCleanupHd, freeOwnerHead
      dirtyRoots, workStack, effectQueue, hasDirty }
  else
    let eIdx := edgeTarget.size
    { nodeCount, states, kinds, valPoolKind, versions, generations, valSlot
      subsHead := subsHead.uset producer eIdx
      depsStart, depsLen, fnTag, fnCtx, freeSigHead
      edgeTarget := edgeTarget.push consumer
      edgeNext := edgeNext.push prevHead
      edgeFreeHead
      depSources, depSeenVer, depFreeHead, u32Vals, f64Vals
      ownerCount, ownerSigStart, ownerSigEnd, ownerNodeStart, ownerNodeEnd
      ownerParent, ownerFirstChild, ownerNextSibling, ownerCleanupHd, freeOwnerHead
      dirtyRoots, workStack, effectQueue, hasDirty }

/-- Read a live `UInt32` signal/memo value (returns 0 safely if disposed). -/
@[inline] def ReactiveArena.getU32 (a : @& ReactiveArena) (id : SignalId) : UInt32 :=
  if a.isLive id then
    let idx := signalIdx id
    a.u32Vals.uget (a.valSlot.uget idx)
  else
    0

/-- Write a `UInt32` signal with liveness/generation guard + early cutoff. -/
def ReactiveArena.setU32 (a : ReactiveArena) (id : SignalId) (val : UInt32)
    : ReactiveArena × Bool :=
  if !a.isLive id then
    (a, false)
  else
    let idx := signalIdx id
    let vSlot := a.valSlot.uget idx
    if a.u32Vals.uget vSlot == val then
      (a, false)
    else
      let { nodeCount, states, kinds, valPoolKind, versions, generations, valSlot,
            subsHead, depsStart, depsLen, fnTag, fnCtx, freeSigHead,
            edgeTarget, edgeNext, edgeFreeHead, depSources, depSeenVer, depFreeHead,
            u32Vals, f64Vals, ownerCount, ownerSigStart, ownerSigEnd,
            ownerNodeStart, ownerNodeEnd, ownerParent, ownerFirstChild,
            ownerNextSibling, ownerCleanupHd, freeOwnerHead,
            dirtyRoots, workStack, effectQueue, .. } := a
      ({ nodeCount, states, kinds, valPoolKind, versions, generations, valSlot
         subsHead, depsStart, depsLen, fnTag, fnCtx, freeSigHead
         edgeTarget, edgeNext, edgeFreeHead, depSources, depSeenVer, depFreeHead
         u32Vals := u32Vals.uset vSlot val
         f64Vals, ownerCount, ownerSigStart, ownerSigEnd, ownerNodeStart, ownerNodeEnd
         ownerParent, ownerFirstChild, ownerNextSibling, ownerCleanupHd, freeOwnerHead
         dirtyRoots := dirtyRoots.push idx
         workStack, effectQueue, hasDirty := true }, true)

/-- Dispose a single node: marks `KIND_DISPOSED`, bumps `generations`, recycles subscriber edges,
    and pushes `idx` onto `freeSigHead`. -/
def ReactiveArena.disposeNode (a : ReactiveArena) (idx : UInt32) : ReactiveArena :=
  if idx >= a.nodeCount || byteGet a.kinds idx == KIND_DISPOSED then
    a
  else Id.run do
    let { nodeCount, states, kinds, valPoolKind, versions, generations, valSlot,
          subsHead, depsStart, depsLen, fnTag, fnCtx, freeSigHead,
          edgeTarget, edgeNext, edgeFreeHead, depSources, depSeenVer, depFreeHead,
          u32Vals, f64Vals, ownerCount, ownerSigStart, ownerSigEnd,
          ownerNodeStart, ownerNodeEnd, ownerParent, ownerFirstChild,
          ownerNextSibling, ownerCleanupHd, freeOwnerHead,
          dirtyRoots, workStack, effectQueue, hasDirty } := a
    -- Reclaim subscriber edges into `edgeFreeHead`
    let mut e := subsHead.uget idx
    let mut eNext := edgeNext
    let mut eFree := edgeFreeHead
    while e != INVALID_ID do
      let nxt := eNext.uget e
      eNext := eNext.uset e eFree
      eFree := e
      e := nxt
    return {
      nodeCount,
      states := byteSet states idx STATE_CLEAN,
      kinds := byteSet kinds idx KIND_DISPOSED,
      valPoolKind,
      versions,
      generations := generations.uset idx (generations.uget idx + 1),
      valSlot := valSlot.uset idx freeSigHead,
      subsHead := subsHead.uset idx INVALID_ID,
      depsStart, depsLen, fnTag, fnCtx,
      freeSigHead := idx,
      edgeTarget, edgeNext := eNext, edgeFreeHead := eFree,
      depSources, depSeenVer, depFreeHead, u32Vals, f64Vals,
      ownerCount, ownerSigStart, ownerSigEnd, ownerNodeStart, ownerNodeEnd,
      ownerParent, ownerFirstChild, ownerNextSibling, ownerCleanupHd, freeOwnerHead,
      dirtyRoots, workStack, effectQueue, hasDirty
    }

/-- Iterative 3-state (`Clean`/`Check`/`Dirty`) push-pull stabilization with `FLAG_QUEUED`
    duplicate-free queueing and `depSeenVer` early cutoff. -/
def ReactiveArena.stabilize (a : ReactiveArena)
    (evalMemo   : ReactiveArena → UInt32 → UInt32 → BaseIO (ReactiveArena × Bool))
    (evalEffect : ReactiveArena → UInt32 → UInt32 → BaseIO ReactiveArena)
    : BaseIO ReactiveArena := do
  if !a.hasDirty then return a

  -- Phase A: Push-mark pass (duplicate-free via FLAG_QUEUED 0->1 transition)
  let { nodeCount, states, kinds, valPoolKind, versions, generations, valSlot,
        subsHead, depsStart, depsLen, fnTag, fnCtx, freeSigHead,
        edgeTarget, edgeNext, edgeFreeHead, depSources, depSeenVer, depFreeHead,
        u32Vals, f64Vals, ownerCount, ownerSigStart, ownerSigEnd,
        ownerNodeStart, ownerNodeEnd, ownerParent, ownerFirstChild,
        ownerNextSibling, ownerCleanupHd, freeOwnerHead,
        dirtyRoots, workStack, effectQueue, .. } := a

  let mut st := states
  let mut vers := versions
  let mut ws := workStack.clear
  let mut eq := effectQueue.clear

  -- 1. Bump source versions & mark direct subscribers FLAG_DIRTY
  let numRoots := dirtyRoots.size
  let mut rIdx : UInt32 := 0
  while rIdx < numRoots do
    let src := dirtyRoots.uget rIdx
    vers := vers.uset src (vers.uget src + 1)
    let mut e := subsHead.uget src
    while e != INVALID_ID do
      let sub := edgeTarget.uget e
      let k := byteGet kinds sub
      if k != KIND_DISPOSED then
        let prev := byteGet st sub
        st := byteSet st sub (prev ||| FLAG_DIRTY ||| FLAG_QUEUED)
        if (prev &&& FLAG_QUEUED) == 0 then
          if k == KIND_EFFECT then
            eq := eq.push sub
          else
            ws := ws.push sub
      e := edgeNext.uget e
    rIdx := rIdx + 1

  -- 2. Propagate FLAG_CHECK transitively to downstream subscribers
  while ws.size > 0 do
    let top := ws.size - 1
    let n := ws.uget top
    ws := ws.pop
    let mut e := subsHead.uget n
    while e != INVALID_ID do
      let sub := edgeTarget.uget e
      let k := byteGet kinds sub
      if k != KIND_DISPOSED then
        let prev := byteGet st sub
        if (prev &&& (FLAG_CHECK ||| FLAG_DIRTY)) == 0 then
          st := byteSet st sub (prev ||| FLAG_CHECK ||| FLAG_QUEUED)
          if (prev &&& FLAG_QUEUED) == 0 then
            if k == KIND_EFFECT then
              eq := eq.push sub
            else
              ws := ws.push sub
      e := edgeNext.uget e

  let mut arena : ReactiveArena := {
    nodeCount, states := st, kinds, valPoolKind, versions := vers, generations, valSlot,
    subsHead, depsStart, depsLen, fnTag, fnCtx, freeSigHead,
    edgeTarget, edgeNext, edgeFreeHead, depSources, depSeenVer, depFreeHead,
    u32Vals, f64Vals, ownerCount, ownerSigStart, ownerSigEnd,
    ownerNodeStart, ownerNodeEnd, ownerParent, ownerFirstChild,
    ownerNextSibling, ownerCleanupHd, freeOwnerHead,
    dirtyRoots := dirtyRoots.clear, workStack := ws, effectQueue := eq, hasDirty := false
  }

  -- Phase B: Pull-verify & recompute queued effects (with ancestor memo verification & depSeenVer sync)
  let eqLen := arena.effectQueue.size
  let mut ei : UInt32 := 0
  while ei < eqLen do
    let eff := arena.effectQueue.uget ei
    if byteGet arena.kinds eff != KIND_DISPOSED then
      -- First verify upstream memos via iterative stack
      let dStart := arena.depsStart.uget eff
      let dLen   := arena.depsLen.uget eff
      let mut needRun := (byteGet arena.states eff &&& FLAG_DIRTY) != 0
      let mut di : UInt32 := 0
      while di < dLen do
        let depIdx := dStart + di
        let src := arena.depSources.uget depIdx
        let srcState := byteGet arena.states src
        if (srcState &&& (FLAG_CHECK ||| FLAG_DIRTY)) != 0 && byteGet arena.kinds src == KIND_MEMO then
          -- Recompute dirty/check memo and sync its depSeenVer
          let mTag := arena.fnTag.uget src
          let mCtx := arena.fnCtx.uget src
          let (arena', changed) ← evalMemo arena mTag mCtx
          let mut a2 := arena'
          if changed then
            a2 := { a2 with versions := a2.versions.uset src (a2.versions.uget src + 1) }
          -- Sync memo's depSeenVer entries
          let ms := a2.depsStart.uget src
          let ml := a2.depsLen.uget src
          let mut mi : UInt32 := 0
          let mut dsv := a2.depSeenVer
          while mi < ml do
            let u := a2.depSources.uget (ms + mi)
            dsv := dsv.uset (ms + mi) (a2.versions.uget u)
            mi := mi + 1
          arena := { a2 with states := byteSet a2.states src STATE_CLEAN, depSeenVer := dsv }
        if arena.versions.uget src != arena.depSeenVer.uget depIdx then
          needRun := true
        di := di + 1

      -- Sync eff's depSeenVer and clear its state before executing
      let mut dsv := arena.depSeenVer
      let mut si : UInt32 := 0
      while si < dLen do
        let u := arena.depSources.uget (dStart + si)
        dsv := dsv.uset (dStart + si) (arena.versions.uget u)
        si := si + 1
      arena := { arena with states := byteSet arena.states eff STATE_CLEAN, depSeenVer := dsv }

      if needRun then
        let eTag := arena.fnTag.uget eff
        let eCtx := arena.fnCtx.uget eff
        arena ← evalEffect arena eTag eCtx
    ei := ei + 1

  return { arena with effectQueue := arena.effectQueue.clear, workStack := arena.workStack.clear }

/-! ### Runtime Container & Scoped Monads -/

structure Runtime where
  arena          : ReactiveArena := {}
  rootDirtyMask  : UInt64        := 0
  pendingEffects : EffectQueue   := {}
  nextNodeId     : UInt32        := 1
  deriving Inhabited

/-- Setup-phase monad constructing reactive topology once on mount. -/
abbrev Comp (_σ : Type) (α : Type) := StateT Runtime BaseIO α

/-- Tracked reactive read monad (used in memos / dynamic bindings). -/
abbrev ReadM (_σ : Type) (α : Type) := StateT Runtime BaseIO α

/-- Untracked mutation monad for event handlers & effects. -/
abbrev ActionM (α : Type) := StateT Runtime BaseIO α

/-- Top-level application type forbidding any scoped handle from escaping `σ`. -/
def App := ∀ (σ : Type), Graph σ → Comp σ (View σ)

@[inline] def Graph.signalU32 (_g : Graph σ) (init : UInt32) : Comp σ (Sig σ UInt32) := fun rt => do
  let { arena, rootDirtyMask, pendingEffects, nextNodeId } := rt
  let (arena', sid) := arena.allocSignalU32 init
  return (⟨sid⟩, { arena := arena', rootDirtyMask, pendingEffects, nextNodeId })

@[inline] def Sig.sampleU32 (s : Sig σ UInt32) : ActionM UInt32 := fun rt =>
  pure (rt.arena.getU32 s.id, rt)

@[inline] def Sig.setU32 (s : Sig σ UInt32) (v : UInt32) : ActionM Unit := fun rt => do
  let { arena, rootDirtyMask, pendingEffects, nextNodeId } := rt
  let (arena', _) := arena.setU32 s.id v
  return ((), { arena := arena', rootDirtyMask, pendingEffects, nextNodeId })

end Shief.Reactive
