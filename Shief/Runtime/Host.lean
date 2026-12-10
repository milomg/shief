import Shief.Runtime.OpBuf

namespace Shief
abbrev NodeRef := Runtime.NodeId
structure Owner where
  node  : UInt32
  hBase : UInt32
  deriving Inhabited
class Instance (σ : Type) where
  base  : σ → Runtime.NodeId
  hBase : σ → UInt32
@[inline] def Owner.of {σ : Type} [Instance σ] (st : σ) : Owner :=
  ⟨(Instance.base st).raw, Instance.hBase st⟩
structure Callback (α : Type) where
  tag : UInt32
  deriving Inhabited
structure Handle where
  id : UInt32 := 0
  deriving Inhabited, BEq
structure Event (α : Type) where
  deriving Inhabited

namespace Runtime.In
@[extern "shief_in_u32"] opaque u32 : BaseIO UInt32
@[extern "shief_in_f64"] opaque f64 : BaseIO Float
@[extern "shief_in_str"] opaque str : BaseIO String
@[extern "shief_in_reset"] opaque reset : BaseIO Unit
-- Outermost first; `INVALID_ID` past the end.
@[extern "shief_route_next"] opaque routeNext : BaseIO UInt32
@[extern "shief_level_tag"] opaque levelTag : BaseIO UInt32

end Runtime.In
class HostRepr (α : Type) where
  write : Owner → α → BaseIO Unit
  read  : BaseIO α

namespace HostRepr
open _root_.Shief.Runtime
instance : HostRepr UInt32 := ⟨fun _ v => OpBuf.wireU32 v, In.u32⟩
instance : HostRepr Int32 := ⟨fun _ v => OpBuf.wireU32 v.toUInt32, return (← In.u32).toInt32⟩
instance : HostRepr UInt64 := ⟨fun _ v => do OpBuf.wireU32 v.toUInt32; OpBuf.wireU32 (v >>> 32).toUInt32,
  return (← In.u32).toUInt64 ||| ((← In.u32).toUInt64 <<< 32)⟩
instance : HostRepr Float := ⟨fun _ v => OpBuf.wireF64 v, In.f64⟩
instance : HostRepr Bool := ⟨fun _ v => OpBuf.wireU32 (if v then 1 else 0), return (← In.u32) != 0⟩
instance : HostRepr String := ⟨fun _ v => OpBuf.wireStrTagged v, In.str⟩
instance : HostRepr Unit := ⟨fun _ _ => pure (), pure ()⟩
instance : HostRepr SlotId := ⟨fun _ v => OpBuf.wireU32 v.raw, return ⟨← In.u32⟩⟩
instance : HostRepr NodeId := ⟨fun _ v => OpBuf.wireU32 v.raw, return ⟨← In.u32⟩⟩
instance : HostRepr Handle := ⟨fun _ v => OpBuf.wireU32 v.id, return ⟨← In.u32⟩⟩
instance {α : Type} [HostRepr α] : HostRepr (Option α) where
  write o
    | none => OpBuf.wireU32 0
    | some v => do OpBuf.wireU32 1; HostRepr.write o v
  read := do
    if (← In.u32) == 0 then return none
    return some (← HostRepr.read)
instance {α : Type} [HostRepr α] : HostRepr (Array α) where
  write o a := do
    OpBuf.wireU32 a.size.toUInt32
    for v in a do HostRepr.write o v
  read := do
    let n ← In.u32
    let mut a := Array.mkEmpty n.toNat
    for _ in [0:n.toNat] do a := a.push (← HostRepr.read)
    return a
-- Callbacks only go Lean → JS.
instance {α : Type} : HostRepr (Callback α) where
  write o cb := do OpBuf.wireU32 o.node; OpBuf.wireU32 (o.hBase + cb.tag)
  read := pure default

end HostRepr
@[inline] def Event.read {α : Type} [HostRepr α] (_ : Event α) : BaseIO α := HostRepr.read

namespace Runtime.Host
-- `OP_CALL` mode: `QUERY` writes the result to ingress; else a handle id (0 = uncancellable).
def QUERY : UInt32 := 0xFFFF_FFFF
@[inline] def callHead (fn mode : UInt32) (owner : Owner) : BaseIO Unit := do
  OpBuf.wireReserve 1 3 0
  OpBuf.wireOp 0x1A
  OpBuf.wireU32 fn
  OpBuf.wireU32 mode
  OpBuf.wireU32 owner.node
@[inline] def queryResult {α : Type} [HostRepr α] : BaseIO α := do
  OpBuf.wireFlush
  In.reset
  HostRepr.read
@[extern "shief_fx_next_id"]
opaque nextId : BaseIO UInt32
@[inline] def cancel (id : UInt32) : BaseIO Unit := do
  OpBuf.wireReserve 1 1 0
  OpBuf.wireOp 0x1E
  OpBuf.wireU32 id

end Runtime.Host
@[inline] def cancel {σ : Type} (h : Handle) : StateT σ BaseIO Unit := fun st => do
  if h.id != 0 then Runtime.Host.cancel h.id
  pure ((), st)

class EffectResult (α : Type) where
  toHandle : α → Handle

instance : EffectResult Unit := ⟨fun _ => {}⟩
instance : EffectResult Handle := ⟨id⟩
instance : EffectResult (Option Handle) := ⟨fun | some h => h | none => {}⟩

-- Not a tuple, so `Handle.id : UInt32` stays unboxed on wasm32.
structure EffectOut (σ : Type) where
  handle : Handle
  state  : σ

@[inline] def runEffect {σ α : Type} [EffectResult α] (act : StateT σ BaseIO α) (st : σ)
    : BaseIO (EffectOut σ) := do
  let (r, st) ← act st
  pure ⟨EffectResult.toHandle r, st⟩

end Shief
