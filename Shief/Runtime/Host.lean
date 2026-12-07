/-
  Shief.Runtime.Host — values that cross between Lean and the JS host.

  Everything Shief does in JS beyond patching the DOM goes through two paths:

  - **Lean → JS**: a host call (`host_fn`). Its arguments are written to the op buffer's
    u32 / f64 / string streams and decoded by code the compiler generates in the manifest.
  - **JS → Lean**: a dispatch (a DOM event, or a `Callback` a host function calls). The JS
    side encodes the value into the ingress buffer and Lean reads it back with a cursor.

  `HostRepr α` is how a value of type `α` takes either path. Instances exist for the
  scalars, `String`, `Unit`, `Option`, `Array`, handles and `Callback`; `deriving HostRepr`
  (from `Shief.Compiler`) covers structures whose fields have instances. The compiler
  generates the matching JS encoders and decoders from the type, so the two sides agree
  by construction.
-/
import Shief.Runtime.OpBuf

namespace Shief

/-- An element handle, as given by `ref={x}` in a view. JS receives the element itself. -/
abbrev NodeRef := Runtime.NodeId

/-- Who a host call is made for: the component instance (its root handle) and the base of
    its handler tags. Callbacks are delivered to that instance and dropped once it is gone. -/
structure Owner where
  node  : UInt32
  hBase : UInt32
  deriving Inhabited

/-- Every component `State`. -/
class Instance (σ : Type) where
  base  : σ → Runtime.NodeId
  hBase : σ → UInt32

@[inline] def Owner.of {σ : Type} [Instance σ] (st : σ) : Owner :=
  ⟨(Instance.base st).raw, Instance.hBase st⟩

/-- A component action used as a value: what JS calls to run it. `α` is what it receives.
    In an action body, the name of an action with at most one parameter, used as an
    argument, is a `Callback` (its handler tag). In JS it is a function `emit(value)`. -/
structure Callback (α : Type) where
  tag : UInt32
  deriving Inhabited

/-- A running host resource (a request, a timer, a listener …), from a `host_fn` whose
    result type is `Handle`. `cancel` stops it; it also stops when its owner unmounts. -/
structure Handle where
  id : UInt32 := 0
  deriving Inhabited, BEq

/-- A DOM event type declared with `shief_event`; `α` is what handlers receive. -/
structure Event (α : Type) where
  deriving Inhabited

namespace Runtime.In

/-! Reading the ingress buffer (JS → Lean) with a cursor that each dispatch resets. -/

@[extern "shief_in_u32"] opaque u32 : BaseIO UInt32
@[extern "shief_in_f64"] opaque f64 : BaseIO Float
@[extern "shief_in_str"] opaque str : BaseIO String
@[extern "shief_in_reset"] opaque reset : BaseIO Unit

/-- Next list slot on the path from the dispatching element up to the root (outermost
    `<For>` component instance first); `INVALID_ID` past the end. Used for routing only. -/
@[extern "shief_route_next"] opaque routeNext : BaseIO UInt32
/-- The tag the current instance level sees: the next route pair's list tag, or the handler
    tag once the route is used up. -/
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

/-- JS gets a function that dispatches `cb` on the owner. Callbacks only go to JS. -/
instance {α : Type} : HostRepr (Callback α) where
  write o cb := do OpBuf.wireU32 o.node; OpBuf.wireU32 (o.hBase + cb.tag)
  read := pure default

end HostRepr

/-- The payload of the event being dispatched. -/
@[inline] def Event.read {α : Type} [HostRepr α] (_ : Event α) : BaseIO α := HostRepr.read

namespace Runtime.Host

/-- Mode of `OP_CALL`: a query writes its result to ingress; any other value is a handle
    id (0 for a call nobody can cancel). -/
def QUERY : UInt32 := 0xFFFF_FFFF

/-- 0x1A `OP_CALL`: call host function `fn` (a hash of its name) for `owner`; the
    arguments follow on the u32 / f64 / string streams. -/
@[inline] def callHead (fn mode : UInt32) (owner : Owner) : BaseIO Unit := do
  OpBuf.wireReserve 1 3 0
  OpBuf.wireOp 0x1A
  OpBuf.wireU32 fn
  OpBuf.wireU32 mode
  OpBuf.wireU32 owner.node

/-- Runs the queued ops (the query is the last one) and reads its result. -/
@[inline] def queryResult {α : Type} [HostRepr α] : BaseIO α := do
  OpBuf.wireFlush
  In.reset
  HostRepr.read

@[extern "shief_fx_next_id"]
opaque nextId : BaseIO UInt32

/-- 0x1E `OP_CANCEL` -/
@[inline] def cancel (id : UInt32) : BaseIO Unit := do
  OpBuf.wireReserve 1 1 0
  OpBuf.wireOp 0x1E
  OpBuf.wireU32 id

end Runtime.Host

/-- Stops a resource: its cleanup runs and its callbacks no longer fire. A finished or
    already cancelled handle (or the default `{}`) is ignored. -/
@[inline] def cancel {σ : Type} (h : Handle) : StateT σ BaseIO Unit := fun st => do
  if h.id != 0 then Runtime.Host.cancel h.id
  pure ((), st)

end Shief
