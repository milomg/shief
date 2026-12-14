/-! The C runtime's side of the wire (`c/src/shief_bridge.c`): ops and values out to the host, an event's
route in, node ids, and the unboxed arrays and string helper the core and the benchmark use. -/

namespace Shief.Runtime

def INVALID_ID : UInt32 := 0xFFFF_FFFF

structure NodeId where
  raw : UInt32
  deriving BEq, Inhabited, DecidableEq

@[inline] def NodeId.none : NodeId := ⟨INVALID_ID⟩

/-- A growable array of `UInt32`, unboxed. -/
opaque UInt32ArrayPointed : NonemptyType
def UInt32Array : Type := UInt32ArrayPointed.type
instance : Nonempty UInt32Array := UInt32ArrayPointed.property
@[extern "shief_u32arr_mk_empty"] opaque UInt32Array.mkEmpty (cap : UInt32) : UInt32Array
instance : Inhabited UInt32Array := ⟨UInt32Array.mkEmpty 0⟩
@[extern "shief_u32arr_size"] opaque UInt32Array.size (a : @& UInt32Array) : UInt32
@[extern "shief_u32arr_uget"] opaque UInt32Array.uget (a : @& UInt32Array) (i : UInt32) : UInt32
@[extern "shief_u32arr_uset"] opaque UInt32Array.uset (a : UInt32Array) (i : UInt32) (v : UInt32) : UInt32Array
@[extern "shief_u32arr_push"] opaque UInt32Array.push (a : UInt32Array) (v : UInt32) : UInt32Array

namespace OpBuf
@[extern "shief_wire_flush"] opaque flush : BaseIO Unit
/-- Makes room for this many ops, `UInt32`s and `Float`s. -/
@[extern "shief_wire_reserve"] opaque wireReserve (ops u32s f64s : UInt32) : BaseIO Unit
@[extern "shief_wire_op"] opaque wireOp (op : UInt8) : BaseIO Unit
@[extern "shief_wire_u32"] opaque wireU32 (v : UInt32) : BaseIO Unit
@[extern "shief_wire_f64"] opaque wireF64 (v : Float) : BaseIO Unit
@[extern "shief_wire_str_tagged"] opaque wireStrTagged (s : @& String) : BaseIO Unit
/-- `count` consecutive node ids, reusing released ones when a run that long is free. -/
@[extern "shief_nodes_alloc_reuse"] opaque allocNodesReuse (count : UInt32) : BaseIO UInt32
/-- Frees `count` node ids from `base`: the host drops its references to them after the flush's ops, and they
are reused from the next flush on. -/
@[extern "shief_nodes_release"] opaque releaseNodesRaw (base count : UInt32) : BaseIO Unit
end OpBuf

namespace In
/-- An event's route through nested instances, outermost first; `INVALID_ID` past the end. -/
@[extern "shief_route_next"] opaque routeNext : BaseIO UInt32
@[extern "shief_level_tag"] opaque levelTag : BaseIO UInt32
end In

end Shief.Runtime
