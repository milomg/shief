namespace Shief.Runtime

abbrev INVALID_ID : UInt32 := 0xFFFF_FFFF

structure NodeId where
  raw : Nat
  deriving BEq, Inhabited, DecidableEq

@[inline] def NodeId.none : NodeId := ⟨0⟩

opaque UInt32ArrayPointed : NonemptyType
def UInt32Array : Type := UInt32ArrayPointed.type
instance : Nonempty UInt32Array := UInt32ArrayPointed.property
@[extern "shief_u32arr_mk_empty"] opaque UInt32Array.mkEmpty (cap : UInt32) : UInt32Array
instance : Inhabited UInt32Array := ⟨UInt32Array.mkEmpty 0⟩
@[extern "shief_u32arr_size"] opaque UInt32Array.size (a : @& UInt32Array) : UInt32
@[extern "shief_u32arr_uget"] opaque UInt32Array.uget (a : @& UInt32Array) (i : UInt32) : UInt32
@[extern "shief_u32arr_uset"] opaque UInt32Array.uset (a : UInt32Array) (i : UInt32) (v : UInt32) : UInt32Array
@[extern "shief_u32arr_push"] opaque UInt32Array.push (a : UInt32Array) (v : UInt32) : UInt32Array
@[extern "shief_u32arr_index"] opaque UInt32Array.index (old : @& UInt32Array) : UInt32Array
@[extern "shief_u32arr_taken"] opaque UInt32Array.taken (src : @& UInt32Array) (ol : UInt32) : UInt32Array
@[extern "shief_u32arr_lis"] opaque UInt32Array.lis (src : @& UInt32Array) : UInt32Array

namespace OpBuf
@[extern "shief_wire_flush"] opaque flush : BaseIO Unit
@[extern "shief_wire_reserve"] opaque wireReserve (ops u32s f64s : UInt32) : BaseIO Unit
@[extern "shief_wire_op"] opaque wireOp (op : UInt8) : BaseIO Unit
@[extern "shief_wire_u32"] opaque wireU32 (v : UInt32) : BaseIO Unit
@[extern "shief_wire_str_tagged"] opaque wireStrTagged (s : @& String) : BaseIO Unit

@[extern "shief_wire_mount"] opaque wireMount (tid base place slot tag : UInt32) : BaseIO Unit
@[extern "shief_patch_target"] opaque patchTarget (tid base : UInt32) : BaseIO Unit
@[extern "shief_wire_set"] opaque wireSet (bind : UInt32) : BaseIO Unit
@[extern "shief_wire_move"] opaque wireMove (node before : UInt32) : BaseIO Unit
@[extern "shief_wire_detach"] opaque wireDetach (base : UInt32) : BaseIO Unit
@[extern "shief_wire_call"] opaque wireCall (base flags : UInt32) (fn : @& String) (argc : UInt32) : BaseIO UInt32
@[extern "shief_wire_cancel"] opaque wireCancel (id : UInt32) : BaseIO Unit
@[extern "shief_wire_val_str"] opaque wireValStr (s : @& String) : BaseIO Unit
@[extern "shief_wire_val_u32"] opaque wireValU32 (v : UInt32) : BaseIO Unit
@[extern "shief_wire_val_f64"] opaque wireValF64 (v : Float) : BaseIO Unit

@[inline] def wireValBool (b : Bool) : BaseIO Unit :=
  wireU32 (if b then 3 else 2)
@[extern "shief_nodes_alloc_reuse"] opaque allocNodesReuse (count : UInt32) : BaseIO UInt32
@[extern "shief_nodes_release"] opaque releaseNodesRaw (base count : UInt32) : BaseIO Unit
end OpBuf

namespace In
@[extern "shief_route_next"] opaque routeNext : BaseIO UInt32
@[extern "shief_level_tag"] opaque levelTag : BaseIO UInt32
end In

end Shief.Runtime

