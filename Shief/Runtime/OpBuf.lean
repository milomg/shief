/-
  Shief.Runtime.OpBuf — Lean-side DOM opcode encoder (Shief ABI v1.3) over the
  linear-memory wire primitives in `c/src/shief_bridge.c`.
-/
import Shief.Runtime.Types

namespace Shief.Runtime.OpBuf
@[extern "shief_wire_flush"]
opaque wireFlush : BaseIO Unit
@[extern "shief_wire_reserve"]
opaque wireReserve (ops u32s f64s : UInt32) : BaseIO Unit
@[extern "shief_wire_op"]
opaque wireOp (op : UInt8) : BaseIO Unit
@[extern "shief_wire_u32"]
opaque wireU32 (v : UInt32) : BaseIO Unit
@[extern "shief_wire_f64"]
opaque wireF64 (v : Float) : BaseIO Unit
@[extern "shief_str_is_ascii"]
opaque strIsAscii (s : @& String) : Bool
@[extern "shief_wire_str_bytes"]
opaque wireStrBytes (s : @& String) : BaseIO Unit
@[extern "shief_wire_str_tagged"]
opaque wireStrTagged (s : @& String) : BaseIO Unit
@[extern "shief_wire_batch_begin"]
opaque wireBatchBegin : BaseIO Unit
@[extern "shief_wire_batch_end"]
opaque wireBatchEnd : BaseIO Unit
@[extern "shief_nodes_alloc"]
opaque allocNodes (count : UInt32) : BaseIO UInt32
@[extern "shief_nodes_top"]
opaque nodesTop : BaseIO UInt32
@[extern "shief_nodes_set_top"]
opaque setNodesTop (top : UInt32) : BaseIO Unit
-- Like `allocNodes`, but reuses a released block of the same size.
@[extern "shief_nodes_alloc_reuse"]
opaque allocNodesReuse (count : UInt32) : BaseIO UInt32
@[extern "shief_nodes_release"]
opaque releaseNodesRaw (base count : UInt32) : BaseIO Unit
@[inline] def flush : BaseIO Unit := wireFlush
-- `OP_MOUNT` flag: each instance record starts with its list slot (stamped as `__i`).
def MOUNT_LIST : UInt32 := 0x20000
-- 0x03 `OP_MOUNT`: `count` clones of template `t`, instance `i` taking handles
-- `base + i * stride ..`, inserted before `anchor` if set, else appended to `parent`.
-- One record per instance follows (`u32s`/`f64s` words in all); write nothing else until
-- `mountEnd`. Low 16 bits of `flagsAndStride` are the stride.
@[inline] def mountHead (t : TemplateId) (parent anchor : NodeId)
    (count flagsAndStride : UInt32) (base : NodeId) (hBase u32s f64s : UInt32) : BaseIO Unit := do
  wireReserve 1 (7 + u32s) f64s
  wireBatchBegin
  wireOp 0x03
  wireU32 t.raw.toUInt32
  wireU32 parent.raw
  wireU32 anchor.raw
  wireU32 count
  wireU32 flagsAndStride
  wireU32 base.raw
  wireU32 hBase
@[inline] def mountEnd : BaseIO Unit :=
  wireBatchEnd
-- 0x19 `OP_PATCH`: run binding `id` (manifest `PATCH[id]`) on `n`; values follow via `HostRepr.write`.
@[inline] def patchHead (id : UInt32) (n : NodeId) : BaseIO Unit := do
  wireReserve 1 2 0
  wireOp 0x19
  wireU32 id
  wireU32 n.raw
@[inline] def insertBefore (parent node anchor : NodeId) : BaseIO Unit := do
  wireReserve 1 3 0
  wireOp 0x14
  wireU32 parent.raw
  wireU32 node.raw
  wireU32 anchor.raw
@[inline] def removeNode (n : NodeId) : BaseIO Unit := do
  wireReserve 1 1 0
  wireOp 0x15
  wireU32 n.raw
@[inline] def freeNodes (base : NodeId) (count : UInt32) : BaseIO Unit := do
  wireReserve 1 2 0
  wireOp 0x16
  wireU32 base.raw
  wireU32 count
-- 0x17 `OP_CLEAR_CHILDREN` (`freeCount = 0` skips range nulling).
@[inline] def clearChildren (parent freeBase : NodeId) (freeCount : UInt32) : BaseIO Unit := do
  wireReserve 1 3 0
  wireOp 0x17
  wireU32 parent.raw
  wireU32 freeBase.raw
  wireU32 freeCount
@[inline] def releaseNodes (base : NodeId) (count : UInt32) : BaseIO Unit := do
  freeNodes base count
  releaseNodesRaw base.raw count

end Shief.Runtime.OpBuf
