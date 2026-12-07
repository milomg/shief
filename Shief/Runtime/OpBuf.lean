/-
  Shief.Runtime.OpBuf — Pure-Lean Binary DOM OpCode Encoder (Shief ABI v1.3)

  All DOM opcodes are encoded in pure Lean 4 (`@[inline]`) over 10 generic
  linear-memory wire transport primitives in `c/src/shief_bridge.c`.
  Under Zig/Clang `-O3 -flto=thin`, every opcode inlines directly to flat
  linear-memory writes with zero Lean heap allocations and zero scalar boxing.
-/
import Shief.Runtime.Types

namespace Shief.Runtime.OpBuf

/-! ### Generic Linear-Memory Wire Transport Primitives (`c/src/shief_bridge.c`) -/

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

/-! ### Global DOM handle allocator (`nodes[]` indices shared by every component) -/

/-- Reserves `count` consecutive handles and returns the first one. -/
@[extern "shief_nodes_alloc"]
opaque allocNodes (count : UInt32) : BaseIO UInt32

/-- One past the highest handle handed out so far. -/
@[extern "shief_nodes_top"]
opaque nodesTop : BaseIO UInt32

/-- Lowers the allocation top (used to reclaim a range that ends at the top). -/
@[extern "shief_nodes_set_top"]
opaque setNodesTop (top : UInt32) : BaseIO Unit

/-- Like `allocNodes`, but reuses a block released with `releaseNodes` when one of the same size is free. -/
@[extern "shief_nodes_alloc_reuse"]
opaque allocNodesReuse (count : UInt32) : BaseIO UInt32

@[extern "shief_nodes_release"]
opaque releaseNodesRaw (base count : UInt32) : BaseIO Unit

/-! ### Shief ABI v1.2 DOM Opcodes (100% Pure Lean 4) -/

/-- Flush all buffered DOM commands in one single `env.shief_flush(...)` crossing. -/
@[inline] def flush : BaseIO Unit := wireFlush

/-- 0x01 `OP_CLONE_TMPL`: clone template `t` with handles `[base .. base+stride-1]` and
    handler tags offset by `hBase`. Inserted before `anchor` when it is set, otherwise
    appended to `parent`. -/
@[inline] def cloneTmpl (t : TemplateId) (parent anchor base : NodeId) (hBase : UInt32) : BaseIO Unit := do
  wireReserve 1 5 0
  wireOp 0x01
  wireU32 t.raw.toUInt32
  wireU32 parent.raw
  wireU32 anchor.raw
  wireU32 base.raw
  wireU32 hBase

/-- 0x03 `OP_MOUNT_LIST_BATCH` header. Reserves `6 + count * wordsPerRow` `u32` args upfront
    and disables mid-batch auto-subflush until `mountListBatchEnd`. -/
@[inline] def mountListBatchHead (t : TemplateId) (parent anchor : NodeId)
    (count flagsAndStride : UInt32) (base : NodeId) (wordsPerRow hBase : UInt32) : BaseIO Unit := do
  wireReserve 1 (7 + count * wordsPerRow) 0
  wireBatchBegin
  wireOp 0x03
  wireU32 t.raw.toUInt32
  wireU32 parent.raw
  wireU32 anchor.raw
  wireU32 count
  wireU32 flagsAndStride
  wireU32 base.raw
  wireU32 hBase

/-- Generic batch writer: push one `UInt32` field (e.g. `rowBase`, `rowSlot`, numeric field). -/
@[inline] def mountBatchPushU32 (val : UInt32) : BaseIO Unit :=
  wireU32 val

/-- Generic batch writer: push one `Bool` field (`0` or `1`). -/
@[inline] def mountBatchPushBool (val : Bool) : BaseIO Unit :=
  wireU32 (if val then 1 else 0)

/-- Generic batch writer: push one `Float` field into `f64_args`. -/
@[inline] def mountBatchPushF64 (val : Float) : BaseIO Unit :=
  wireF64 val

/-- Generic batch writer: append borrowed `String` into `str_buf` and push `(strOff, lenAndAscii)`. -/
@[inline] def mountBatchPushStr (s : @& String) : BaseIO Unit :=
  wireStrTagged s

/-- End `OP_MOUNT_LIST_BATCH`. -/
@[inline] def mountListBatchEnd : BaseIO Unit :=
  wireBatchEnd

/-- 0x04 `OP_SET_TEXT_STATIC` -/
@[inline] def setTextStatic (n : NodeId) (s : StrId) : BaseIO Unit := do
  wireReserve 1 2 0
  wireOp 0x04
  wireU32 n.raw
  wireU32 s.raw.toUInt32

/-- 0x05 `OP_SET_TEXT_U32` -/
@[inline] def setTextU32 (n : NodeId) (v : UInt32) : BaseIO Unit := do
  wireReserve 1 2 0
  wireOp 0x05
  wireU32 n.raw
  wireU32 v

/-- 0x06 `OP_SET_TEXT_I32` -/
@[inline] def setTextI32 (n : NodeId) (v : Int32) : BaseIO Unit := do
  wireReserve 1 2 0
  wireOp 0x06
  wireU32 n.raw
  wireU32 v.toUInt32

/-- 0x07 `OP_SET_TEXT_F64` -/
@[inline] def setTextF64 (n : NodeId) (v : Float) : BaseIO Unit := do
  wireReserve 1 1 1
  wireOp 0x07
  wireU32 n.raw
  wireF64 v

/-- 0x08 / 0x09 `OP_SET_TEXT_ASCII` or `OP_SET_TEXT_UTF8` (O(1) ASCII check). -/
@[inline] def setTextStr (n : NodeId) (s : @& String) : BaseIO Unit := do
  wireReserve 1 3 0
  wireOp (if strIsAscii s then 0x08 else 0x09)
  wireU32 n.raw
  wireStrBytes s

/-- 0x0C `OP_SET_ATTR_STATIC` -/
@[inline] def setAttrStatic (n : NodeId) (attr val : StrId) : BaseIO Unit := do
  wireReserve 1 3 0
  wireOp 0x0C
  wireU32 n.raw
  wireU32 attr.raw.toUInt32
  wireU32 val.raw.toUInt32

/-- 0x0D `OP_SET_ATTR_DYN` -/
@[inline] def setAttrDyn (n : NodeId) (attr : StrId) (val : @& String) : BaseIO Unit := do
  wireReserve 1 4 0
  wireOp 0x0D
  wireU32 n.raw
  wireU32 attr.raw.toUInt32
  wireStrTagged val

/-- 0x0E `OP_REMOVE_ATTR` -/
@[inline] def removeAttr (n : NodeId) (attr : StrId) : BaseIO Unit := do
  wireReserve 1 2 0
  wireOp 0x0E
  wireU32 n.raw
  wireU32 attr.raw.toUInt32

/-- 0x0F `OP_SET_CLASS_STATIC` -/
@[inline] def setClassStatic (n : NodeId) (cls : StrId) : BaseIO Unit := do
  wireReserve 1 2 0
  wireOp 0x0F
  wireU32 n.raw
  wireU32 cls.raw.toUInt32

/-- 0x10 `OP_TOGGLE_CLASS` -/
@[inline] def toggleClass (n : NodeId) (cls : StrId) (enabled : Bool) : BaseIO Unit := do
  wireReserve 1 3 0
  wireOp 0x10
  wireU32 n.raw
  wireU32 cls.raw.toUInt32
  wireU32 (if enabled then 1 else 0)

/-- 0x11 `OP_SET_STYLE_PROP` -/
@[inline] def setStyleProp (n : NodeId) (prop : StrId) (val : @& String) : BaseIO Unit := do
  wireReserve 1 4 0
  wireOp 0x11
  wireU32 n.raw
  wireU32 prop.raw.toUInt32
  wireStrTagged val

/-- 0x12 `OP_SET_PROP_BOOL` -/
@[inline] def setPropBool (n : NodeId) (prop : StrId) (val : Bool) : BaseIO Unit := do
  wireReserve 1 3 0
  wireOp 0x12
  wireU32 n.raw
  wireU32 prop.raw.toUInt32
  wireU32 (if val then 1 else 0)

/-- 0x13 `OP_SET_INPUT_VALUE` -/
@[inline] def setInputValue (n : NodeId) (val : @& String) : BaseIO Unit := do
  wireReserve 1 3 0
  wireOp 0x13
  wireU32 n.raw
  wireStrTagged val

/-- 0x14 `OP_INSERT_BEFORE` -/
@[inline] def insertBefore (parent node anchor : NodeId) : BaseIO Unit := do
  wireReserve 1 3 0
  wireOp 0x14
  wireU32 parent.raw
  wireU32 node.raw
  wireU32 anchor.raw

/-- 0x15 `OP_REMOVE_NODE` -/
@[inline] def removeNode (n : NodeId) : BaseIO Unit := do
  wireReserve 1 1 0
  wireOp 0x15
  wireU32 n.raw

/-- 0x16 `OP_FREE_NODES` -/
@[inline] def freeNodes (base : NodeId) (count : UInt32) : BaseIO Unit := do
  wireReserve 1 2 0
  wireOp 0x16
  wireU32 base.raw
  wireU32 count

/-- 0x17 `OP_CLEAR_CHILDREN` (`freeCount = 0` skips range nulling). -/
@[inline] def clearChildren (parent freeBase : NodeId) (freeCount : UInt32) : BaseIO Unit := do
  wireReserve 1 3 0
  wireOp 0x17
  wireU32 parent.raw
  wireU32 freeBase.raw
  wireU32 freeCount

/-- 0x18 `OP_SWAP_NODES` -/
@[inline] def swapNodes (parent a b : NodeId) : BaseIO Unit := do
  wireReserve 1 3 0
  wireOp 0x18
  wireU32 parent.raw
  wireU32 a.raw
  wireU32 b.raw

/-- 0x0B `OP_SET_FMT` header: sets attribute (`target = 0`) or style property (`target = 1`)
    `name` to the chunks of format string `fmt` (split on `\u0000`) interleaved with
    `holes` values, each written next by `fmtNum` or `fmtStr`. -/
@[inline] def setFmtHead (n : NodeId) (name : StrId) (target : UInt32) (fmt : StrId) (holes : UInt32) : BaseIO Unit := do
  wireReserve 1 5 0
  wireOp 0x0B
  wireU32 n.raw
  wireU32 name.raw.toUInt32
  wireU32 target
  wireU32 fmt.raw.toUInt32
  wireU32 holes

@[inline] def fmtNum (v : Float) : BaseIO Unit := do
  wireReserve 0 1 1
  wireU32 0
  wireF64 v

@[inline] def fmtStr (s : @& String) : BaseIO Unit := do
  wireReserve 0 3 0
  wireU32 1
  wireStrTagged s

/-- 0x1B `OP_SET_INSTANCE`: marks `n` as the root of `<For>` component instance `slot`. -/
@[inline] def setInstance (n : NodeId) (slot : UInt32) : BaseIO Unit := do
  wireReserve 1 2 0
  wireOp 0x1B
  wireU32 n.raw
  wireU32 slot

/-- Drops the host's references to `count` handles and makes the block reusable. -/
@[inline] def releaseNodes (base : NodeId) (count : UInt32) : BaseIO Unit := do
  freeNodes base count
  releaseNodesRaw base.raw count

end Shief.Runtime.OpBuf
