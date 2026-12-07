/-
  Shief.Runtime.OpBuf — Pure-Lean Binary DOM OpCode Encoder (Shief ABI v1.1)

  All 27 DOM opcodes are encoded in pure Lean 4 (`@[inline]`) over 10 generic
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

/-- Reads `byteLen` UTF-8 bytes staged by the JS host in `g_ingress_buf` into a Lean `String`. -/
@[extern "shief_ingress_read_str"]
opaque ingressReadStr (byteLen : UInt32) : BaseIO String

/-! ### Shief ABI v1.1 DOM Opcodes (100% Pure Lean 4) -/

/-- Flush all buffered DOM commands in one single `env.shief_flush(...)` crossing. -/
@[inline] def flush : BaseIO Unit := wireFlush

/-- 0x01 `OP_CLONE_TMPL`: clone template `t` into `parent` with contiguous handles `[base .. base+stride-1]`. -/
@[inline] def cloneTmpl (t : TemplateId) (parent base : NodeId) : BaseIO Unit := do
  wireReserve 1 3 0
  wireOp 0x01
  wireU32 t.raw.toUInt32
  wireU32 parent.raw
  wireU32 base.raw

/-- 0x02 `OP_CLONE_TMPL_BEFORE`: clone template `t` into `parent` before `anchor` (`NodeId.none` = append). -/
@[inline] def cloneTmplBefore (t : TemplateId) (parent anchor base : NodeId) : BaseIO Unit := do
  wireReserve 1 4 0
  wireOp 0x02
  wireU32 t.raw.toUInt32
  wireU32 parent.raw
  wireU32 anchor.raw
  wireU32 base.raw

/-- 0x03 `OP_MOUNT_LIST_BATCH` header. Reserves `6 + count * wordsPerRow` `u32` args upfront
    and disables mid-batch auto-subflush until `mountListBatchEnd`. -/
@[inline] def mountListBatchHead (t : TemplateId) (parent anchor : NodeId)
    (count flagsAndStride : UInt32) (base : NodeId) (wordsPerRow : UInt32) : BaseIO Unit := do
  wireReserve 1 (6 + count * wordsPerRow) 0
  wireBatchBegin
  wireOp 0x03
  wireU32 t.raw.toUInt32
  wireU32 parent.raw
  wireU32 anchor.raw
  wireU32 count
  wireU32 flagsAndStride
  wireU32 base.raw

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

/-- 0x0A `OP_APPEND_TEXT_STATIC` (`node.appendData(STRINGS[s])`). -/
@[inline] def appendTextStatic (n : NodeId) (s : StrId) : BaseIO Unit := do
  wireReserve 1 2 0
  wireOp 0x0A
  wireU32 n.raw
  wireU32 s.raw.toUInt32

/-- 0x0B `OP_SET_TEXT_PARTS` header + tagged part pushers. -/
@[inline] def setTextPartsBegin (n : NodeId) (partCount : UInt32) : BaseIO Unit := do
  wireReserve 1 (2 + partCount * 3) 0
  wireOp 0x0B
  wireU32 n.raw
  wireU32 partCount

@[inline] def setTextPartsPushStatic (s : StrId) : BaseIO Unit := do
  wireU32 0
  wireU32 s.raw.toUInt32

@[inline] def setTextPartsPushU32 (v : UInt32) : BaseIO Unit := do
  wireU32 1
  wireU32 v

@[inline] def setTextPartsPushStr (s : @& String) : BaseIO Unit := do
  wireU32 (if strIsAscii s then 2 else 3)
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

/-- 0x19 `OP_BIND_EVENT` -/
@[inline] def bindEvent (n : NodeId) (kind : EventKind) (handler : HandlerTag) (slot : SlotId) : BaseIO Unit := do
  wireReserve 1 3 0
  wireOp 0x19
  wireU32 n.raw
  wireU32 ((kind.raw.toUInt32 <<< 16) ||| handler.raw.toUInt32)
  wireU32 slot.raw

/-- 0x1A `OP_FOCUS` -/
@[inline] def focus (n : NodeId) : BaseIO Unit := do
  wireReserve 1 1 0
  wireOp 0x1A
  wireU32 n.raw

end Shief.Runtime.OpBuf
