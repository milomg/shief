/-
  Shief.Runtime.Types — Unboxed Handle Types & Packed Scalar Arrays (Shief ABI v1.1)

  Single-field handle structures erase to raw scalars (`uint32_t`, `uint16_t`, `uint8_t`)
  in Lean 4 LCNF / C codegen. `UInt32Array` and `UInt64Array` wrap `lean_sarray_object`
  indexed directly by `UInt32` to avoid the wasm32 32-bit scalar boxing trap.
-/
namespace Shief.Runtime

def INVALID_ID : UInt32 := 0xFFFF_FFFF

structure SignalId where
  raw : UInt32
  deriving BEq, Inhabited, DecidableEq

structure SlotId where
  raw : UInt32
  deriving BEq, Inhabited, DecidableEq

structure NodeId where
  raw : UInt32
  deriving BEq, Inhabited, DecidableEq

structure OwnerId where
  raw : UInt32
  deriving BEq, Inhabited, DecidableEq

structure TemplateId where
  raw : UInt16
  deriving BEq, Inhabited, DecidableEq

structure StrId where
  raw : UInt16
  deriving BEq, Inhabited, DecidableEq

structure HandlerTag where
  raw : UInt16
  deriving BEq, Inhabited, DecidableEq

structure EventKind where
  raw : UInt8
  deriving BEq, Inhabited, DecidableEq

/-- Unboxed optional `UInt32` using `INVALID_ID` as sentinel (avoids 2 heap allocs on wasm32). -/
structure OptU32 where
  raw : UInt32
  deriving BEq, Inhabited, DecidableEq

@[inline] def OptU32.none : OptU32 := ⟨INVALID_ID⟩
@[inline] def OptU32.some (v : UInt32) : OptU32 := ⟨v⟩
@[inline] def OptU32.isSome (o : OptU32) : Bool := o.raw != INVALID_ID

/-- Well-known handle sentinels & constants (Shief ABI v1.1). -/
@[inline] def NodeId.root     : NodeId     := ⟨0⟩
@[inline] def NodeId.none     : NodeId     := ⟨INVALID_ID⟩
@[inline] def NodeId.offset (n : NodeId) (k : UInt32) : NodeId := ⟨n.raw + k⟩
@[inline] def SlotId.none     : SlotId     := ⟨INVALID_ID⟩
@[inline] def OwnerId.root    : OwnerId    := ⟨0⟩
@[inline] def StrId.empty     : StrId      := ⟨0⟩
@[inline] def HandlerTag.none : HandlerTag := ⟨0⟩

namespace EventKind
  @[inline] def click   : EventKind := ⟨0⟩
  @[inline] def input   : EventKind := ⟨1⟩
  @[inline] def change  : EventKind := ⟨2⟩
  @[inline] def keydown : EventKind := ⟨3⟩
  @[inline] def submit  : EventKind := ⟨4⟩
  @[inline] def focus   : EventKind := ⟨5⟩
  @[inline] def blur    : EventKind := ⟨6⟩
end EventKind

/-! ### Packed Unboxed `UInt32Array` (`lean_sarray_object`, `elem_size = 4`) -/

opaque UInt32ArrayPointed : NonemptyType
def UInt32Array : Type := UInt32ArrayPointed.type

instance : Nonempty UInt32Array := UInt32ArrayPointed.property

@[extern "shief_u32arr_mk_empty"]
opaque UInt32Array.mkEmpty (cap : UInt32) : UInt32Array

@[inline] def UInt32Array.empty : UInt32Array := UInt32Array.mkEmpty 0

instance : Inhabited UInt32Array := ⟨UInt32Array.mkEmpty 0⟩

@[extern "shief_u32arr_size"]
opaque UInt32Array.size (a : @& UInt32Array) : UInt32

@[extern "shief_u32arr_uget"]
opaque UInt32Array.uget (a : @& UInt32Array) (i : UInt32) : UInt32

@[extern "shief_u32arr_uset"]
opaque UInt32Array.uset (a : UInt32Array) (i : UInt32) (v : UInt32) : UInt32Array

@[extern "shief_u32arr_push"]
opaque UInt32Array.push (a : UInt32Array) (v : UInt32) : UInt32Array

@[extern "shief_u32arr_pop"]
opaque UInt32Array.pop (a : UInt32Array) : UInt32Array

@[extern "shief_u32arr_swap"]
opaque UInt32Array.swap (a : UInt32Array) (i j : UInt32) : UInt32Array

@[extern "shief_u32arr_clear"]
opaque UInt32Array.clear (a : UInt32Array) : UInt32Array

@[extern "shief_u32arr_shrink"]
opaque UInt32Array.shrink (a : UInt32Array) (newLen : UInt32) : UInt32Array

@[extern "shief_u32arr_erase_shift"]
opaque UInt32Array.eraseShift (a : UInt32Array) (idx : UInt32) : UInt32Array

@[inline] def UInt32Array.replicate (n : UInt32) (v : UInt32) : UInt32Array := Id.run do
  let mut a := UInt32Array.mkEmpty n
  let mut i : UInt32 := 0
  while i < n do
    a := a.push v
    i := i + 1
  return a

/-! ### Packed Unboxed `UInt64Array` (`lean_sarray_object`, `elem_size = 8`) -/

opaque UInt64ArrayPointed : NonemptyType
def UInt64Array : Type := UInt64ArrayPointed.type

instance : Nonempty UInt64Array := UInt64ArrayPointed.property

@[extern "shief_u64arr_mk_empty"]
opaque UInt64Array.mkEmpty (cap : UInt32) : UInt64Array

@[inline] def UInt64Array.empty : UInt64Array := UInt64Array.mkEmpty 0

instance : Inhabited UInt64Array := ⟨UInt64Array.mkEmpty 0⟩

@[extern "shief_u64arr_size"]
opaque UInt64Array.size (a : @& UInt64Array) : UInt32

@[extern "shief_u64arr_uget"]
opaque UInt64Array.uget (a : @& UInt64Array) (i : UInt32) : UInt64

@[extern "shief_u64arr_uset"]
opaque UInt64Array.uset (a : UInt64Array) (i : UInt32) (v : UInt64) : UInt64Array

@[extern "shief_u64arr_push"]
opaque UInt64Array.push (a : UInt64Array) (v : UInt64) : UInt64Array

@[extern "shief_u64arr_clear"]
opaque UInt64Array.clear (a : UInt64Array) : UInt64Array

@[extern "shief_u64arr_set_bit"]
opaque UInt64Array.setBit (a : UInt64Array) (bitIdx : UInt32) : UInt64Array

@[extern "shief_u64arr_clear_bit"]
opaque UInt64Array.clearBit (a : UInt64Array) (bitIdx : UInt32) : UInt64Array

@[extern "shief_u64arr_ctz"]
opaque UInt64.ctz (x : UInt64) : UInt32

/-! ### Zero-Overhead String Helpers -/

/-- Single-allocation 3-part space-separated string join (`a ++ " " ++ b ++ " " ++ c`). -/
@[extern "shief_str_join3_space"]
opaque join3WithSpace (a b c : @& String) : String

/-- Reads `byteLen` UTF-8 bytes staged by the JS host in `g_ingress_buf` into a Lean `String`. -/
@[extern "shief_ingress_read_str"]
opaque readIngressStr (byteLen : UInt32) : BaseIO String

end Shief.Runtime
