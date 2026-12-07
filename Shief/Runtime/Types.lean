/-
  Shief.Runtime.Types — Unboxed Handle Types & Packed Scalar Arrays (Shief ABI v1.1)

  Single-field handle structures erase to raw scalars (`uint32_t`, `uint16_t`, `uint8_t`)
  in Lean 4 LCNF / C codegen. `UInt32Array` and `UInt64Array` wrap `lean_sarray_object`
  indexed directly by `UInt32` to avoid the wasm32 32-bit scalar boxing trap.
-/
namespace Shief.Runtime

def INVALID_ID : UInt32 := 0xFFFF_FFFF

structure SlotId where
  raw : UInt32
  deriving BEq, Inhabited, DecidableEq

structure NodeId where
  raw : UInt32
  deriving BEq, Inhabited, DecidableEq

structure TemplateId where
  raw : UInt16
  deriving BEq, Inhabited, DecidableEq

structure StrId where
  raw : UInt16
  deriving BEq, Inhabited, DecidableEq

/-- Well-known handle sentinels & constants (Shief ABI v1.1). -/
@[inline] def NodeId.none     : NodeId     := ⟨INVALID_ID⟩

/-- Where a component type's strings and templates landed in the linked manifest.
    Written once by the app's init export before anything mounts. -/
structure Link where
  strBase  : UInt32 := 0
  tmplBase : UInt32 := 0
  deriving Inhabited
@[inline] def SlotId.none     : SlotId     := ⟨INVALID_ID⟩

/-- A message a component leaves for its parent: an event (`tag` = 1 + event index) or a
    context write (`tag` = the context id, high bit set). The payload sits in the field
    that matches its type. -/
structure OutMsg where
  tag : UInt32
  u   : UInt32 := 0
  f   : Float := 0
  s   : String := ""
  deriving Inhabited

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

@[extern "shief_u32arr_clear"]
opaque UInt32Array.clear (a : UInt32Array) : UInt32Array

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

/-! ### Zero-Overhead String Helpers -/

/-- Single-allocation 3-part space-separated string join (`a ++ " " ++ b ++ " " ++ c`). -/
@[extern "shief_str_join3_space"]
opaque join3WithSpace (a b c : @& String) : String

end Shief.Runtime
