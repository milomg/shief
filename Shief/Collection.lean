/-
  Shief.Collection — runtime helpers shared by compiler-generated `<For>` tables.
-/
import Shief.Runtime.Types

namespace Shief.Collection

open Shief.Runtime

private partial def eraseVisualLoop (ord s2v : UInt32Array) (k last : UInt32)
    : UInt32Array × UInt32Array :=
  if k < last then
    let sl := ord.uget (k + 1)
    eraseVisualLoop (ord.uset k sl) (s2v.uset sl k) (k + 1) last
  else
    (ord.pop, s2v)

/-- Shifts `order[vis+1 .. len-1]` left by 1 and updates `slotToVisual` in one pass,
    keeping both `UInt32Array`s exclusive (`m_rc == 1`) with zero scalar boxing. -/
@[inline] def KeyedTableMeta.eraseVisualAt (order slotToVisual : UInt32Array)
    (vis len : UInt32) : UInt32Array × UInt32Array :=
  eraseVisualLoop order slotToVisual vis (len - 1)

end Shief.Collection
