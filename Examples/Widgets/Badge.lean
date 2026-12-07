/-
  Examples.Widgets.Badge — the smallest component: one prop, no state.
-/
import Shief.Compiler

namespace Examples.Widgets

shief_component Badge where
  prop value : UInt32
  memo big   : Bool := value >= 10

  view {
    <span class="badge" class:big={big}>{value}</span>
  }

end Examples.Widgets
