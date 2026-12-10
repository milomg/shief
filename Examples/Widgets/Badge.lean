import Shief.Compiler

namespace Examples.Widgets

namespace Badge

shief_model where
  prop value : UInt32
  memo big   : Bool := value >= 10

shief_view {
  <span class="badge" class:big={big}>{value}</span>
}

end Badge

end Examples.Widgets
