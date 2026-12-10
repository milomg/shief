import Shief.Compiler

namespace Examples.Widgets

namespace Badge

shief_model where
  prop value : UInt32
  memo big   : Bool := value >= 10

shief_view where
  style "
    .badge { padding: 1px 8px; border-radius: 999px; background: #e5e7eb; font-size: 12px; }
    .badge.big { background: #2563eb; color: #fff; }"
  view {
    <span class="badge" class:big={big}>{value}</span>
  }

end Badge

end Examples.Widgets
