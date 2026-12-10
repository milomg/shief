import Examples.Whiteboard.Model

namespace Examples.Whiteboard

namespace StatusBar

shief_model where
  prop count    : UInt32
  prop selected : UInt32
  context zoom
  memo pct : UInt32 := (zoom * 100 + 0.5).toUInt32

shief_view where
  style "
    .status { padding: 4px 10px; background: #fff; border-top: 1px solid #e5e7eb;
    color: #495057; font-variant-numeric: tabular-nums; }"
  view {
    <footer class="status">
      <span id="count">{count}</span>" shapes · "
      <span id="selcount">{selected}</span>" selected · "
      <span id="zoom">{pct}</span>"%"
    </footer>
  }

end StatusBar

end Examples.Whiteboard
