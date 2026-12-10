import Examples.Whiteboard.Model

namespace Examples.Whiteboard

namespace StatusBar

shief_model where
  prop count    : UInt32
  prop selected : UInt32
  context zoom
  memo pct : UInt32 := (zoom * 100 + 0.5).toUInt32

shief_view {
  <footer class="status">
    <span id="count">{count}</span>" shapes · "
    <span id="selcount">{selected}</span>" selected · "
    <span id="zoom">{pct}</span>"%"
  </footer>
}

end StatusBar

end Examples.Whiteboard
