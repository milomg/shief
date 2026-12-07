/-
  Examples.Whiteboard.ShapeView — one shape. Rendered once per row of the app's `shapes`
  table; moving a shape only touches its `transform`.
-/
import Examples.Whiteboard.Model

namespace Examples.Whiteboard

shief_component ShapeView where
  prop kind     : UInt32
  prop x        : Float
  prop y        : Float
  prop ox       : Float
  prop oy       : Float
  prop w        : Float
  prop h        : Float
  prop d        : String
  prop stroke   : String
  prop fill     : String
  prop selected : Bool

  view {
    <g class="shape" class:selected={selected} transform={s!"translate({x} {y})"}>
      <path class="body" d={d} stroke={stroke} fill={fill} />
      <rect class="sel" x={ox - 4} y={oy - 4} width={w + 8} height={h + 8}
        display={if selected then none else some "none"} />
    </g>
  }

end Examples.Whiteboard
