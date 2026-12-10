import Examples.Whiteboard.Model

namespace Examples.Whiteboard

namespace ShapeView

shief_model where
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

shief_view where
  style "
    .shape { cursor: move; }
    .shape .body { stroke-width: 2; stroke-linecap: round; stroke-linejoin: round; vector-effect: non-scaling-stroke; }
    .shape .sel { fill: none; stroke: #1c7ed6; stroke-width: 1; stroke-dasharray: 4 3;
    vector-effect: non-scaling-stroke; pointer-events: none; }"
  view {
    <g class="shape" class:selected={selected} transform={s!"translate({x} {y})"}>
      <path class="body" d={d} stroke={stroke} fill={fill} />
      <rect class="sel" x={ox - 4} y={oy - 4} width={w + 8} height={h + 8}
        display={if selected then none else some "none"} />
    </g>
  }

end ShapeView

end Examples.Whiteboard
