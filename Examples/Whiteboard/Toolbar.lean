/-
  Examples.Whiteboard.Toolbar — tool and colour pickers.

  `ToolButton` and `Swatch` read and write the `tool` / `ink` contexts directly; the
  `Toolbar` between them and the app never mentions either context.
-/
import Examples.Whiteboard.Model

namespace Examples.Whiteboard

shief_component ToolButton where
  prop id    : UInt32
  prop label : String
  prop hint  : String
  context tool
  memo active : Bool := tool == id

  action pick := do tool.set (← id.get)

  view {
    <button type="button" class="tool" class:active={active} title={hint} on:click={pick}>{label}</button>
  }

shief_component Swatch where
  prop color : String
  context ink
  memo active : Bool := ink == color

  action pick := do ink.set (← color.get)

  view {
    <button type="button" class="swatch" class:active={active} style:background={color} on:click={pick}></button>
  }

shief_component Toolbar where
  event clearAll
  event addMany : UInt32

  action onClear := clearAll.emit
  action onAdd1k := addMany.emit 1000
  action onAdd5k := addMany.emit 5000

  view {
    <nav class="toolbar">
      <ToolButton id={0} label="Select" hint="Select and move (V)" />
      <ToolButton id={1} label="Hand" hint="Pan (H, or hold the middle button)" />
      <ToolButton id={2} label="Draw" hint="Freehand (D)" />
      <ToolButton id={3} label="Rect" hint="Rectangle (R)" />
      <ToolButton id={4} label="Ellipse" hint="Ellipse (O)" />
      <ToolButton id={5} label="Line" hint="Line (L)" />
      <span class="sep"></span>
      <Swatch color="#1d1d1d" />
      <Swatch color="#e03131" />
      <Swatch color="#1971c2" />
      <Swatch color="#2f9e44" />
      <Swatch color="#f08c00" />
      <span class="sep"></span>
      <button type="button" id="add1k" on:click={onAdd1k}>"+1,000"</button>
      <button type="button" id="add5k" on:click={onAdd5k}>"+5,000"</button>
      <button type="button" id="clear" on:click={onClear}>"Clear"</button>
    </nav>
  }

end Examples.Whiteboard
