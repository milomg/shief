import Examples.Whiteboard.Model

namespace Examples.Whiteboard

namespace ToolButton

shief_model where
  prop id    : UInt32
  prop label : String
  prop hint  : String
  context mut tool
  memo active : Bool := tool == id

def pick : ActionM Unit := do tool.set (← id.get)

shief_view {
  <button type="button" class="tool" class:active={active} title={hint} on:click={pick}>{label}</button>
}

end ToolButton

namespace Swatch

shief_model where
  prop color : String
  context mut ink
  memo active : Bool := ink == color

def pick : ActionM Unit := do ink.set (← color.get)

shief_view {
  <button type="button" class="swatch" class:active={active} style:background={color} on:click={pick}></button>
}

end Swatch

namespace Toolbar

shief_model where
  event clearAll
  event addMany : UInt32

def onClear : ActionM Unit := clearAll.emit
def onAdd1k : ActionM Unit := addMany.emit 1000
def onAdd5k : ActionM Unit := addMany.emit 5000

shief_view {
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

end Toolbar

end Examples.Whiteboard
