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

shief_view where
  style "
    .tool.active { background: #e7f5ff; border-color: #74c0fc; color: #1864ab; }"
  view {
    <button type="button" class="tool" class:active={active} title={hint} on:click={pick}>{label}</button>
  }

end ToolButton

namespace Swatch

shief_model where
  prop color : String
  context mut ink
  memo active : Bool := ink == color

def pick : ActionM Unit := do ink.set (← color.get)

shief_view where
  style "
    .swatch { flex: none; width: 22px; height: 22px; padding: 0 !important; border-radius: 50% !important;
    border: 2px solid #fff !important; box-shadow: 0 0 0 1px #ced4da; }
    .swatch.active { box-shadow: 0 0 0 2px #1c7ed6; }"
  view {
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

shief_view where
  style "
    .toolbar { display: flex; flex-wrap: wrap; align-items: center; gap: 4px; padding: 6px 10px; background: #fff;
    border-bottom: 1px solid #e5e7eb; user-select: none; }
    .toolbar button { font: inherit; height: 28px; padding: 0 10px; border: 1px solid transparent;
    border-radius: 6px; background: transparent; cursor: pointer; }
    .toolbar button:hover { background: #f1f3f5; }
    .sep { width: 1px; height: 20px; margin: 0 6px; background: #e5e7eb; }
    .nav { margin-left: auto; color: #868e96; }
    .nav a { color: inherit; }"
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
      <span class="nav">
        <a href="./index.html">"Benchmark"</a>" · "<a href="./todo.html">"Todo"</a>" · "<a href="./dashboard.html">"Dashboard"</a>
      </span>
    </nav>
  }

end Toolbar

end Examples.Whiteboard
