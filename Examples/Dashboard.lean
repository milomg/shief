import Examples.Widgets.Counter
import Examples.Widgets.TodoList

namespace Examples.Dashboard

open Examples.Widgets

namespace Dashboard

shief_model where
  signal apples   : UInt32 := 0
  signal pears    : UInt32 := 0
  signal big      : Bool   := false
  signal todos    : UInt32 := 0
  memo   total    : UInt32 := apples + pears
  memo   pearStep : UInt32 := if big then 10 else 1

def setApples (v : UInt32) : ActionM Unit := apples.set v
def setPears (v : UInt32) : ActionM Unit := pears.set v
def setTodos (v : UInt32) : ActionM Unit := todos.set v
def toggleBig : ActionM Unit := big.modify (!·)

shief_app manifest:="dist/dashboard-manifest.js" where
  style "
    #dash { background: #fff; border-radius: 10px; padding: 24px; box-shadow: 0 2px 12px rgba(0,0,0,.08); }
    #dash > div { margin-top: 16px; }"
  view {
    <main id="dash">
      <p>"Total: "<span id="total">{total}</span>" · Todos: "<span id="todo-count">{todos}</span></p>
      <button id="big" type="button" on:click={toggleBig}>"Toggle step"</button>
      <div id="apples">
        <Counter label="Apples" step={1} on:changed={setApples} />
      </div>
      <div id="pears">
        <Counter label="Pears" step={pearStep} on:changed={setPears} />
      </div>
      <div id="list">
        <TodoList on:sizeChanged={setTodos} />
      </div>
    </main>
  }

end Dashboard

end Examples.Dashboard
