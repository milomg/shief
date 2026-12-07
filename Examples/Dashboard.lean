/-
  Examples.Dashboard — a multi-file app assembled from components in `Examples.Widgets`.

  Each widget lives in its own module and is compiled once; `shief_app` links every
  reachable component into one manifest (dist/dashboard-manifest.js).
-/
import Examples.Widgets.Counter
import Examples.Widgets.TodoList

namespace Examples.Dashboard

open Examples.Widgets

shief_app Dashboard manifest:="dist/dashboard-manifest.js" where
  signal apples : UInt32 := 0
  signal pears  : UInt32 := 0
  signal big    : Bool   := false
  signal todos  : UInt32 := 0
  memo   total  : UInt32 := apples + pears
  memo   pearStep : UInt32 := if big then 10 else 1

  action setApples (v : UInt32) := do apples.set v
  action setPears (v : UInt32) := do pears.set v
  action setTodos (v : UInt32) := do todos.set v
  action toggleBig := do big.modify (!·)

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

end Examples.Dashboard
