import Shief.Runtime.Types
import Shief.Runtime.OpBuf
import Shief.Collection
import Shief.Compiler
import Shief.Perf

namespace Examples.CounterTodo

open Shief Shief.Runtime

structure TodoItem where
  id        : UInt32
  title     : String
  completed : Bool
  deriving BEq, Inhabited, Shief.Store

namespace CounterTodoApp

shief_model where
  signal count      : UInt32 := 0
  memo   doubled    : UInt32 := count * 2
  memo   isEven     : Bool   := (count % 2) == 0
  signal draft      : String := ""
  signal nextTodoId : UInt32 := 1
  table  todos      : TodoItem

def inc : ActionM Unit :=
  count.modify (· + 1)

def dec : ActionM Unit :=
  count.modify (fun c => if c > 0 then c - 1 else 0)

def onDraftInput (val : String) : ActionM Unit :=
  draft.set val

def addTodo : ActionM Unit := do
  let title ← draft.get
  if title != "" then
    let id ← nextTodoId.get
    nextTodoId.set (id + 1)
    todos.push { id, title, completed := false }
    draft.set ""

def toggleTodo (slot : SlotId) (checked : Bool) : ActionM Unit :=
  todos.set_completed slot checked

def deleteTodo (slot : SlotId) : ActionM Unit :=
  todos.remove slot

-- Open todos first: the rows are reconciled by `id`, so only moved items touch the DOM
def sortTodos : ActionM Unit := do
  let rows ← todos.toArray
  todos.setAll (rows.filter (!·.completed) ++ rows.filter (·.completed)) (·.id)

shief_app manifest:="dist/todo-manifest.js" where
  style "
    .app { background: #fff; border-radius: 10px; padding: 24px; box-shadow: 0 2px 12px rgba(0, 0, 0, .08); }
    .app h1, .app h2 { margin-top: 0; color: #111827; }
    .counter-section { margin-bottom: 24px; padding-bottom: 20px; border-bottom: 1px solid #e5e7eb; }
    .stats { display: flex; align-items: center; gap: 18px; margin: 12px 0 16px; flex-wrap: wrap; }
    .stat { font-size: 16px; font-weight: 600; }
    .stat .label { font-weight: 400; color: #6b7280; }
    .controls, .todo-form { display: flex; align-items: center; gap: 8px; }
    .app button { display: inline-flex; align-items: center; justify-content: center; padding: 6px 14px;
    font-size: 14px; font-weight: 500; color: #fff; background-color: #2563eb; border: 1px solid #1d4ed8;
    border-radius: 6px; cursor: pointer; margin-right: 8px; }
    .app button:hover { background-color: #1d4ed8; }
    .app input[type=\"text\"] { padding: 7px 12px; font-size: 14px; border: 1px solid #d1d5db; border-radius: 6px;
    min-width: 240px; margin-right: 8px; }
    .todo-form input[type=\"text\"] { flex: 1; }
    .app .badge { display: inline-block; margin-left: 8px; padding: 2px 10px; font-size: 12px; font-weight: 600;
    color: #065f46; background-color: #d1fae5; border-radius: 999px; }
    #todo-list { list-style: none; padding: 0; margin: 14px 0 0; }
    #todo-list li { display: flex; align-items: center; gap: 10px; padding: 10px 12px; border: 1px solid #e5e7eb;
    border-radius: 6px; margin-bottom: 8px; background: #fafafa; }
    #todo-list li.completed .todo-title { text-decoration: line-through; color: #9ca3af; }
    #todo-list .delete-btn { margin-left: auto; margin-right: 0; background-color: #dc2626; border-color: #b91c1c;
    padding: 4px 10px; font-size: 14px; line-height: 1; }
    #todo-list .delete-btn:hover { background-color: #b91c1c; }"
  view {
    <div class="app">
      <div class="counter-section">
        <h1>"Shief Counter + Todo"</h1>
        <div class="stats">
          <div class="stat">
            <span class="label">"Count: "</span>
            <span id="count">{count}</span>
          </div>
          <div class="stat">
            <span class="label">"Doubled: "</span>
            <span id="doubled">{doubled}</span>
          </div>
          <Show when={isEven}>
            <span id="even-badge" class="badge">"EVEN"</span>
          </Show>
        </div>
        <div class="controls">
          <button id="inc" type="button" on:click={inc}>"+"</button>
          <button id="dec" type="button" on:click={dec}>"-"</button>
        </div>
      </div>
      <div class="todo-section">
        <h2>"Todos"</h2>
        <div class="todo-form">
          <input id="todo-input" type="text" placeholder="Add a todo..." prop:value={draft} on:input={onDraftInput} />
          <button id="add-todo" type="button" on:click={addTodo}>"Add"</button>
          <button id="sort-todos" type="button" on:click={sortTodos}>"Open first"</button>
        </div>
        <ul id="todo-list">
          <For each={todos} as=(item, slot)>
            <li class:completed={item.completed}>
              <input type="checkbox" prop:checked={item.completed} on:check={toggleTodo slot} />
              <span class="todo-title">{item.title}</span>
              <button type="button" class="delete-btn" on:click={deleteTodo slot}>"×"</button>
            </li>
          </For>
        </ul>
      </div>
      <PerfBar />
    </div>
  }

end CounterTodoApp

end Examples.CounterTodo
