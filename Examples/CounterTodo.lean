/-
  Examples.CounterTodo — Declarative Shief Counter + Memos + <Show> + Todo App

  Demonstrates Shief's general-purpose Lean 4 `MetaM` compiler across signals,
  topologically sorted memos with early cutoff, `<Show when={...}>`, controlled
  `<input>` with UTF-8 ingress, `<For>` keyed lists, `prop:checked`, `class:completed`,
  and per-row checkbox + delete actions — with ZERO hand-written JS or OpBuf code.
-/
import Shief.Runtime.Types
import Shief.Runtime.OpBuf
import Shief.Collection
import Shief.Compiler

namespace Examples.CounterTodo

open Shief.Runtime

shief_store TodoItem where
  id : UInt32
  title : String
  completed : Bool

shief_app CounterTodoApp manifest:="dist/todo-manifest.js" where
  signal count      : UInt32 := 0
  memo   doubled    : UInt32 := count * 2
  memo   isEven     : Bool   := (count % 2) == 0
  signal draft      : String := ""
  signal nextTodoId : UInt32 := 1
  table  todos      : TodoItem

  action inc := do
    count.modify (· + 1)

  action dec := do
    count.modify (fun c => if c > 0 then c - 1 else 0)

  action onDraftInput (val : String) := do
    draft.set val

  action addTodo := do
    let title ← draft.get
    if title != "" then
      let id ← nextTodoId.get
      nextTodoId.set (id + 1)
      todos.push { id, title, completed := false }
      draft.set ""

  action toggleTodo (slot : SlotId) (checked : Bool) := do
    todos.set_completed slot checked

  action deleteTodo (slot : SlotId) := do
    todos.remove slot

  -- Open todos first: the rows are reconciled by `id`, so only moved items touch the DOM
  action sortTodos := do
    let rows ← todos.toArray
    todos.setAll (rows.filter (!·.completed) ++ rows.filter (·.completed)) (·.id)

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
    </div>
  }

end Examples.CounterTodo
