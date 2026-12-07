/-
  Examples.Widgets.TodoList — a component that owns a keyed table.
-/
import Shief.Compiler

namespace Examples.Widgets

open Shief.Runtime

shief_store Todo where
  title : String
  done  : Bool

shief_component TodoList where
  event  sizeChanged : UInt32
  signal draft : String := ""
  signal size  : UInt32 := 0
  table  items : Todo

  action onInput (v : String) := do
    draft.set v

  action add := do
    let t ← draft.get
    if t != "" then
      items.push { title := t, done := false }
      draft.set ""
      size.modify (· + 1)
      sizeChanged.emit (← size.get)

  action toggle (slot : SlotId) (checked : Bool) := do
    items.set_done slot checked

  action remove (slot : SlotId) := do
    items.removeSlot slot
    size.modify (· - 1)
    sizeChanged.emit (← size.get)

  view {
    <div class="todos">
      <input class="draft" type="text" prop:value={draft} on:input={onInput} />
      <button class="add" type="button" on:click={add}>"Add"</button>
      <ul>
        <For each={items} as=(item, slot)>
          <li class:done={item.done}>
            <input type="checkbox" prop:checked={item.done} on:check={toggle slot} />
            <span>{item.title}</span>
            <button class="rm" type="button" on:click={remove slot}>"×"</button>
          </li>
        </For>
      </ul>
    </div>
  }

end Examples.Widgets
