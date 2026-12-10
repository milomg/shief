import Shief.Compiler

namespace Examples.Widgets

open Shief.Runtime

structure Todo where
  title : String
  done  : Bool
  deriving BEq, Inhabited, Shief.Store

namespace TodoList

shief_model where
  event  sizeChanged : UInt32
  signal draft : String := ""
  signal size  : UInt32 := 0
  table  items : Todo

def onInput (v : String) : ActionM Unit :=
  draft.set v

def add : ActionM Unit := do
  let t ← draft.get
  if t != "" then
    items.push { title := t, done := false }
    draft.set ""
    size.modify (· + 1)
    sizeChanged.emit (← size.get)

def toggle (slot : SlotId) (checked : Bool) : ActionM Unit :=
  items.set_done slot checked

def remove (slot : SlotId) : ActionM Unit := do
  items.remove slot
  size.modify (· - 1)
  sizeChanged.emit (← size.get)

shief_view where
  style "
    .todos ul { padding-left: 0; list-style: none; }
    .todos li.done span { text-decoration: line-through; color: #9ca3af; }"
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

end TodoList

end Examples.Widgets
