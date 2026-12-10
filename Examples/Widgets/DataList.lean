import Shief.Compiler

namespace Examples.Widgets

shief_template DataList (α : Type) where
  prop items : Array α
  prop emptyText : String
  slot item (x : α)
  memo count : UInt32 := items.size.toUInt32

  view {
    <div class="data-list">
      <p class="count">{toString count}</p>
      <Show when={items.isEmpty}><p class="empty">{emptyText}</p></Show>
      <ul>
        <For each={items} key={x.id} as=(x, xs)>
          <li class="item"><Slot name="item" x={x} /></li>
        </For>
      </ul>
    </div>
  }

shief_template Each (α : Type) where
  prop items : Array α
  slot default (x : α)

  view {
    <div class="each">
      <For each={items} key={x.id} as=(x, xs)>
        <Slot x={x} />
      </For>
    </div>
  }

shief_template Chips (α : Type) where
  prop items : Array α
  event chosen : UInt32

  action choose (id : UInt32) := chosen.emit id

  view {
    <div class="chips">
      <For each={items} key={c.id} as=(c, cs)>
        <button class="chip" type="button" on:click={choose c.id}>{c.name}</button>
      </For>
    </div>
  }

end Examples.Widgets
