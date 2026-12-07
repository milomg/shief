/-
  Examples.Widgets.Card — components that take content (slots).

  `Card` shows its title, the content for its `actions` slot, and (while open) its default
  slot's content. `Panel` passes its own slots on to a `Card`: `tools` as the card's
  actions, and its default slot after an introduction.
-/
import Shief.Compiler

namespace Examples.Widgets

shief_component Card where
  prop   title : String
  signal isOpen : Bool := true

  action toggle := do isOpen.modify (!·)

  view {
    <div class="card">
      <header>
        <h3>{title}</h3>
        <Slot name="actions" />
        <button class="fold" type="button" on:click={toggle}>{if isOpen then "−" else "+"}</button>
      </header>
      <Show when={isOpen}>
        <div class="card-body"><Slot /></div>
      </Show>
    </div>
  }

shief_component Panel where
  prop heading : String

  view {
    <div class="panel">
      <Card title={heading}>
        <Fill name="actions"><Slot name="tools" /></Fill>
        <p class="intro">"Panel"</p>
        <Slot />
      </Card>
    </div>
  }

end Examples.Widgets
