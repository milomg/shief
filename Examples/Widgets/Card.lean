import Shief.Compiler

namespace Examples.Widgets

namespace Card

shief_model where
  prop   title  : String
  signal isOpen : Bool := true

def toggle : ActionM Unit := isOpen.modify (!·)

shief_view {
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

end Card

namespace Panel

shief_model where
  prop heading : String

shief_view {
  <div class="panel">
    <Card title={heading}>
      <Fill name="actions"><Slot name="tools" /></Fill>
      <p class="intro">"Panel"</p>
      <Slot />
    </Card>
  </div>
}

end Panel

end Examples.Widgets
