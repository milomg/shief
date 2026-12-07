/-
  Examples.Widgets.Counter — props, local state, an outgoing event and a nested child.
-/
import Examples.Widgets.Badge

namespace Examples.Widgets

shief_component Counter where
  prop  label   : String
  prop  step    : UInt32
  event changed : UInt32
  signal count  : UInt32 := 0

  action inc := do
    let s ← step.get
    count.modify (· + s)
    changed.emit (← count.get)

  action dec := do
    let s ← step.get
    count.modify (fun c => if c > s then c - s else 0)
    changed.emit (← count.get)

  view {
    <div class="counter">
      <h3>{label}</h3>
      <span class="count">{count}</span>
      <button class="inc" type="button" on:click={inc}>"+"</button>
      <button class="dec" type="button" on:click={dec}>"-"</button>
      <Badge value={count} />
    </div>
  }

end Examples.Widgets
