import Examples.Widgets.Badge

namespace Examples.Widgets

namespace Counter

shief_model where
  prop   label   : String
  prop   step    : UInt32
  event  changed : UInt32
  signal count   : UInt32 := 0

def inc : ActionM Unit := do
  let s ← step.get
  count.modify (· + s)
  changed.emit (← count.get)

def dec : ActionM Unit := do
  let s ← step.get
  count.modify (fun c => if c > s then c - s else 0)
  changed.emit (← count.get)

shief_view where
  style "
    .counter { display: flex; align-items: center; gap: 10px; }
    .counter h3 { margin: 0; width: 70px; font-size: 16px; }
    .count { min-width: 2ch; font-weight: 600; }"
  view {
    <div class="counter">
      <h3>{label}</h3>
      <span class="count">{count}</span>
      <button class="inc" type="button" on:click={inc}>"+"</button>
      <button class="dec" type="button" on:click={dec}>"-"</button>
      <Badge value={count} />
    </div>
  }

end Counter

end Examples.Widgets
