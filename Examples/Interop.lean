/-
  Examples.Interop — an app's own host functions and events.

  - `measure` is a query: it runs in JS right away and returns a `Size`.
  - `enter` is an event whose decoder (in `Examples/Interop.js`) drops every key but Enter.
  - Each `Ticker` row starts a timer when it mounts (`every`); removing the row stops it.
  - A `Pinger` row starts a timer from an action; clearing the list stops it.
  - `ref={…}` gives actions an element to pass to JS (`measure`, `focus`).
-/
import Shief.Compiler

namespace Examples.Interop

open Shief

structure Size where
  w : Float
  h : Float
  deriving Inhabited, HostRepr

/-- The size of an element's box. -/
host_fn measure (el : NodeRef) : Size

/-- Enter pressed in a text field; the payload is the field's value. -/
shief_event enter : String := enterValue on "keydown"

shief_store Timer where
  label : String

shief_component Ticker where
  prop  label  : String
  event ticked
  signal ticks : UInt32 := 0

  mount := do
    discard <| every 1000 tick

  action tick := do
    ticks.modify (· + 1)
    ticked.emit

  view { <li class="ticker">{label}": "{ticks}</li> }

shief_component Pinger where
  event pinged
  action start := discard <| every 500 ping
  action ping := pinged.emit
  view { <li class="pinger"><button type="button" on:click={start}>"start"</button></li> }

shief_app Interop manifest:="dist/interop-manifest.js" where
  signal width   : Float  := 0
  signal total   : UInt32 := 0
  signal focuses : UInt32 := 0
  table  timers  : Timer
  table  pings   : Timer
  signal pinged  : UInt32 := 0

  action add (s : String) := do
    timers.push { label := s }
    focus (← field.get)

  action measureBox := do
    let s ← measure (← box.get)
    width.set s.w

  action removeFirst := do
    if (← timers.size) > 0 then timers.remove (← timers.slotAt 0)

  action addPinger := pings.push { label := "" }
  action clearPings := pings.clear
  action onPing := pinged.modify (· + 1)

  action onTick := total.modify (· + 1)
  action focused := focuses.modify (· + 1)

  view {
    <div class="interop">
      <input class="name" type="text" ref={field} on:enter={add} on:focus={focused} />
      <div class="box" ref={box}>"box"</div>
      <button class="measure" type="button" on:click={measureBox}>"Measure"</button>
      <button class="remove" type="button" on:click={removeFirst}>"Remove first"</button>
      <p>"width "<span class="width">{width}</span>" · ticks "<span class="total">{total}</span>" · focus "<span class="focuses">{focuses}</span></p>
      <ul class="timers">
        <For each={timers} as=(t, slot)>
          <Ticker label={t.label} on:ticked={onTick} />
        </For>
      </ul>
      <button class="add-ping" type="button" on:click={addPinger}>"Add pinger"</button>
      <button class="clear-pings" type="button" on:click={clearPings}>"Clear pingers"</button>
      <span class="pinged">{pinged}</span>
      <ul class="pings">
        <For each={pings} as=(p, ps)>
          <Pinger on:pinged={onPing} />
        </For>
      </ul>
    </div>
  }

end Examples.Interop
