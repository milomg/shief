import Shief.Compiler

namespace Examples.Interop

open Shief

structure Size where
  w : Float
  h : Float
  deriving Inhabited, HostRepr

host_fn measure (el : NodeRef) : Size

shief_event enter : String := enterValue on "keydown"

structure Timer where
  label : String
  deriving BEq, Inhabited, Shief.Store

namespace Ticker

shief_model where
  prop     label  : String
  event    ticked
  signal   ticks  : UInt32 := 0
  callback onTick

def tick : ActionM Unit := do
  ticks.modify (· + 1)
  ticked.emit

shief_view where
  on onTick := tick
  on mount := every 1000 onTick
  view { <li class="ticker">{label}": "{ticks}</li> }

end Ticker

namespace Pinger

shief_model where
  event    pinged
  callback onPing

def start : ActionM Unit := discard <| every 500 onPing
def ping : ActionM Unit := pinged.emit

shief_view where
  on onPing := ping
  view { <li class="pinger"><button type="button" on:click={start}>"start"</button></li> }

end Pinger

namespace Interop

shief_model where
  signal width   : Float  := 0
  signal total   : UInt32 := 0
  signal focuses : UInt32 := 0
  table  timers  : Timer
  table  pings   : Timer
  signal pinged  : UInt32 := 0
  ref    field
  ref    box

def add (s : String) : ActionM Unit := do
  timers.push { label := s }
  focus (← field.get)

def measureBox : ActionM Unit := do
  let s ← measure (← box.get)
  width.set s.w

def removeFirst : ActionM Unit := do
  if (← timers.size) > 0 then timers.remove (← timers.slotAt 0)

def addPinger : ActionM Unit := pings.push { label := "" }
def clearPings : ActionM Unit := pings.clear
def onPing : ActionM Unit := pinged.modify (· + 1)
def onTick : ActionM Unit := total.modify (· + 1)
def focused : ActionM Unit := focuses.modify (· + 1)

shief_app manifest:="dist/interop-manifest.js" {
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

end Interop

end Examples.Interop
