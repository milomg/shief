import Shief.Compiler
import Shief.Std

/-! A floating perf readout for the example pages: when the first frame came, the frame rate,
and what the last interaction cost. Everything is computed here from `onFrame`/`nextFrame`;
`Perf.js` only reports when the app's own listeners finished with an event. -/

namespace Shief

structure Interaction where
  type    : String
  -- id or text of the button, link or field
  target  : String
  -- `performance.now()` before the app's listeners, and after them and their flush
  start   : Float
  done    : Float
  flushes : UInt32
  ops     : UInt32
  deriving Inhabited, HostRepr

/-- Every click, input and change inside the app, once the app has handled it. -/
host_fn onInteraction (cb : Callback Interaction) : Handle

namespace PerfBar

@[inline] def round2 (x : Float) : Float := (x * 100 + 0.5).toUInt64.toFloat / 100

shief_model where
  signal ready   : Bool   := false
  signal readyMs : Float  := 0
  signal fps     : UInt32 := 0
  signal worst   : Float  := 0
  signal acted   : Bool   := false
  signal label   : String := ""
  signal syncMs  : Float  := 0
  signal frameMs : Float  := 0
  signal flushes : UInt32 := 0
  signal ops     : UInt32 := 0
  -- the current one-second window
  var frames  : UInt32 := 0
  var slowest : Float  := 0
  var last    : Float  := 0
  var since   : Float  := 0
  -- the interaction waiting for its frame
  var act     : Interaction := default
  var waiting : Bool := false
  callback firstFrame : Float
  callback frameTick  : Float
  callback interacted : Interaction
  callback painted    : Float

def setReady (t : Float) : ActionM Unit := do
  readyMs.set (round2 t)
  ready.set true

-- Only `var`s change between window ends, so most frames write no ops and skip the flush
def tick (t : Float) : ActionM Unit := do
  let prev ← last.get
  last.set t
  if prev == 0 then
    since.set t
  else
    let n := (← frames.get) + 1
    let gap := t - prev
    let s ← slowest.get
    let w := if gap > s then gap else s
    if t - (← since.get) >= 1000 then
      fps.set n
      worst.set (round2 w)
      frames.set 0
      slowest.set 0
      since.set t
    else
      frames.set n
      slowest.set w

def onAct (i : Interaction) : ActionM Unit := do
  act.set i
  unless (← waiting.get) do
    waiting.set true
    discard <| nextFrame painted

def onPainted (t : Float) : ActionM Unit := do
  waiting.set false
  let i ← act.get
  label.set (if i.target.isEmpty then i.type else i.type ++ " " ++ i.target)
  syncMs.set (round2 (i.done - i.start))
  frameMs.set (round2 (t - i.start))
  flushes.set i.flushes
  ops.set i.ops
  acted.set true

shief_view where
  style "
    #perf-bar { position: fixed; right: 12px; bottom: 12px; z-index: 1000; padding: 8px 12px;
      border-radius: 6px; background: rgba(20, 24, 32, .92); color: #e6edf3;
      box-shadow: 0 4px 16px rgba(0, 0, 0, .25); font: 12px/1.6 ui-monospace, SFMono-Regular, Menlo, monospace;
      font-variant-numeric: tabular-nums; }
    #perf-bar .val { color: #7ee787; font-weight: 600; }"
  on firstFrame := setReady
  on frameTick := tick
  on interacted := onAct
  on painted := onPainted
  on mount := do
    discard <| nextFrame firstFrame
    discard <| onFrame frameTick
    discard <| onInteraction interacted
  view {
    <div id="perf-bar">
      <div>
        <Show when={ready}>"first frame "<span class="val">{readyMs}" ms"</span>" · "</Show>
        <span class="val">{fps}</span>" fps · worst frame "<span class="val">{worst}" ms"</span>
      </div>
      <Show when={acted}>
        <div>
          {label}": sync "<span class="val">{syncMs}" ms"</span>
          " · frame "<span class="val">{frameMs}" ms"</span>
          " · flushes "<span class="val">{flushes}</span>
          " · ops "<span class="val">{ops}</span>
        </div>
      </Show>
    </div>
  }

end PerfBar

end Shief
