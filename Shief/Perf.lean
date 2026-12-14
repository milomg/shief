import Shief.Html
import Shief.Std

/-! A floating perf readout for the example pages: when the first frame came, the frame rate, and what
the last interaction cost. It is a component (`<Mount component={Perf.bar}/>`, with `Perf.css` in the
app's stylesheet): it keeps its own state and makes its own calls, so a frame it counts touches nothing
else on the page. `web/shief-std.js` only reports frames and when the app's own listeners finished. -/

namespace Shief.Perf

structure Model where
  ready   : Bool   := false
  readyMs : Float  := 0
  fps     : UInt32 := 0
  worst   : Float  := 0
  acted   : Bool   := false
  label   : String := ""
  syncMs  : Float  := 0
  frameMs : Float  := 0
  flushes : UInt32 := 0
  ops     : UInt32 := 0
  -- The current one-second window
  frames  : UInt32 := 0
  slowest : Float  := 0
  last    : Float  := 0
  since   : Float  := 0
  -- The interaction waiting for its frame
  act     : Interaction := default
  waiting : Bool   := false
  deriving Inhabited

inductive Msg where
  | firstFrame (t : Float)
  | frame (t : Float)
  | interacted (i : Interaction)
  | painted (t : Float)

@[inline] def round2 (x : Float) : Float := (x * 100 + 0.5).toUInt64.toFloat / 100

def update : Msg → Model → Model
  | .firstFrame t, s => { s with ready := true, readyMs := round2 t }
  | .frame t, s =>
    if s.last == 0 then { s with last := t, since := t } else
    let n := s.frames + 1
    let gap := t - s.last
    let w := if gap > s.slowest then gap else s.slowest
    if t - s.since >= 1000 then { s with last := t, fps := n, worst := round2 w, frames := 0, slowest := 0, since := t }
    else { s with last := t, frames := n, slowest := w }
  | .interacted i, s => { s with act := i, waiting := true }
  | .painted t, s =>
    let i := s.act
    { s with waiting := false, acted := true, label := if i.target.isEmpty then i.type else i.type ++ " " ++ i.target
             syncMs := round2 (i.done - i.start), frameMs := round2 (t - i.start), flushes := i.flushes, ops := i.ops }

def css : String := "
#perf-bar { position: fixed; right: 12px; bottom: 12px; z-index: 1000; padding: 8px 12px;
  border-radius: 6px; background: rgba(20, 24, 32, .92); color: #e6edf3;
  box-shadow: 0 4px 16px rgba(0, 0, 0, .25); font: 12px/1.6 ui-monospace, SFMono-Regular, Menlo, monospace;
  font-variant-numeric: tabular-nums; }
#perf-bar .val { color: #7ee787; font-weight: 600; }"

def view {π : Type} : View (π × Model) Msg := html! (_, s) =>
  <div id="perf-bar">
    <div>
      <Show when={s.ready}>"first frame "<span class="val">{s.readyMs}" ms"</span>" · "</Show>
      <span class="val">{s.fps}</span>" fps · worst frame "<span class="val">{s.worst}" ms"</span>
    </div>
    <Show when={s.acted}>
      <div>
        {s.label}": sync "<span class="val">{s.syncMs}" ms"</span>
        " · frame "<span class="val">{s.frameMs}" ms"</span>
        " · flushes "<span class="val">{s.flushes}</span>
        " · ops "<span class="val">{s.ops}</span>
      </div>
    </Show>
  </div>

def bar {π μ : Type} : Component π Model Msg μ where
  init _ := {}
  update m _ s := update m s
  view := view
  on := on! (_, s) =>
    | mount             => nextFrame .firstFrame
    | while true        => #[onFrame .frame, onInteraction .interacted]
    -- An interaction is timed to the frame after it
    | posedge s.waiting => nextFrame .painted

end Shief.Perf
