/-
  Examples.Whiteboard — an infinite-canvas whiteboard.

  - Shapes live in one keyed table; each row is a `ShapeView` component instance.
  - The canvas handles every pointer event itself. Its own `press` event (declared below,
    decoded in `Examples/Whiteboard.js`) also says which shape is under the pointer.
  - `tool`, `zoom` and `ink` are contexts: the toolbar buttons and the status bar read
    them (and the buttons write them) without the components in between knowing.
  - Panning and zooming only change the camera `transform`; moving shapes only changes
    their own `transform`.
-/
import Examples.Whiteboard.ShapeView
import Examples.Whiteboard.Toolbar
import Examples.Whiteboard.StatusBar

namespace Examples.Whiteboard

open Shief Shief.Runtime

namespace Mode
def idle : UInt32 := 0
def move : UInt32 := 1
def marquee : UInt32 := 2
def create : UInt32 := 3
def draw : UInt32 := 4
def pan : UInt32 := 5
end Mode

/-- A press on the canvas: the pointer, and the shape under it (if any). -/
structure Press where
  p   : Pointer
  hit : Option SlotId
  deriving HostRepr

shief_event press : Press := press on "pointerdown"

/-- Shape `i` of a generated batch (for the stress buttons). -/
def randomShape (seed i : UInt32) : Shape :=
  let r1 := nextRand (seed + i * 2654435761 + 1)
  let r2 := nextRand r1
  let r3 := nextRand r2
  let r4 := nextRand r3
  let kind := if r1 % 2 == 0 then Kind.rect else Kind.ellipse
  let w := (20 + r2 % 120).toFloat
  let h := (20 + r3 % 90).toFloat
  let stroke := palette[(r4 % palette.size.toUInt32).toNat]!
  { kind, x := (r3 % 6000).toFloat - 1000, y := (r4 % 4000).toFloat - 800, ox := 0, oy := 0, w, h
    d := kindPath kind w h, stroke, fill := fillFor stroke, selected := false }

shief_app Whiteboard manifest:="dist/whiteboard-manifest.js" where
  signal camX     : Float := 0
  signal camY     : Float := 0
  signal zoom     : Float := 1
  signal tool     : UInt32 := 0
  signal ink      : String := "#1d1d1d"
  signal count    : UInt32 := 0
  signal selCount : UInt32 := 0
  signal marquee  : Bool := false
  signal mx       : Float := 0
  signal my       : Float := 0
  signal mw       : Float := 0
  signal mh       : Float := 0
  signal seed     : UInt32 := 2463534242
  table  shapes   : Shape

  provide tool := tool
  provide zoom := zoom
  provide ink := ink

  var sel    : Array SlotId := #[]
  var mode   : UInt32 := 0
  var active : SlotId := SlotId.none
  -- world position at pointer down, and of the previous move (screen position while panning)
  var startX : Float := 0
  var startY : Float := 0
  var lastX  : Float := 0
  var lastY  : Float := 0
  -- bounding box of the stroke being drawn, relative to its start
  var minX   : Float := 0
  var minY   : Float := 0
  var maxX   : Float := 0
  var maxY   : Float := 0

  action selectShape (s : SlotId) := do
    unless (← shapes.get_selected s) do
      shapes.set_selected s true
      sel.modify (·.push s)
      selCount.modify (· + 1)

  action deselectShape (s : SlotId) := do
    if (← shapes.get_selected s) then
      shapes.set_selected s false
      sel.modify (·.filter (· != s))
      selCount.modify (· - 1)

  action clearSelection := do
    for s in (← sel.get) do shapes.set_selected s false
    sel.set #[]
    selCount.set 0

  action selectAll := do
    let n ← shapes.size
    let mut all : Array SlotId := #[]
    for i in [0:n.toNat] do
      let s ← shapes.slotAt i.toUInt32
      shapes.set_selected s true
      all := all.push s
    sel.set all
    selCount.set n

  action deleteSelected := do
    let ss ← sel.get
    for s in ss do shapes.removeSlot s
    count.modify (· - ss.size.toUInt32)
    sel.set #[]
    selCount.set 0

  action bringToFront := do
    for s in (← sel.get) do shapes.moveToEnd s

  action clearAll := do
    shapes.clear
    sel.set #[]
    count.set 0
    selCount.set 0

  action addMany (n : UInt32) := do
    let s0 ← seed.get
    let _ ← shapes.appendBatch n (randomShape s0)
    seed.set (nextRand (s0 + n))
    count.modify (· + n)

  -- Selects exactly the shapes that intersect the world rectangle
  action selectInRect (x0 : Float) (y0 : Float) (x1 : Float) (y1 : Float) := do
    let n ← shapes.size
    let mut hits : Array SlotId := #[]
    for i in [0:n.toNat] do
      let s ← shapes.slotAt i.toUInt32
      let x := (← shapes.get_x s) + (← shapes.get_ox s)
      let y := (← shapes.get_y s) + (← shapes.get_oy s)
      let inside := x < x1 && x + (← shapes.get_w s) > x0 && y < y1 && y + (← shapes.get_h s) > y0
      if inside != (← shapes.get_selected s) then shapes.set_selected s inside
      if inside then hits := hits.push s
    sel.set hits
    selCount.set hits.size.toUInt32

  -- Window keys, for as long as the app is mounted
  mount := do
    discard <| onKeyDown key

  action down (e : Press) := do
    let p := e.p
    capturePointer (← canvas.get) p.id
    let z ← zoom.get
    let wx := (p.x - (← camX.get)) / z
    let wy := (p.y - (← camY.get)) / z
    startX.set wx
    startY.set wy
    lastX.set wx
    lastY.set wy
    let t ← tool.get
    if p.buttons &&& Buttons.middle != 0 || t == Tool.hand then
      mode.set Mode.pan
      lastX.set p.x
      lastY.set p.y
    else if t == Tool.select then
      if let some s := e.hit then
        if p.shift then
          if (← shapes.get_selected s) then deselectShape s else selectShape s
        else if !(← shapes.get_selected s) then
          clearSelection
          selectShape s
        mode.set Mode.move
      else
        unless p.shift do clearSelection
        mode.set Mode.marquee
        marquee.set true
        mx.set p.x
        my.set p.y
        mw.set 0
        mh.set 0
    else
      clearSelection
      let ink ← ink.get
      let kind := if t == Tool.ellipse then Kind.ellipse else if t == Tool.rect then Kind.rect else Kind.path
      let s ← shapes.add { kind, x := wx, y := wy, ox := 0, oy := 0, w := 0, h := 0
                           d := if t == Tool.draw then "M0 0" else ""
                           stroke := ink, fill := if kind == Kind.path then "none" else fillFor ink
                           selected := false }
      active.set s
      count.modify (· + 1)
      minX.set 0
      minY.set 0
      maxX.set 0
      maxY.set 0
      mode.set (if t == Tool.draw then Mode.draw else Mode.create)

  action move (p : Pointer) := do
    let m ← mode.get
    if m == Mode.idle then return
    let z ← zoom.get
    let wx := (p.x - (← camX.get)) / z
    let wy := (p.y - (← camY.get)) / z
    let sx ← startX.get
    let sy ← startY.get
    if m == Mode.pan then
      let dx := p.x - (← lastX.get)
      let dy := p.y - (← lastY.get)
      camX.modify (· + dx)
      camY.modify (· + dy)
      lastX.set p.x
      lastY.set p.y
    else if m == Mode.move then
      let dx := wx - (← lastX.get)
      let dy := wy - (← lastY.get)
      lastX.set wx
      lastY.set wy
      for s in (← sel.get) do
        shapes.modify_x s (· + dx)
        shapes.modify_y s (· + dy)
    else if m == Mode.marquee then
      let cx ← camX.get
      let cy ← camY.get
      let x0 := sx * z + cx
      let y0 := sy * z + cy
      mx.set (fmin x0 p.x)
      my.set (fmin y0 p.y)
      mw.set (fabs (p.x - x0))
      mh.set (fabs (p.y - y0))
      selectInRect (fmin sx wx) (fmin sy wy) (fmax sx wx) (fmax sy wy)
    else if m == Mode.create then
      let s ← active.get
      let kind ← shapes.get_kind s
      if kind == Kind.path then
        let dx := wx - sx
        let dy := wy - sy
        shapes.set_d s s!"M0 0L{dx} {dy}"
        shapes.set_ox s (fmin 0 dx)
        shapes.set_oy s (fmin 0 dy)
        shapes.set_w s (fabs dx)
        shapes.set_h s (fabs dy)
      else
        let w := fabs (wx - sx)
        let h := fabs (wy - sy)
        let (w, h) := if p.shift then (fmax w h, fmax w h) else (w, h)
        shapes.set_x s (if wx < sx then sx - w else sx)
        shapes.set_y s (if wy < sy then sy - h else sy)
        shapes.set_w s w
        shapes.set_h s h
        shapes.set_d s (kindPath kind w h)
    else if m == Mode.draw then
      let s ← active.get
      let px := wx - sx
      let py := wy - sy
      shapes.modify_d s (fun d => appendNum (appendNum (d ++ "L") px ++ " ") py)
      minX.modify (fmin · px)
      minY.modify (fmin · py)
      maxX.modify (fmax · px)
      maxY.modify (fmax · py)
      shapes.set_ox s (← minX.get)
      shapes.set_oy s (← minY.get)
      shapes.set_w s ((← maxX.get) - (← minX.get))
      shapes.set_h s ((← maxY.get) - (← minY.get))

  action up (p : Pointer) := do
    let m ← mode.get
    mode.set Mode.idle
    if m == Mode.marquee then
      marquee.set false
    else if m == Mode.create || m == Mode.draw then
      let s ← active.get
      if (← shapes.get_w s) < 2 && (← shapes.get_h s) < 2 && m == Mode.create then
        shapes.removeSlot s
        count.modify (· - 1)
      else if m == Mode.create then
        selectShape s
        tool.set Tool.select
    active.set SlotId.none
    let _ := p

  action wheel (w : Wheel) := do
    if w.ctrlOrMeta then
      let z ← zoom.get
      let f := fmax 0.5 (fmin 2 (1 - w.dy * 0.01))
      let nz := fmax 0.05 (fmin 8 (z * f))
      let k := nz / z
      camX.modify (fun c => w.x - (w.x - c) * k)
      camY.modify (fun c => w.y - (w.y - c) * k)
      zoom.set nz
    else
      camX.modify (· - w.dx)
      camY.modify (· - w.dy)

  action key (k : Key) := do
    let key := k.key
    if key == "Delete" || key == "Backspace" then deleteSelected
    else if key == "Escape" then clearSelection
    else if key == "a" && k.ctrlOrMeta then selectAll
    else if key == "]" then bringToFront
    else if key == "v" then tool.set Tool.select
    else if key == "h" then tool.set Tool.hand
    else if key == "d" then tool.set Tool.draw
    else if key == "r" then tool.set Tool.rect
    else if key == "o" then tool.set Tool.ellipse
    else if key == "l" then tool.set Tool.line
    else if key == "0" then
      zoom.set 1
      camX.set 0
      camY.set 0

  view {
    <main class="wb">
      <Toolbar on:clearAll={clearAll} on:addMany={addMany} />
      <svg class="canvas" id="canvas" ref={canvas} on:press={down} on:pointermove={move}
           on:pointerup={up} on:wheel={wheel}>
        <g id="camera" transform={s!"translate({camX} {camY}) scale({zoom})"}>
          <g class="shapes">
            <For each={shapes} as=(s, slot)>
              <ShapeView kind={s.kind} x={s.x} y={s.y} ox={s.ox} oy={s.oy} w={s.w} h={s.h}
                         d={s.d} stroke={s.stroke} fill={s.fill} selected={s.selected} />
            </For>
          </g>
        </g>
        <Show when={marquee}>
          <rect class="marquee" x={mx} y={my} width={mw} height={mh} />
        </Show>
      </svg>
      <StatusBar count={count} selected={selCount} />
    </main>
  }

end Examples.Whiteboard
