import Shief.Perf

/-! A whiteboard: SVG shapes drawn, selected, moved and zoomed with the pointer, wheel and keys. Shapes
are keyed rows; the canvas's handlers learn which shape was pressed from its `data-id`. -/

namespace Examples.Whiteboard
open Shief

namespace Kind
def rect : UInt32 := 0
def ellipse : UInt32 := 1
def path : UInt32 := 2
end Kind

namespace Tool
def select : UInt32 := 0
def hand : UInt32 := 1
def draw : UInt32 := 2
def rect : UInt32 := 3
def ellipse : UInt32 := 4
def line : UInt32 := 5
end Tool

inductive Mode where
  | idle | move | marquee | create | draw | pan
  deriving BEq, Inhabited

structure Shape where
  id       : UInt32
  kind     : UInt32
  x        : Float
  y        : Float
  ox       : Float := 0
  oy       : Float := 0
  w        : Float := 0
  h        : Float := 0
  d        : String
  stroke   : String
  fill     : String
  selected : Bool := false
  deriving BEq, Inhabited

def rectPath (w h : Float) : String := s!"M0 0H{w}V{h}H0Z"

def ellipsePath (w h : Float) : String :=
  let rx := w / 2
  let ry := h / 2
  s!"M0 {ry}A{rx} {ry} 0 1 0 {w} {ry}A{rx} {ry} 0 1 0 0 {ry}Z"

def kindPath (kind : UInt32) (w h : Float) : String :=
  if kind == Kind.ellipse then ellipsePath w h else rectPath w h

def fillFor (stroke : String) : String :=
  if stroke == "#e03131" then "#ffe3e3"
  else if stroke == "#1971c2" then "#d0ebff"
  else if stroke == "#2f9e44" then "#d3f9d8"
  else if stroke == "#f08c00" then "#fff3bf"
  else "#f1f3f5"

def palette : Array String := #["#1d1d1d", "#e03131", "#1971c2", "#2f9e44", "#f08c00"]

def tools : Array (UInt32 × String × String) := #[
  (0, "Select", "Select and move (V)"), (1, "Hand", "Pan (H, or hold the middle button)"), (2, "Draw", "Freehand (D)"),
  (3, "Rect", "Rectangle (R)"), (4, "Ellipse", "Ellipse (O)"), (5, "Line", "Line (L)")]

@[inline] def fmin (a b : Float) : Float := if a < b then a else b
@[inline] def fmax (a b : Float) : Float := if a > b then a else b
@[inline] def fabs (a : Float) : Float := if a < 0 then -a else a

@[inline] def nextRand (seed : UInt32) : UInt32 :=
  let x := seed ^^^ (seed <<< 13)
  let x := x ^^^ (x >>> 17)
  x ^^^ (x <<< 5)

def randomShape (seed i id : UInt32) : Shape :=
  let r1 := nextRand (seed + i * 2654435761 + 1)
  let r2 := nextRand r1
  let r3 := nextRand r2
  let r4 := nextRand r3
  let kind := if r1 % 2 == 0 then Kind.rect else Kind.ellipse
  let w := (20 + r2 % 120).toFloat
  let h := (20 + r3 % 90).toFloat
  let stroke := palette[(r4 % palette.size.toUInt32).toNat]!
  { id, kind, x := (r3 % 6000).toFloat - 1000, y := (r4 % 4000).toFloat - 800, w, h
    d := kindPath kind w h, stroke, fill := fillFor stroke }

structure Model where
  camX    : Float := 0
  camY    : Float := 0
  zoom    : Float := 1
  tool    : UInt32 := 0
  ink     : String := "#1d1d1d"
  shapes  : Array Shape := #[]
  nextId  : UInt32 := 1
  seed    : UInt32 := 2463534242
  marquee : Bool := false
  mx      : Float := 0
  my      : Float := 0
  mw      : Float := 0
  mh      : Float := 0
  -- The gesture under way
  mode    : Mode := .idle
  active  : UInt32 := 0
  startX  : Float := 0
  startY  : Float := 0
  lastX   : Float := 0
  lastY   : Float := 0
  minX    : Float := 0
  minY    : Float := 0
  maxX    : Float := 0
  maxY    : Float := 0
  deriving Inhabited

inductive Msg where
  | tool (t : UInt32) | ink (c : String) | addMany (n : UInt32) | clearAll
  | down (hit : Option UInt32) (e : Ev) | move (e : Ev) | up | wheel (e : Ev) | key (e : Ev)

/-- The shape pressed, from its `data-id`. -/
def hit (e : Ev) : Option UInt32 := e.dataId.toNat?.map Nat.toUInt32

def Model.selCount (s : Model) : UInt32 := (s.shapes.filter (·.selected)).size.toUInt32

/-- Changes the shapes `p` holds. -/
@[inline] def Model.mapShapes (s : Model) (p : Shape → Bool) (f : Shape → Shape) : Model :=
  { s with shapes := s.shapes.map fun sh => if p sh then f sh else sh }

def Model.clearSelection (s : Model) : Model := s.mapShapes (·.selected) ({ · with selected := false })

def Model.select (s : Model) (id : UInt32) (on : Bool) : Model := s.mapShapes (·.id == id) ({ · with selected := on })

def Model.selectInRect (s : Model) (x0 y0 x1 y1 : Float) : Model :=
  { s with shapes := s.shapes.map fun sh =>
      let x := sh.x + sh.ox
      let y := sh.y + sh.oy
      let inside := x < x1 && x + sh.w > x0 && y < y1 && y + sh.h > y0
      if inside != sh.selected then { sh with selected := inside } else sh }

def down (hit : Option UInt32) (e : Ev) (s : Model) : Model :=
  let wx := (e.x - s.camX) / s.zoom
  let wy := (e.y - s.camY) / s.zoom
  let s := { s with startX := wx, startY := wy, lastX := wx, lastY := wy }
  if e.buttons &&& 4 != 0 || s.tool == Tool.hand then { s with mode := .pan, lastX := e.x, lastY := e.y }
  else if s.tool == Tool.select then
    match hit with
    | some id =>
      let selected := (s.shapes.find? (·.id == id)).any (·.selected)
      let s := if e.shift then s.select id !selected else if selected then s else (s.clearSelection.select id true)
      { s with mode := .move }
    | none =>
      let s := if e.shift then s else s.clearSelection
      { s with mode := .marquee, marquee := true, mx := e.x, my := e.y, mw := 0, mh := 0 }
  else
    let s := s.clearSelection
    let t := s.tool
    let kind := if t == Tool.ellipse then Kind.ellipse else if t == Tool.rect then Kind.rect else Kind.path
    let sh : Shape := { id := s.nextId, kind, x := wx, y := wy, d := if t == Tool.draw then "M0 0" else ""
                        stroke := s.ink, fill := if kind == Kind.path then "none" else fillFor s.ink }
    { s with shapes := s.shapes.push sh, active := s.nextId, nextId := s.nextId + 1, minX := 0, minY := 0, maxX := 0, maxY := 0
             mode := if t == Tool.draw then .draw else .create }

def move (e : Ev) (s : Model) : Model :=
  let wx := (e.x - s.camX) / s.zoom
  let wy := (e.y - s.camY) / s.zoom
  let (sx, sy) := (s.startX, s.startY)
  match s.mode with
  | .idle => s
  | .pan => { s with camX := s.camX + (e.x - s.lastX), camY := s.camY + (e.y - s.lastY), lastX := e.x, lastY := e.y }
  | .move =>
    let (dx, dy) := (wx - s.lastX, wy - s.lastY)
    { s.mapShapes (·.selected) (fun sh => { sh with x := sh.x + dx, y := sh.y + dy }) with lastX := wx, lastY := wy }
  | .marquee =>
    let x0 := sx * s.zoom + s.camX
    let y0 := sy * s.zoom + s.camY
    { s with mx := fmin x0 e.x, my := fmin y0 e.y, mw := fabs (e.x - x0), mh := fabs (e.y - y0) }
      |>.selectInRect (fmin sx wx) (fmin sy wy) (fmax sx wx) (fmax sy wy)
  | .create => s.mapShapes (·.id == s.active) fun sh =>
    if sh.kind == Kind.path then
      let (dx, dy) := (wx - sx, wy - sy)
      { sh with d := s!"M0 0L{dx} {dy}", ox := fmin 0 dx, oy := fmin 0 dy, w := fabs dx, h := fabs dy }
    else
      let w := fabs (wx - sx)
      let h := fabs (wy - sy)
      let (w, h) := if e.shift then (fmax w h, fmax w h) else (w, h)
      { sh with x := if wx < sx then sx - w else sx, y := if wy < sy then sy - h else sy, w, h, d := kindPath sh.kind w h }
  | .draw =>
    let (px, py) := (wx - sx, wy - sy)
    let s := { s with minX := fmin s.minX px, minY := fmin s.minY py, maxX := fmax s.maxX px, maxY := fmax s.maxY py }
    s.mapShapes (·.id == s.active) fun sh =>
      { sh with d := sh.d ++ s!"L{px} {py}", ox := s.minX, oy := s.minY
                w := s.maxX - s.minX, h := s.maxY - s.minY }

/-- Ends the gesture: a new shape too small to see is dropped; one big enough is selected. -/
def up (s : Model) : Model :=
  let (m, id) := (s.mode, s.active)
  let s := { s with mode := .idle, active := 0 }
  if m == .marquee then { s with marquee := false }
  else if m == .create then
    match s.shapes.find? (·.id == id) with
    | some sh => if sh.w < 2 && sh.h < 2 then { s with shapes := s.shapes.filter (·.id != id) }
      else { s.select id true with tool := Tool.select }
    | none => s
  else s

def wheel (e : Ev) (s : Model) : Model :=
  if e.ctrlOrMeta then
    let f := fmax 0.5 (fmin 2 (1 - e.dy * 0.01))
    let nz := fmax 0.05 (fmin 8 (s.zoom * f))
    let k := nz / s.zoom
    { s with camX := e.x - (e.x - s.camX) * k, camY := e.y - (e.y - s.camY) * k, zoom := nz }
  else { s with camX := s.camX - e.dx, camY := s.camY - e.dy }

def key (k : Ev) (s : Model) : Model :=
  match k.key with
  | "Delete" | "Backspace" => { s with shapes := s.shapes.filter (!·.selected) }
  | "Escape" => s.clearSelection
  | "a" => if k.ctrlOrMeta then s.mapShapes (!·.selected) ({ · with selected := true }) else s
  | "]" => { s with shapes := s.shapes.filter (!·.selected) ++ s.shapes.filter (·.selected) }
  | "v" => { s with tool := Tool.select }
  | "h" => { s with tool := Tool.hand }
  | "d" => { s with tool := Tool.draw }
  | "r" => { s with tool := Tool.rect }
  | "o" => { s with tool := Tool.ellipse }
  | "l" => { s with tool := Tool.line }
  | "0" => { s with zoom := 1, camX := 0, camY := 0 }
  | _ => s

def update : Msg → Model → Model
  | .tool t, s => { s with tool := t }
  | .ink c, s => { s with ink := c }
  | .addMany n, s =>
    let shapes := (List.range n.toNat).foldl (fun acc i => acc.push (randomShape s.seed i.toUInt32 (s.nextId + i.toUInt32))) s.shapes
    { s with shapes, nextId := s.nextId + n, seed := nextRand (s.seed + n) }
  | .clearAll, s => { s with shapes := #[] }
  | .down hit e, s => down hit e s
  | .move e, s => move e s
  | .up, s => up s
  | .wheel e, s => wheel e s
  | .key k, s => key k s

def css : String := "
.wb { height: 100%; display: grid; grid-template-rows: auto 1fr auto; }
.canvas { width: 100%; height: 100%; display: block; touch-action: none; cursor: crosshair;
background-color: #f8f9fa;
background-image: radial-gradient(#dee2e6 1px, transparent 1px); background-size: 20px 20px; }
.marquee { fill: rgba(28, 126, 214, .08); stroke: #1c7ed6; stroke-width: 1; pointer-events: none; }
.shape { cursor: move; }
.shape .body { stroke-width: 2; stroke-linecap: round; stroke-linejoin: round; vector-effect: non-scaling-stroke; }
.shape .sel { fill: none; stroke: #1c7ed6; stroke-width: 1; stroke-dasharray: 4 3;
vector-effect: non-scaling-stroke; pointer-events: none; }
.toolbar { display: flex; flex-wrap: wrap; align-items: center; gap: 4px; padding: 6px 10px; background: #fff;
border-bottom: 1px solid #e5e7eb; user-select: none; }
.toolbar button { font: inherit; height: 28px; padding: 0 10px; border: 1px solid transparent;
border-radius: 6px; background: transparent; cursor: pointer; }
.toolbar button:hover { background: #f1f3f5; }
.tool.active { background: #e7f5ff; border-color: #74c0fc; color: #1864ab; }
.swatch { flex: none; width: 22px; height: 22px; padding: 0 !important; border-radius: 50% !important;
border: 2px solid #fff !important; box-shadow: 0 0 0 1px #ced4da; }
.swatch.active { box-shadow: 0 0 0 2px #1c7ed6; }
.sep { width: 1px; height: 20px; margin: 0 6px; background: #e5e7eb; }
.nav { margin-left: auto; color: #868e96; }
.nav a { color: inherit; }
.status { padding: 4px 10px; background: #fff; border-top: 1px solid #e5e7eb;
color: #495057; font-variant-numeric: tabular-nums; }"

def view : View Model Msg := html! s =>
  <main class="wb">
    <nav class="toolbar">
      <For each={tools} key={t.1} as=t>
        <button type="button" class="tool" class:active={t.1 == s.tool} title={t.2.2} on:click={.tool t.1}>{t.2.1}</button>
      </For>
      <span class="sep"></span>
      <For each={palette} key={c} as=c>
        <button type="button" class="swatch" class:active={c == s.ink} style:background={c} on:click={.ink c}></button>
      </For>
      <span class="sep"></span>
      <button type="button" id="add1k" on:click={.addMany 1000}>"+1,000"</button>
      <button type="button" id="add5k" on:click={.addMany 5000}>"+5,000"</button>
      <button type="button" id="clear" on:click={.clearAll}>"Clear"</button>
      <span class="nav">
        <a href="./index.html">"Benchmark"</a>" · "<a href="./dashboard.html">"Dashboard"</a>
      </span>
    </nav>
    <svg class="canvas" id="canvas" on:pointerdown={.down (hit ev) ev} on:pointermove={.move ev}
         on:pointerup={.up} on:wheel.prevent={.wheel ev}>
      <g id="camera" transform={s!"translate({s.camX} {s.camY}) scale({s.zoom})"}>
        <g class="shapes">
          <For each={s.shapes} key={sh.id} as=sh>
            <g class="shape" class:selected={sh.selected} data-id={sh.id} transform={s!"translate({sh.x} {sh.y})"}>
              <path class="body" d={sh.d} stroke={sh.stroke} fill={sh.fill} />
              <rect class="sel" x={sh.ox - 4} y={sh.oy - 4} width={sh.w + 8} height={sh.h + 8}
                display={if sh.selected then none else some "none"} />
            </g>
          </For>
        </g>
      </g>
      <Show when={s.marquee}>
        <rect class="marquee" x={s.mx} y={s.my} width={s.mw} height={s.mh} />
      </Show>
    </svg>
    <footer class="status">
      <span id="count">{s.shapes.size.toUInt32}</span>" shapes · "
      <span id="selcount">{s.selCount}</span>" selected · "
      <span id="zoom">{(s.zoom * 100 + 0.5).toUInt32}</span>"%"
    </footer>
    <Mount component={Perf.bar}/>
  </main>

initialize App.run {
  init := fun _ => {}, update, view
  on := on! _ =>
    | msg (.down _ e) => capturePointer "#canvas" e.pointer
    | while true      => onKeyDown .key
  : App Model Msg } (css := css ++ Perf.css)

end Examples.Whiteboard
