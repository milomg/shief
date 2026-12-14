import Shief.App
import Shief.Http

/-! Host calls for apps: HTTP, storage, history, timers, frames, keys and elements; and what the standard
directives, readers and calls report. The host side is `web/shief-std.js`. What a call reports arrives
as an event on the instance that made it, its values in `Ev.detail`, so the same accessors serve events and
calls (`Ev.size` for `use:measure` and `measure`); the rest read the host's `reads` by name (`ev.files`). A call names an element by a CSS selector scoped to the calling component
(or the app); a directive (`use:focus`, `use:measure`) acts on its own element. -/

namespace Shief

structure Size where
  w : Float
  h : Float
  deriving Inhabited, BEq

/-- What `use:measure` sends with its `size` event, and what `measure` reports. -/
def Ev.size (e : Ev) : Size := let d := e.detail; ⟨Arg.numAt d 0, Arg.numAt d 1⟩

/-- A file from a drop or a file input (`ev.files`), kept by the host until `readText` reads it. -/
structure FileInfo where
  handle : UInt32
  name   : String
  type   : String
  size   : Float
  deriving Inhabited, BEq

/-- A drop's or a file input's files (reader `files`). -/
def Ev.files (e : Ev) : Array FileInfo := Id.run do
  let d := e.read "files"
  let mut out := #[]
  for i in [0:d.size / 4] do
    out := out.push { handle := (Arg.numAt d (4 * i)).toUInt32, name := Arg.strAt d (4 * i + 1),
                      type := Arg.strAt d (4 * i + 2), size := Arg.numAt d (4 * i + 3) }
  return out

/-- The element's scroll offsets, content size and visible size (reader `scroll`). -/
structure Scroll where
  top        : Float
  left       : Float
  width      : Float
  height     : Float
  viewWidth  : Float
  viewHeight : Float
  deriving Inhabited, BEq

def Ev.scroll (e : Ev) : Scroll :=
  let d := e.read "scroll"
  ⟨Arg.numAt d 0, Arg.numAt d 1, Arg.numAt d 2, Arg.numAt d 3, Arg.numAt d 4, Arg.numAt d 5⟩

/-- A paste's or a drop's plain text (reader `text`). -/
def Ev.text (e : Ev) : String := e.readStr "text"

/-- The target field's selection, start and end (reader `selection`). -/
def Ev.selection (e : Ev) : UInt32 × UInt32 :=
  let d := e.read "selection"
  ((Arg.numAt d 0).toUInt32, (Arg.numAt d 1).toUInt32)

/-- One click, input or change: when the app's listeners started and finished with it, and what it cost. -/
structure Interaction where
  type    : String
  target  : String
  start   : Float
  done    : Float
  flushes : UInt32
  ops     : UInt32
  deriving Inhabited

def Ev.interaction (e : Ev) : Interaction :=
  let d := e.detail
  ⟨Arg.strAt d 0, Arg.strAt d 1, Arg.numAt d 2, Arg.numAt d 3, (Arg.numAt d 4).toUInt32, (Arg.numAt d 5).toUInt32⟩

/-- A request as arguments: url, method, body, content type, then each header's name and value. -/
def Request.args (r : Request) : Array Arg :=
  r.headers.foldl (fun a h => a.push h.name |>.push h.value) #[r.url, r.method, r.body, r.contentType]

/-- What `fetch` reports: status, body, header count, then each header's name and value. -/
def Ev.response (e : Ev) : Response := Id.run do
  let d := e.detail
  let mut headers := #[]
  for i in [0:(Arg.numAt d 2).toUInt32.toNat] do
    headers := headers.push { name := Arg.strAt d (3 + 2 * i), value := Arg.strAt d (4 + 2 * i) }
  return { status := (Arg.numAt d 0).toUInt32, body := Arg.strAt d 1, headers }

def Ev.location (e : Ev) : Location := let d := e.detail; { pathname := Arg.strAt d 0, search := Arg.strAt d 1, hash := Arg.strAt d 2 }

/-- What `storageGet` reports: the stored string, if there is one. -/
def Ev.stored (e : Ev) : Option String := match e.detail[0]? with | some (Arg.str s) => some s | _ => none

/-- What `onFrame` and `nextFrame` report: the frame's time. -/
def Ev.time (e : Ev) : Float := e.num 0

section
variable {μ : Type}

/-- Sends `req`; `k` gets the response (status 0 if it failed). Kept running under a key, a new key aborts it. -/
def fetch (req : Request) (k : Response → μ) : Call μ := { fn := "fetch", args := req.args, reply := some fun e => some (k e.response) }

def storageGet (key : String) (k : Option String → μ) : Call μ :=
  { fn := "storageGet", args := #[key], reply := some fun e => some (k e.stored) }

def storageSet (key value : String) : Call μ := { fn := "storageSet", args := #[key, value] }

def pushState (url : String) : Call μ := { fn := "pushState", args := #[url] }

def getLocation (k : Location → μ) : Call μ := { fn := "getLocation", reply := some fun e => some (k e.location) }

/-- Every time the user goes back or forward: `k` gets the new location. -/
def onPopState (k : Location → μ) : Call μ := { fn := "onPopState", reply := some fun e => some (k e.location) }

/-- Sends the instance `m` once the event at hand is done with: how an `on!` arm changes state. -/
def send (m : μ) : Call μ := { fn := "send", reply := some fun _ => some m }

def after (ms : UInt32) (m : μ) : Call μ := { fn := "after", args := #[.num ms.toFloat], reply := some fun _ => some m }
def every (ms : UInt32) (m : μ) : Call μ := { fn := "every", args := #[.num ms.toFloat], reply := some fun _ => some m }

/-- Every animation frame, with its time. -/
def onFrame (k : Float → μ) : Call μ := { fn := "onFrame", reply := some fun e => some (k e.time) }
def nextFrame (k : Float → μ) : Call μ := { fn := "nextFrame", reply := some fun e => some (k e.time) }

/-- Keys pressed on the page, except while typing in a field: `k` gets the `keydown` event (`ev.key`,
`ev.mods`). -/
def onKeyDown (k : Ev → μ) : Call μ := { fn := "onKeyDown", reply := some fun e => some (k e) }

def onInteraction (k : Interaction → μ) : Call μ :=
  { fn := "onInteraction", reply := some fun e => some (k e.interaction) }

def focus (sel : String) : Call μ := { fn := "focus", args := #[sel] }
def measure (sel : String) (k : Size → μ) : Call μ :=
  { fn := "measure", args := #[sel], reply := some fun e => some (k e.size) }
/-- Reads file `f` as text. -/
def readText (f : FileInfo) (k : String → μ) : Call μ :=
  { fn := "readText", args := #[.num f.handle.toFloat], reply := some fun e => some (k (e.str 0)) }

/-- Keeps sending pointer `id`'s events to the element until it is released. -/
def capturePointer (sel : String) (id : UInt32) : Call μ := { fn := "capturePointer", args := #[sel, .num id.toFloat] }

end

end Shief
