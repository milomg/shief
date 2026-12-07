/-
  Shief.Std — the standard DOM events and host functions.

  Nothing here is built into the compiler or the host: these are ordinary `shief_event` and
  `host_fn` declarations, implemented in `Shief/Std.js`. An app declares its own the same way
  (see `Examples/Whiteboard.lean`).

  Events (`on:<name>={handler}`; a handler may take the payload as its last parameter):

  | event | payload | DOM events |
  |---|---|---|
  | `click` | — | click |
  | `dblclick` | `Pointer` | dblclick |
  | `input`, `change` | `String` (the element's `value`) | input, change |
  | `check` | `Bool` (the element's `checked`) | change |
  | `keydown`, `keyup` | `Key` | keydown, keyup |
  | `submit` | — (default prevented) | submit |
  | `focus`, `blur` | — | focus, blur (not bubbling) |
  | `pointerdown`, `pointerup` | `Pointer` | pointerdown, pointerup / pointercancel |
  | `pointermove` | `Pointer` (one per frame) | pointermove |
  | `wheel` | `Wheel` (deltas summed per frame, default prevented) | wheel |

  Host functions (in actions and `mount`):

  - `fetch req done` / `after ms done` / `every ms tick`: resources (`Handle`s);
  - `onKeyDown cb` / `onKeyUp cb`: window key listeners (ignored while typing in a field);
  - `focus el`, `capturePointer el pointerId`.
-/
import Shief.Compiler.Host

namespace Shief

/-- Modifier bits in `Pointer.mods`, `Wheel.mods` and `Key.mods`. -/
def Mods.shift : UInt32 := 1
def Mods.ctrl  : UInt32 := 2
def Mods.alt   : UInt32 := 4
def Mods.meta  : UInt32 := 8

/-- Bits of `Pointer.buttons`. -/
def Buttons.primary   : UInt32 := 1
def Buttons.secondary : UInt32 := 2
def Buttons.middle    : UInt32 := 4

structure Pointer where
  /-- Position relative to the element that declares the handler. -/
  x       : Float
  y       : Float
  clientX : Float
  clientY : Float
  buttons : UInt32
  mods    : UInt32
  id      : UInt32
  deriving Inhabited, HostRepr

structure Wheel where
  x    : Float
  y    : Float
  /-- Deltas in pixels. -/
  dx   : Float
  dy   : Float
  mods : UInt32
  deriving Inhabited, HostRepr

structure Key where
  /-- `KeyboardEvent.key`, e.g. `"a"`, `"Delete"`, `"Escape"`. -/
  key  : String
  mods : UInt32
  deriving Inhabited, HostRepr

@[inline] def Pointer.shift (p : Pointer) : Bool := p.mods &&& Mods.shift != 0
@[inline] def Pointer.ctrlOrMeta (p : Pointer) : Bool := p.mods &&& (Mods.ctrl ||| Mods.meta) != 0
@[inline] def Wheel.ctrlOrMeta (w : Wheel) : Bool := w.mods &&& (Mods.ctrl ||| Mods.meta) != 0
@[inline] def Key.shift (k : Key) : Bool := k.mods &&& Mods.shift != 0
@[inline] def Key.ctrlOrMeta (k : Key) : Bool := k.mods &&& (Mods.ctrl ||| Mods.meta) != 0

structure Request where
  url         : String
  method      : String := "GET"
  body        : String := ""
  /-- `Content-Type` header; empty sends none. -/
  contentType : String := ""
  deriving Inhabited, HostRepr

def Request.get (url : String) : Request := { url }

def Request.post (url body : String) (contentType := "text/plain; charset=utf-8") : Request :=
  { url, method := "POST", body, contentType }

structure Response where
  /-- HTTP status, or 0 when the request failed (then `body` holds the error message). -/
  status : UInt32
  body   : String
  deriving Inhabited, HostRepr

def Response.ok (r : Response) : Bool := r.status >= 200 && r.status < 300

namespace On

shief_event click : Unit on "click"
shief_event dblclick : Pointer := pointer on "dblclick"
shief_event input : String := value on "input"
shief_event change : String := value on "change"
shief_event check : Bool := checked on "change"
shief_event keydown : Key := key on "keydown"
shief_event keyup : Key := key on "keyup"
shief_event submit : Unit := preventDefault on "submit"
shief_event focus : Unit on "focus" with bubbles := false
shief_event blur : Unit on "blur" with bubbles := false
shief_event pointerdown : Pointer := pointer on "pointerdown"
shief_event pointermove : Pointer := pointer on "pointermove" with passive := true, coalesce := latest
shief_event pointerup : Pointer := pointer on "pointerup" "pointercancel"
shief_event wheel : Wheel := wheel on "wheel" with coalesce := sumWheel

end On

/-- Starts an HTTP request; `done` receives the `Response`. -/
host_fn fetch (req : Request) (done : Callback Response) : Handle
/-- Runs `done` once after `ms` milliseconds. -/
host_fn after (ms : UInt32) (done : Callback Unit) : Handle
/-- Runs `tick` every `ms` milliseconds until cancelled. -/
host_fn every (ms : UInt32) (tick : Callback Unit) : Handle
/-- Window `keydown`s (not while the user is typing in a text field). -/
host_fn onKeyDown (cb : Callback Key) : Handle
/-- Window `keyup`s (not while the user is typing in a text field). -/
host_fn onKeyUp (cb : Callback Key) : Handle
host_fn focus (el : NodeRef) : Unit
/-- Sends the pointer's later events to `el` (call it from a `pointerdown` handler). -/
host_fn capturePointer (el : NodeRef) (pointerId : UInt32) : Unit

end Shief
