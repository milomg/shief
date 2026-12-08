/-
  Shief.Std — the standard DOM events (`on:<name>={handler}`, payload as last handler parameter)
  and host functions. Ordinary `shief_event`/`host_fn` declarations implemented in `Shief/Std.js`;
  an app declares its own the same way (see `Examples/Whiteboard.lean`).
  Events: click, dblclick, input/change (`String`), check (`Bool`), keydown/keyup (`Key`), submit,
  focus/blur, pointerdown/move/up (`Pointer`, move once per frame), wheel (`Wheel`, summed per frame).
-/
import Shief.Compiler.Host

namespace Shief

def Mods.shift : UInt32 := 1
def Mods.ctrl  : UInt32 := 2
def Mods.alt   : UInt32 := 4
def Mods.meta  : UInt32 := 8

def Buttons.primary   : UInt32 := 1
def Buttons.secondary : UInt32 := 2
def Buttons.middle    : UInt32 := 4

structure Pointer where
  -- x, y: relative to the element declaring the handler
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
  dx   : Float
  dy   : Float
  mods : UInt32
  deriving Inhabited, HostRepr

structure Key where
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
  contentType : String := ""
  deriving Inhabited, HostRepr

def Request.get (url : String) : Request := { url }

def Request.post (url body : String) (contentType := "text/plain; charset=utf-8") : Request :=
  { url, method := "POST", body, contentType }

structure Response where
  -- status 0: request failed (`body` is the error message)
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

host_fn fetch (req : Request) (done : Callback Response) : Handle
host_fn after (ms : UInt32) (done : Callback Unit) : Handle
host_fn every (ms : UInt32) (tick : Callback Unit) : Handle
host_fn onKeyDown (cb : Callback Key) : Handle
host_fn onKeyUp (cb : Callback Key) : Handle
host_fn focus (el : NodeRef) : Unit
host_fn capturePointer (el : NodeRef) (pointerId : UInt32) : Unit

end Shief
