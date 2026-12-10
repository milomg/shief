import Shief.Compiler.Host
import Shief.Json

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

structure Header where
  name  : String
  value : String
  deriving Inhabited, BEq, HostRepr

structure Request where
  url         : String
  method      : String := "GET"
  body        : String := ""
  contentType : String := ""
  headers     : Array Header := #[]
  deriving Inhabited, HostRepr

def Request.get (url : String) : Request := { url }

def Request.post (url body : String) (contentType := "text/plain; charset=utf-8") : Request :=
  { url, method := "POST", body, contentType }

def Request.jsonPost (url : String) (payload : Json) : Request :=
  { url, method := "POST", body := payload.render, contentType := "application/json" }

def Request.withHeader (req : Request) (name value : String) : Request :=
  { req with headers := req.headers.push { name, value } }

def Request.withBearer (req : Request) (token : String) : Request :=
  req.withHeader "Authorization" ("Bearer " ++ token)

structure Response where
  -- status 0: request failed (`body` is the error message)
  status  : UInt32
  body    : String
  headers : Array Header := #[]
  deriving Inhabited, HostRepr

def Response.ok (r : Response) : Bool := r.status >= 200 && r.status < 300

def Response.header? (r : Response) (name : String) : Option String :=
  let target := name.toLower
  (r.headers.find? (fun h => h.name.toLower == target)).map (·.value)

def Response.json (r : Response) : Except String Json := Json.parse r.body

structure Location where
  pathname : String := "/"
  search   : String := ""
  hash     : String := ""
  deriving Inhabited, BEq, HostRepr

namespace Location

def segments (loc : Location) : Array String :=
  ((loc.pathname.splitOn "/").filter (!·.isEmpty)).toArray

def queryParam? (loc : Location) (key : String) : Option String :=
  let q := if loc.search.startsWith "?" then (loc.search.drop 1).toString else loc.search
  let pairs := q.splitOn "&"
  pairs.findSome? fun p =>
    match p.splitOn "=" with
    | [k, v] => if k == key then some v else none
    | [k] => if k == key then some "" else none
    | _ => none

end Location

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
/-- Each animation frame's timestamp (ms, the `performance.now()` clock). Without
`requestAnimationFrame` (Node) it never fires. -/
host_fn onFrame (tick : Callback Float) : Handle
/-- Once, at the next animation frame: `performance.now()` when its callbacks run. -/
host_fn nextFrame (done : Callback Float) : Handle
host_fn onKeyDown (cb : Callback Key) : Handle
host_fn onKeyUp (cb : Callback Key) : Handle
host_fn focus (el : NodeRef) : Unit
host_fn capturePointer (el : NodeRef) (pointerId : UInt32) : Unit
host_fn getLocation : Location
host_fn pushState (url : String) : Unit
host_fn replaceState (url : String) : Unit
host_fn onPopState (cb : Callback Location) : Handle
host_fn storageGet (key : String) : Option String
host_fn storageSet (key : String) (val : String) : Unit
host_fn storageRemove (key : String) : Unit

end Shief
