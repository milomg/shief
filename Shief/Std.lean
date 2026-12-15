import Shief.Effect
import Shief.Http

namespace Shief

structure Size where
  w : Float
  h : Float
  deriving Inhabited, BEq

def Ev.size (e : Ev) : Size := let d := e.detail; ⟨Arg.numAt d 0, Arg.numAt d 1⟩

structure FileInfo where
  handle : UInt32
  name   : String
  type   : String
  size   : Float
  deriving Inhabited, BEq

def Ev.files (e : Ev) : Array FileInfo := Id.run do
  let d := e.read "files"
  let mut out := #[]
  for i in [0:d.size / 4] do
    out := out.push { handle := (Arg.numAt d (4 * i)).toUInt32, name := Arg.strAt d (4 * i + 1),
                      type := Arg.strAt d (4 * i + 2), size := Arg.numAt d (4 * i + 3) }
  return out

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

def Ev.text (e : Ev) : String := e.readStr "text"

def Ev.selection (e : Ev) : UInt32 × UInt32 :=
  let d := e.read "selection"
  ((Arg.numAt d 0).toUInt32, (Arg.numAt d 1).toUInt32)

def Request.args (r : Request) : Array Arg :=
  r.headers.foldl (fun a h => a.push h.name |>.push h.value) #[r.url, r.method, r.body, r.contentType]

def Ev.response (e : Ev) : Response := Id.run do
  let d := e.detail
  let mut headers := #[]
  for i in [0:(Arg.numAt d 2).toUInt32.toNat] do
    headers := headers.push { name := Arg.strAt d (3 + 2 * i), value := Arg.strAt d (4 + 2 * i) }
  return { status := (Arg.numAt d 0).toUInt32, body := Arg.strAt d 1, headers }

def Ev.location (e : Ev) : Location := let d := e.detail; { pathname := Arg.strAt d 0, search := Arg.strAt d 1, hash := Arg.strAt d 2 }

def Ev.stored (e : Ev) : Option String := match e.detail[0]? with | some (Arg.str s) => some s | _ => none

def Ev.time (e : Ev) : Float := e.num 0

section
variable {μ : Type}

def fetch (req : Request) (k : Response → μ) : Call μ := { fn := "fetch", args := req.args, reply := some fun e => some (k e.response) }

def storageGet (key : String) (k : Option String → μ) : Call μ :=
  { fn := "storageGet", args := #[key], reply := some fun e => some (k e.stored) }

def storageSet (key value : String) : Call μ := { fn := "storageSet", args := #[key, value] }

def pushState (url : String) : Call μ := { fn := "pushState", args := #[url] }

def getLocation (k : Location → μ) : Call μ := { fn := "getLocation", reply := some fun e => some (k e.location) }

def onPopState (k : Location → μ) : Call μ := { fn := "onPopState", reply := some fun e => some (k e.location) }

def send (m : μ) : Call μ := { fn := "send", reply := some fun _ => some m }

def after (ms : UInt32) (m : μ) : Call μ := { fn := "after", args := #[.num ms.toFloat], reply := some fun _ => some m }
def every (ms : UInt32) (m : μ) : Call μ := { fn := "every", args := #[.num ms.toFloat], reply := some fun _ => some m }

def onFrame (k : Float → μ) : Call μ := { fn := "onFrame", reply := some fun e => some (k e.time) }
def nextFrame (k : Float → μ) : Call μ := { fn := "nextFrame", reply := some fun e => some (k e.time) }

def onKeyDown (k : Ev → μ) : Call μ := { fn := "onKeyDown", reply := some fun e => some (k e) }

def focus (sel : String) : Call μ := { fn := "focus", args := #[sel] }
def measure (sel : String) (k : Size → μ) : Call μ :=
  { fn := "measure", args := #[sel], reply := some fun e => some (k e.size) }
def readText (f : FileInfo) (k : String → μ) : Call μ :=
  { fn := "readText", args := #[.num f.handle.toFloat], reply := some fun e => some (k (e.str 0)) }

def capturePointer (sel : String) (id : UInt32) : Call μ := { fn := "capturePointer", args := #[sel, .num id.toFloat] }

end

end Shief

