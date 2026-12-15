import Lean.Elab.Eval
import Lean.Widget.UserWidget
import Std.Sync.Mutex
import Shief.App

namespace Shief.Studio
open Lean Elab Command Term Meta Server Widget

@[extern "shief_studio_take"] opaque take : BaseIO ByteArray
@[extern "shief_studio_set_reads"] opaque setReads (blob : @& ByteArray) : BaseIO Unit
@[extern "shief_studio_begin"] opaque beginEvent (route : @& ByteArray) (tag : UInt32) : BaseIO Ev
@[extern "shief_studio_end"] opaque endEvent : BaseIO Unit

structure State where
  apps : Std.HashMap Nat (BaseIO Unit) := {}
  runs : Std.HashMap Nat (Ev → Bool → BaseIO Unit) := {}
  next : Nat := 0

instance : Nonempty State := ⟨{}⟩

initialize state : Std.Mutex State ← Std.Mutex.new {}

private def keep : Nat := 64

class Start (α : Type) where
  start : α → BaseIO Unit

instance {σ μ : Type} : Start (App σ μ) := ⟨(App.run ·)⟩
instance : Start (BaseIO Unit) := ⟨id⟩

def ofView {σ μ : Type} (view : View σ μ) (s : σ) : App σ μ :=
  { init := s, update := fun _ s => s, view }

def register {α : Type} [Start α] (app : α) : BaseIO Nat := state.atomically do
  let id := (← get).next
  modify fun st => { st with
    next := id + 1
    apps := (st.apps.insert id (Start.start app)).filter fun k _ => k + keep > id }
  return id

def openRun (id : Nat) : IO (Nat × ByteArray) := state.atomically do
  let some start := (← get).apps[id]? | throw <| IO.userError "this preview is out of date"
  discard take
  start
  (← onInit.get) ⟨0⟩
  let h ← onEvent.get
  let ops ← take
  let run := (← get).next
  modify fun st => { st with
    next := run + 1
    runs := (st.runs.insert run h).filter fun k _ => k + keep > run }
  return (run, ops)

def dispatch (run : Nat) (route : ByteArray) (tag : UInt32) (reads : ByteArray) : IO ByteArray :=
  state.atomically do
    let some h := (← get).runs[run]? | throw <| IO.userError "this preview has stopped"
    discard take
    setReads reads
    h (← beginEvent route tag) false
    endEvent
    take

def toBase64 (b : ByteArray) : String := Id.run do
  let cs := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray
  let byte (i : Nat) : UInt32 := if h : i < b.size then b[i].toUInt32 else 0
  let mut out := ""
  for i in [0:b.size:3] do
    let v := (byte i <<< 16) ||| (byte (i + 1) <<< 8) ||| byte (i + 2)
    for k in [0:4] do
      out := out.push (if i + k ≤ b.size then cs[((v >>> (18 - 6 * k.toUInt32)) &&& 63).toNat]! else '=')
  return out

def bytes (xs : Array Nat) : ByteArray := ⟨xs.map (·.toUInt8)⟩

structure OpenParams where
  id : Nat
  deriving FromJson, ToJson

structure Opened where
  run : Nat
  ops : String
  deriving FromJson, ToJson

structure EventParams where
  run   : Nat
  route : Array Nat
  tag   : Nat
  reads : Array Nat
  deriving FromJson, ToJson

@[server_rpc_method]
def openPreview (p : OpenParams) : RequestM (RequestTask Opened) := RequestM.asTask do
  let (run, ops) ← openRun p.id
  return { run, ops := toBase64 ops }

@[server_rpc_method]
def dispatchPreview (p : EventParams) : RequestM (RequestTask String) := RequestM.asTask do
  return toBase64 (← dispatch p.run (bytes p.route) p.tag.toUInt32 (bytes p.reads))

private def exportsOf (src : String) : Array String :=
  (src.splitOn "\n").foldl (init := #[]) fun acc line =>
    match ["export const ", "export async function ", "export function "].find? fun p => line.startsWith p with
    | some p => acc.push <| String.ofList <| (line.toList.drop p.length).takeWhile fun c => c.isAlphanum || c == '_'
    | none => acc

private def unexport (src : String) : String :=
  ((src.replace "export const " "const ").replace "export async function " "async function ").replace
    "export function " "function "

def bundle (studio std host : String) : String :=
  studio ++ "\nconst shiefStd = (() => {\n" ++ unexport std ++ "\nreturn { " ++ ", ".intercalate (exportsOf std).toList ++
    " };\n})();\n" ++ (unexport host).replace "import * as std from \"./shief-std.js\";" "const std = shiefStd;"

@[widget_module]
def widget : Widget.Module where
  javascript := bundle (include_str "../web/shief-studio.js") (include_str "../web/shief-std.js")
    (include_str "../web/shief-host.js")

syntax (name := previewCmd) "#preview " term (" at " term)? : command

private unsafe def registerUnsafe (t : Term) : TermElabM Nat := do
  let type := mkApp (mkConst ``BaseIO) (mkConst ``Nat)
  let e ← elabTermEnsuringType t type
  synthesizeSyntheticMVars (postpone := .yes)
  for m in ← getMVars (← instantiateMVars e) do
    if (← instantiateMVars (← m.getType)).isType && !(← m.isAssigned) then m.assign (mkConst ``Unit)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar then throwError "#preview: could not infer the type of {e}"
  let io ← evalExpr (BaseIO Nat) type e
  io

@[implemented_by registerUnsafe] private opaque registerTerm (t : Term) : TermElabM Nat

@[command_elab previewCmd]
def elabPreview : CommandElab := fun stx => do
  let app ← match stx with
    | `(#preview $v:term at $s:term) => `(Shief.Studio.ofView $v $s)
    | `(#preview $a:term) => pure a
    | _ => throwUnsupportedSyntax
  let id ← liftTermElabM <| registerTerm (← `(Shief.Studio.register $app))
  try discard <| openRun id catch e => throwError m!"#preview: the app failed to mount: {e.toMessageData}"
  liftCoreM <| savePanelWidgetInfo widget.javascriptHash (return Json.mkObj [("id", toJson id)]) stx

end Shief.Studio
