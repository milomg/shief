/-
  Shief.Compiler.Host — declaring JS functions and DOM events from Lean.

    host_fn focus (el : NodeRef) : Unit                       -- buffered call
    host_fn fetch (req : Request) (done : Callback Response) : Handle   -- resource
    host_fn measure (el : NodeRef) : Rect                     -- synchronous query

    shief_event pointerdown : Pointer := pointer on "pointerdown"
    shief_event wheel : Wheel := wheel on "wheel" with passive := false, coalesce := sumWheel

  The JS side lives next to the Lean file: `Foo/Bar.lean` binds the exports of
  `Foo/Bar.js`. A host function `f` is the export `f`, called as `f(rt, …args)`; an event's
  decoder `d` is called as `d(rt, event, element)` when the event reaches an element with a
  handler, and returns the payload (or `rt.SKIP` to drop the event).

  What a host function's result type means:
  - `Unit`: the call is queued with the DOM ops and runs at the next flush.
  - `Handle`: as `Unit`, and JS may return a cleanup function. `cancel h` runs it, and so
    does unmounting the instance that made the call.
  - anything else: a query. Pending ops are flushed, the function runs right away, and its
    result comes back.

  Values cross with `HostRepr` (see `Shief.Runtime.Host`). `Shape` is the compile-time view
  of a `HostRepr` type that the manifest's JS encoders and decoders are generated from.
-/
import Lean
import Shief.Runtime.Host
import Shief.Compiler.Store

namespace Shief.Compiler

open Lean Elab Command Term Meta

/-- How a `HostRepr` type looks on the wire. -/
inductive Shape where
  | u32 | i32 | u64 | f64 | bool | str | unit
  /-- An element handle: an `Element` in JS. Lean → JS only. -/
  | node
  | opt (s : Shape)
  | arr (s : Shape)
  /-- A `Callback`: a function in JS. Lean → JS only. -/
  | cb (s : Shape)
  | struct (fields : Array (String × Shape))
  deriving Inhabited, BEq, Repr

/-- The `u32` and `f64` words a value takes on the wire (an `Option` counted as present, an
    `Array` as empty): an estimate for reserving space. -/
partial def Shape.words : Shape → Nat × Nat
  | .u32 | .i32 | .bool | .node => (1, 0)
  | .u64 | .str | .cb _ => (2, 0)
  | .f64 => (0, 1)
  | .unit => (0, 0)
  | .opt s => let (a, b) := s.words; (a + 1, b)
  | .arr _ => (1, 0)
  | .struct fs => fs.foldl (fun (a, b) (_, f) => let (x, y) := f.words; (a + x, b + y)) (0, 0)

/-- Whether JS can send this value to Lean (no elements or callbacks inside). -/
partial def Shape.fromJs : Shape → Bool
  | .node | .cb _ => false
  | .opt s | .arr s => s.fromJs
  | .struct fs => fs.all (·.2.fromJs)
  | _ => true

/-- The shape of a type with a `HostRepr` instance: the base instances of
    `Shief.Runtime.Host`, or a structure (whose instance comes from `deriving HostRepr`). -/
partial def shapeOf (ty : Expr) : MetaM Shape := do
  let ty ← whnfR (← instantiateMVars ty)
  let fn := ty.getAppFn
  let args := ty.getAppArgs
  let some n := fn.constName? | throwError "Shief: cannot pass a value of type '{ty}' to or from JS"
  match n, args with
  | ``UInt32, _ => return .u32
  | ``Int32, _ => return .i32
  | ``UInt64, _ => return .u64
  | ``Float, _ => return .f64
  | ``Bool, _ => return .bool
  | ``String, _ => return .str
  | ``PUnit, _ => return .unit
  | ``Shief.Runtime.NodeId, _ => return .node
  | ``Shief.Runtime.SlotId, _ | ``Shief.Handle, _ => return .u32
  | ``Option, #[a] => return .opt (← shapeOf a)
  | ``Array, #[a] => return .arr (← shapeOf a)
  | ``Shief.Callback, #[a] => return .cb (← shapeOf a)
  | _, _ =>
    let env ← getEnv
    unless isStructure env n do
      throwError "Shief: cannot pass a value of type '{ty}' to or from JS (use a scalar, String, Option, Array or a structure deriving HostRepr)"
    let ctor := getStructureCtor env n
    let cty ← instantiateForall (ctor.type.instantiateLevelParams ctor.levelParams fn.constLevels!) args
    forallTelescopeReducing cty fun xs _ => do
      let names := getStructureFields env n
      let mut fields := #[]
      for x in xs, f in names do
        fields := fields.push (f.toString, ← shapeOf (← inferType x))
      return .struct fields

/-! ### Registries -/

/-- A `shief_event`. -/
structure DomEventDecl where
  fullName  : Name
  shortName : Name
  payload   : Shape
  dom       : Array String
  /-- `passive` listener option (a passive listener cannot prevent the default). -/
  passive   : Bool := false
  bubbles   : Bool := true
  /-- The JS module (absolute path) holding `decode?` and `coalesce?`. -/
  js?       : Option String := none
  decode?   : Option String := none
  coalesce? : Option String := none
  deriving Inhabited

inductive HostMode where
  | cmd | handle
  | query (result : Shape)
  deriving Inhabited, BEq

/-- A `host_fn`. `hash` identifies it in `OP_CALL` and in the manifest's `CALLS`. -/
structure HostFnDecl where
  fullName : Name
  hash     : UInt32
  js       : String
  jsName   : String
  args     : Array Shape
  mode     : HostMode
  deriving Inhabited

initialize shiefEventExt : SimplePersistentEnvExtension DomEventDecl (Array DomEventDecl) ←
  registerSimplePersistentEnvExtension {
    addEntryFn    := fun s e => s.push e
    addImportedFn := fun ess => ess.foldl (· ++ ·) #[]
  }

initialize shiefHostExt : SimplePersistentEnvExtension HostFnDecl (Array HostFnDecl) ←
  registerSimplePersistentEnvExtension {
    addEntryFn    := fun s e => s.push e
    addImportedFn := fun ess => ess.foldl (· ++ ·) #[]
  }

def findEvent? (env : Environment) (currNs query : Name) : Option DomEventDecl :=
  resolveIn (shiefEventExt.getState env) (·.fullName) (·.shortName) currNs query

/-- The JS module next to the Lean file being elaborated. -/
def siblingJs (ref : Syntax) : CommandElabM String := do
  let file : System.FilePath := ← getFileName
  let js := file.withExtension "js"
  unless ← js.pathExists do
    throwErrorAt ref s!"Shief: '{js}' not found (the JS side of a module lives next to its .lean file)"
  return (← IO.FS.realPath js).toString

/-! ### `host_fn` -/

syntax hostParam := "(" ident " : " term ")"
syntax (name := hostFnCmd) (docComment)? "host_fn " ident hostParam* " : " term : command

private def lit (n : Nat) : Term := ⟨Syntax.mkNumLit (toString n)⟩

@[command_elab hostFnCmd]
def elabHostFn : CommandElab := fun stx => do
  let `(command| $[$doc?:docComment]? host_fn $x:ident $ps:hostParam* : $res) := stx | throwUnsupportedSyntax
  let params ← ps.mapM fun p => match p with
    | `(hostParam| ($n:ident : $t)) => pure (n, t)
    | _ => throwErrorAt p "Shief: expected `(name : Type)`"
  let (args, mode) ← liftTermElabM do
    let args ← params.mapM fun (_, t) => do shapeOf (← elabType t)
    let r ← whnfR (← elabType res)
    let mode ← match r.constName? with
      | some ``PUnit => pure .cmd
      | some ``Shief.Handle => pure .handle
      | _ =>
        let s ← shapeOf r
        unless s.fromJs do throwErrorAt res "Shief: a query cannot return elements or callbacks"
        pure (HostMode.query s)
    return (args, mode)
  let fullName := (← getCurrNamespace) ++ x.getId
  let hash := (hash fullName).toUInt32
  let js ← siblingJs x
  let binders ← params.mapM fun (n, t) => `(bracketedBinder| ($n : $t))
  let writes ← params.mapM fun (n, _) => `(Lean.Parser.Term.doSeqItem| Shief.HostRepr.write o $n)
  let h := lit hash.toNat
  let body ← match mode with
    | .cmd => `(fun st => do
        let o := Shief.Owner.of st
        Shief.Runtime.Host.callHead $h 0 o
        $[$writes]*
        pure ((), st))
    | .handle => `(fun st => do
        let o := Shief.Owner.of st
        let id ← Shief.Runtime.Host.nextId
        Shief.Runtime.Host.callHead $h id o
        $[$writes]*
        pure (⟨id⟩, st))
    | .query _ => `(fun st => do
        let o := Shief.Owner.of st
        Shief.Runtime.Host.callHead $h Shief.Runtime.Host.QUERY o
        $[$writes]*
        let r ← Shief.Runtime.Host.queryResult
        pure (r, st))
  elabCommand (← `(command|
    $[$doc?:docComment]? @[inline] def $x:ident {σ : Type} [Shief.Instance σ] $[$binders]* :
      StateT σ BaseIO $res := $body))
  modifyEnv (shiefHostExt.addEntry · { fullName, hash, js, jsName := x.getId.toString, args, mode })

/-! ### `shief_event` -/

syntax eventOpt := ident " := " ident
syntax (name := eventCmd)
  (docComment)? "shief_event " ident " : " term:max (" := " ident)? &" on " str+ (" with " sepBy1(eventOpt, ", "))? : command

@[command_elab eventCmd]
def elabEvent : CommandElab := fun stx => do
  let `(command| $[$doc?:docComment]? shief_event $x:ident : $ty $[:= $dec?]? on $doms:str* $[with $opts?,*]?) := stx
    | throwUnsupportedSyntax
  let payload ← liftTermElabM do
    let t ← elabType ty
    let s ← shapeOf t
    unless s.fromJs do throwErrorAt ty "Shief: an event payload cannot hold elements or callbacks"
    unless s == .unit do
      let inst ← mkAppM ``Shief.HostRepr #[t]
      if (← trySynthInstance inst) matches .none then
        throwErrorAt ty m!"Shief: '{t}' has no HostRepr instance (add `deriving Shief.HostRepr`)"
    return s
  let mut d : DomEventDecl := {
    fullName := (← getCurrNamespace) ++ x.getId, shortName := x.getId, payload
    dom := doms.map (·.getString), decode? := dec?.map (·.getId.toString) }
  for o in opts?.map (·.getElems) |>.getD #[] do
    let `(eventOpt| $k:ident := $v:ident) := o | throwErrorAt o "Shief: invalid option"
    let flag : CommandElabM Bool := match v.getId with
      | `true => pure true
      | `false => pure false
      | _ => throwErrorAt v "Shief: expected true or false"
    match k.getId with
    | `passive => d := { d with passive := ← flag }
    | `bubbles => d := { d with bubbles := ← flag }
    | `coalesce => d := { d with coalesce? := some v.getId.toString }
    | _ => throwErrorAt k "Shief: unknown option (expected passive, bubbles or coalesce)"
  if d.decode?.isSome || d.coalesce?.isSome then
    d := { d with js? := some (← siblingJs x) }
  elabCommand (← `(command| $[$doc?:docComment]? def $x:ident : Shief.Event $ty := {}))
  modifyEnv (shiefEventExt.addEntry · d)

/-! ### `deriving HostRepr` (structures: their fields in order) -/

def mkHostReprInstance (n : Name) : CommandElabM Unit := do
  let env ← getEnv
  unless isStructure env n do
    throwError "Shief: deriving HostRepr needs a structure ('{n}' is not one)"
  if (getStructureCtor env n).numParams != 0 then
    throwError "Shief: deriving HostRepr does not support structures with parameters"
  let fields := getStructureFields env n
  let vals := fields.mapIdx fun i _ => mkIdent (Name.mkSimple s!"f{i}")
  let o := mkIdent `o
  let v := mkIdent `v
  let writes ← fields.mapM fun f =>
    `(Lean.Parser.Term.doSeqItem| Shief.HostRepr.write $o $(mkIdent (`v ++ f)))
  let reads ← vals.mapM fun x =>
    `(Lean.Parser.Term.doSeqItem| let $x:ident ← Shief.HostRepr.read)
  let ty := mkCIdent n
  elabCommand (← `(command|
    instance : Shief.HostRepr $ty where
      write := fun $o $v => do
        $[$writes]*
        pure ()
      read := do
        $[$reads]*
        pure (⟨$[$vals],*⟩ : $ty)))

initialize
  registerDerivingHandler ``Shief.HostRepr fun names => do
    for n in names do mkHostReprInstance n
    return true

end Shief.Compiler
