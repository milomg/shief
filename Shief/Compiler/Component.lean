import Lean
import Shief.Component
import Shief.Runtime.Types
import Shief.Runtime.OpBuf
import Shief.Runtime.Host
import Shief.Runtime.Text
import Shief.Runtime.Shared
import Shief.Collection
import Shief.Compiler.Store
import Shief.Compiler.ViewAst
import Shief.Compiler.ManifestEmit
import Shief.Compiler.Context
import Shief.Compiler.Shared
import Shief.Compiler.Host
import Shief.Compiler.Model

namespace Shief.Compiler

open Lean Elab Command Term Meta

declare_syntax_cat shiefTrigger (behavior := both)
syntax (priority := high) &"posedge" ident : shiefTrigger
syntax (priority := high) &"negedge" ident : shiefTrigger
syntax ident : shiefTrigger

declare_syntax_cat shiefViewClause (behavior := both)
syntax &"provide" ident " := " term : shiefViewClause
syntax &"style" str : shiefViewClause
syntax &"on" sepBy1(shiefTrigger, ",") " := " term : shiefViewClause
syntax "view " "{" shiefViewNode "}" : shiefViewClause

syntax (name := shiefViewShortCmd)
  "shief_view " "{" shiefViewNode "}" : command

syntax (name := shiefViewCmd)
  "shief_view" " where" ppLine withPosition((colGe shiefViewClause)+) : command

syntax (name := shiefAppShortCmd)
  "shief_app " (&"manifest" ":=" str)? "{" shiefViewNode "}" : command

syntax (name := shiefAppCmd)
  "shief_app " (&"manifest" ":=" str)? "where" ppLine withPosition((colGe shiefViewClause)+) : command

declare_syntax_cat shiefParam
syntax "(" ident " : " term ")" : shiefParam

declare_syntax_cat shiefTypeParam
syntax "(" ident " : " &"Type" ")" : shiefTypeParam

declare_syntax_cat shiefSlotParam
syntax "(" ident " : " term ")" : shiefSlotParam

declare_syntax_cat shiefTmplClause (behavior := both)
syntax &"prop" ident " : " term : shiefTmplClause
syntax &"event" ident (" : " term)? : shiefTmplClause
syntax &"callback" ident (" : " term)? : shiefTmplClause
syntax "signal " ident " : " term " := " term : shiefTmplClause
syntax "memo "   ident " : " term " := " term : shiefTmplClause
syntax "table "  ident " : " ident : shiefTmplClause
syntax "action " ident shiefParam* " := " term : shiefTmplClause
syntax &"context" (&"mut")? ident : shiefTmplClause
syntax &"use" ident ("(" sepBy1(ident, ",") ")")? : shiefTmplClause
syntax &"var" ident " : " term " := " term : shiefTmplClause
syntax &"ref" ident : shiefTmplClause
syntax &"provide" ident " := " term : shiefTmplClause
syntax &"style" str : shiefTmplClause
syntax &"on" sepBy1(shiefTrigger, ",") " := " term : shiefTmplClause
syntax &"slot" ident shiefSlotParam* : shiefTmplClause
syntax "view " "{" shiefViewNode "}" : shiefTmplClause

syntax (name := shiefTemplateCmd)
  "shief_template " ident (ppSpace shiefTypeParam)* " where" ppLine withPosition((colGe shiefTmplClause)+) : command

structure ActionDecl where
  name   : Name
  params : Array (Name × Term)
  body   : Term
  deriving Inhabited

inductive TriggerKind where
  | change  (id : Ident)
  | posedge (id : Ident)
  | negedge (id : Ident)
  deriving Inhabited

structure TriggerDecl where
  onMount   : Bool := false
  onUnmount : Bool := false
  triggers  : Array TriggerKind := #[]
  body      : Term
  stx       : Syntax
  deriving Inhabited

def TriggerDecl.isReactive (t : TriggerDecl) : Bool := !t.triggers.isEmpty

private inductive ParsedOn where
  | cb   (name : Name) (id : Ident) (handler : Term)
  | trig (decl : TriggerDecl)

private def parseOnClause (cl : Syntax) (ts : Array (TSyntax `shiefTrigger)) (body : Term)
    (callbacks : Array CallbackDecl) : CommandElabM ParsedOn := do
  if ts.size == 1 then
    match ts[0]! with
    | `(shiefTrigger| $x:ident) =>
      if let some cb := callbacks.find? (·.name == x.getId) then
        return .cb cb.name x body
    | _ => pure ()
  let mut onMount := false
  let mut onUnmount := false
  let mut triggers : Array TriggerKind := #[]
  for t in ts do
    match t with
    | `(shiefTrigger| posedge $x:ident) =>
      if callbacks.any (·.name == x.getId) then
        throwErrorAt x s!"Shief: callback '{x.getId}' cannot be used with `posedge`"
      triggers := triggers.push (.posedge x)
    | `(shiefTrigger| negedge $x:ident) =>
      if callbacks.any (·.name == x.getId) then
        throwErrorAt x s!"Shief: callback '{x.getId}' cannot be used with `negedge`"
      triggers := triggers.push (.negedge x)
    | `(shiefTrigger| $x:ident) =>
      if x.getId == `mount then
        onMount := true
      else if x.getId == `unmount then
        onUnmount := true
      else if callbacks.any (·.name == x.getId) then
        throwErrorAt x s!"Shief: callback '{x.getId}' cannot be combined with other triggers in `on`"
      else
        triggers := triggers.push (.change x)
    | _ => throwErrorAt t "Shief: invalid `on` trigger"
  if onUnmount && (onMount || !triggers.isEmpty) then
    throwErrorAt cl "Shief: `unmount` cannot be combined with other triggers in `on`"
  return .trig { onMount, onUnmount, triggers, body, stx := cl }

structure MatchArmDecl where
  pat      : Term
  comp     : Name
  patVars  : Array Name
  passes   : Array (Name × Term)
  events   : Array (Nat × Term)
  stx      : Syntax
  deriving Inhabited

structure MatchDecl where
  scrut : Term
  arms  : Array MatchArmDecl
  stx   : Syntax
  deriving Inhabited

private def readReactive (rt : Term) (r : Reactive) : CommandElabM Term :=
  if r.isModel then `(($rt).model.$(mkIdent r.field))
  else `(($rt).$(mkIdent r.field))

private def withReactives (rt : Term) (rs : Array Reactive) (e : Term) : CommandElabM Term := do
  let ids := collectSyntaxIdents e.raw
  rs.foldrM (init := e) fun r acc =>
    if ids.contains r.name then do
      let v ← readReactive rt r
      `(let $(mkIdent r.name) := $v; $acc)
    else pure acc

private def withReactiveLocals {α : Type} [Inhabited α] (rs : Array Reactive) (k : TermElabM α) : CommandElabM α :=
  withEnableInfoTree false <| liftTermElabM do
    let decls := rs.map fun r => (r.name, fun (_ : Array Expr) => elabType r.ty)
    withLocalDeclsD decls fun _ => k

private partial def valueShape? (ty : Expr) : MetaM (Option Shape) := do
  let ty ← whnfR (← instantiateMVars ty)
  match ty.getAppFn.constName?, ty.getAppArgs with
  | some ``Option, #[a] =>
    match ← valueShape? a with
    | some (Shape.opt _) | none => return none
    | some sh => return some (.opt sh)
  | some ``UInt32, _ => return some .u32
  | some ``Int32, _ => return some .i32
  | some ``UInt64, _ => return some .u64
  | some ``Float, _ => return some .f64
  | some ``Bool, _ => return some .bool
  | some ``String, _ => return some .str
  | _, _ => return none

private def wireValue (rs : Array Reactive) (e : Term) : CommandElabM (Term × Shape) := do
  let shape? ← withReactiveLocals rs do
    let x ← elabTerm e none
    synthesizeSyntheticMVarsNoPostponing
    valueShape? (← inferType x)
  match shape? with
  | some sh => return (e, sh)
  | none => return (← `(toString $e), .str)

private def handlerTakesPayload (locals : Array (Name × Term)) (modelFull : Name) (h : Term) : CommandElabM Bool :=
  withEnableInfoTree false <| liftTermElabM do
    let decls := locals.map fun (n, ty) => (n, fun (_ : Array Expr) => elabType ty)
    withLocalDeclsD decls fun _ => do
      let actionUnitTy ← mkAppM ``StateT #[mkConst modelFull, mkConst ``BaseIO, mkConst ``Unit]
      let e ← elabTerm h none
      synthesizeSyntheticMVarsNoPostponing
      let ty ← instantiateMVars (← inferType e)
      return !(← isDefEq ty actionUnitTy)

structure ShellOp where
  binding : ShellBinding
  vals    : Array (Term × Shape)
  mask    : Mask
  deriving Inhabited

private def doSeq (ts : Array Term) : CommandElabM Term := do
  let items ← ts.mapM fun t => `(Lean.Parser.Term.doSeqItem| $t:term)
  `(do $[$items]* pure ())

private def valueWrites (rt : Term) (rs : Array Reactive) (op : ShellOp) : CommandElabM (Array Term) :=
  op.vals.mapM fun (v, _) => do `(Shief.HostRepr.write default $(← withReactives rt rs v))

private def patchTerm (rt pb base : Term) (rs : Array Reactive) (k : Nat) (op : ShellOp) : CommandElabM Term := do
  let head ← `(Shief.Runtime.OpBuf.patchHead ($pb + $(lit k)) (Shief.Runtime.NodeId.mk ($base + $(lit op.binding.slotOffset))))
  doSeq (#[head] ++ (← valueWrites rt rs op))

private partial def tagSearch (arms : Array (Nat × Nat × Term)) (none : Term) (lo hi : Nat) : CommandElabM Term := do
  if lo ≥ hi then return none
  if hi - lo == 1 then
    let (a, b, t) := arms[lo]!
    if a == b then return ← `(if tag == $(lit a) then $t else $none)
    return ← `(if tag ≥ $(lit a) && tag ≤ $(lit b) then $t else $none)
  let mid := (lo + hi) / 2
  let l ← tagSearch arms none lo mid
  let r ← tagSearch arms none mid hi
  `(if tag < $(lit arms[mid]!.1) then $l else $r)

private def propsCmd (fs : Array (Name × Term)) : CommandElabM Syntax := do
  let binders ← fs.mapM fun (f, ty) => `(Parser.Command.structSimpleBinder| $(mkIdent f):ident : $ty)
  `(command| structure $(mkIdent `Props):ident where $[$binders]* deriving Inhabited)

private structure ListProp where
  expr     : Term
  sel?     : Option (Term × Nat) := none
  fields   : Array Name := #[]
  usesSlot : Bool := false
  usesRow  : Bool := false
  deriving Inhabited

private def ListProp.reads (lp : ListProp) (f : Name) : Bool := lp.usesRow || lp.fields.contains f

private def rowFieldLocal (rowVar f : Name) : Name := Name.mkSimple s!"{rowVar}✝{f}"
private def rowAllLocal (rowVar : Name) : Name := Name.mkSimple s!"{rowVar}✝"

private partial def renameRowFields (rowVar : Name) (stx : Syntax) : Syntax :=
  match stx with
  | .ident _ _ val _ =>
    if val == rowVar then mkIdentFrom stx (rowAllLocal rowVar) else
    match val.components with
    | r :: f :: rest =>
      if r == rowVar then mkIdentFrom stx (rest.foldl (· ++ ·) (rowFieldLocal rowVar f)) else stx
    | _ => stx
  | .node info kind args => .node info kind (args.map (renameRowFields rowVar))
  | s => s

private structure RowRead where
  field : Name → CommandElabM Term
  whole : CommandElabM Term

private def listPropAt (rowVar slotVar : Name) (lp : ListProp) (rd : RowRead)
    (slotT : Term) : CommandElabM Term := do
  let mut e := lp.expr
  if lp.usesSlot then e ← `(let $(mkIdent slotVar) : Shief.Runtime.SlotId := ⟨$slotT⟩; $e)
  for f in lp.fields do
    e ← `(let $(mkIdent (rowFieldLocal rowVar f)) := $(← rd.field f); $e)
  if lp.usesRow then e ← `(let $(mkIdent (rowAllLocal rowVar)) := $(← rd.whole); $e)
  pure e

private def colRead (schema : StoreSchema) (colsT slotT : Term) (f : Name) : CommandElabM Term := do
  let some sf := schema.findField? f | throwError s!"Shief: unknown field '{f}'"
  `(Shief.Collection.Columnar.get (α := $(mkCIdent sf.ty)) ($colsT).$(mkIdent sf.colName) $slotT)

private def colsRead (schema : StoreSchema) (colsT iT : Term) : RowRead :=
  { field := colRead schema colsT iT
    whole := `((Shief.Collection.RowStore.getRow $colsT $iT : $(mkCIdent schema.fullName))) }

private def rowSlotRefs (rowVar slotVar : Name) (e : Term) : Array Name × Bool × Option Syntax :=
  go e.raw (#[], false, none)
where
  go (s : Syntax) (acc : Array Name × Bool × Option Syntax) : Array Name × Bool × Option Syntax :=
    match s with
    | .ident _ _ val _ =>
      let (fs, sl, bare) := acc
      let sl := sl || val.getRoot == slotVar
      if val == rowVar then (fs, sl, bare <|> some s)
      else if val.getRoot == rowVar then
        match val.components[1]? with
        | some f => (if fs.contains f then fs else fs.push f, sl, bare)
        | none => (fs, sl, bare)
      else (fs, sl, bare)
    | .node _ _ args => args.foldl (fun a c => go c a) acc
    | _ => acc

private partial def matchSelector? (slotVar : Name) (e : Term) : Option Term :=
  let isId (t : Term) (n : Name) : Bool := t.raw.isIdent && t.raw.getId == n
  let key (a b : Term) : Option Term :=
    if isId a slotVar then some ⟨Unhygienic.run `(Shief.Runtime.SlotId.raw $b)⟩
    else if isId a (slotVar ++ `raw) then some b else none
  match e with
  | `(($x)) => matchSelector? slotVar x
  | `($a == $b) => key a b <|> key b a
  | _ => none

initialize shiefPendingRef : IO.Ref (Array CompSig) ← IO.mkRef #[]
initialize shiefDefiningRef : IO.Ref Name ← IO.mkRef .anonymous
initialize shiefRecEx : InternalExceptionId ← registerInternalExceptionId `shiefRendersItself

def findCompSig? (currNs query : Name) (tagStx : Syntax := .missing) (closeTagStx : Syntax := .missing)
    : CommandElabM (Option CompSig) := do
  let pending ← shiefPendingRef.get
  if let some s := resolveIn pending (·.fullName) (·.fullName.componentsRev.head!) currNs query then
    unless tagStx.isMissing do
      if (← getEnv).contains s.fullName then pushConstInfo tagStx s.fullName
    unless closeTagStx.isMissing do
      if (← getEnv).contains s.fullName then pushConstInfo closeTagStx s.fullName
    return some s
  let defining ← shiefDefiningRef.get
  if !defining.isAnonymous && (resolveIn #[defining] id (·.componentsRev.head!) currNs query).isSome then
    throw (.internal shiefRecEx)
  let env ← getEnv
  let resolved? : Option Name ←
    if !tagStx.isMissing then
      try some <$> resolveGlobalConstNoOverload (mkIdentFrom tagStx query)
      catch _ => pure none
    else pure none
  let desc? := match resolved? with
    | some full => (shiefCompExt.getState env).find? (fun (d : CompDesc) => d.sig.fullName == full) <|> findComp? env currNs query
    | none => findComp? env currNs query
  if let some d := desc? then
    unless tagStx.isMissing do
      if env.contains d.sig.fullName then pushConstInfo tagStx d.sig.fullName
    unless closeTagStx.isMissing do
      if env.contains d.sig.fullName then pushConstInfo closeTagStx d.sig.fullName
    return some d.sig
  return none

structure TemplateDecl where
  fullName : Name
  stx      : Syntax
  ns       : Name
  opens    : List OpenDecl
  params   : Array Name
  deriving Inhabited

initialize shiefTemplateExt : SimplePersistentEnvExtension TemplateDecl (Array TemplateDecl) ←
  registerSimplePersistentEnvExtension {
    addEntryFn    := fun s e => s.push e
    addImportedFn := fun ess => ess.foldl (· ++ ·) #[]
  }

initialize shiefInstantiatingRef : IO.Ref (Array Name) ← IO.mkRef #[]

def findTemplate? (env : Environment) (currNs query : Name) : Option TemplateDecl :=
  resolveIn (shiefTemplateExt.getState env) (·.fullName) (·.fullName.componentsRev.head!) currNs query

def resolveTemplate? (currNs query : Name) (tagStx : Syntax := .missing) : CommandElabM (Option TemplateDecl) := do
  let env ← getEnv
  let resolved? : Option Name ←
    if !tagStx.isMissing then
      try some <$> resolveGlobalConstNoOverload (mkIdentFrom tagStx query)
      catch _ => pure none
    else pure none
  match resolved? with
  | some full =>
    match (shiefTemplateExt.getState env).find? (·.fullName == full) with
    | some t => return some t
    | none => return findTemplate? env currNs query
  | none => return findTemplate? env currNs query

structure CompSpec where
  stx         : Syntax
  fullName    : Name
  /-- The fresh child namespace, when `!isUser`. -/
  nameId      : Ident
  /-- `true` when elaborating inside the user's already-open `namespace <Name>` with an existing `ModelDesc`. -/
  isUser      : Bool := false
  modelDesc?  : Option ModelDesc := none
  manifest?   : Option (TSyntax `str) := none
  props       : Array Reactive := #[]
  signals     : Array Reactive := #[]
  memos       : Array Reactive := #[]
  tables      : Array TableDecl := #[]
  matchDecls  : Array MatchDecl := #[]
  actions     : Array ActionDecl := #[]
  events      : Array EventDecl := #[]
  callbacks   : Array CallbackDecl := #[]
  cbBindings  : Array (Name × Term) := #[]
  ctxUses     : Array ModelCtxUse := #[]
  provides    : Array (CtxRef × Term) := #[]
  sharedUses  : Array (SharedDecl × Array (Ident × SharedFieldDecl)) := #[]
  vars        : Array (Ident × Name × Term × Term) := #[]
  refs        : Array (Ident × Name) := #[]
  view        : ViewNode
  triggers    : Array TriggerDecl := #[]
  styles      : Array String := #[]
  svgRoot     : Bool := false
  payloads    : Array (Name × Array (Name × Name)) := #[]
  predeclared? : Option (Array CtxRef) := none
  scopedSlots : Array (String × Array (Name × Term)) := #[]

instance : Inhabited CompSpec := ⟨{ stx := .missing, fullName := .anonymous, nameId := mkIdent .anonymous, view := default }⟩

private def CompSpec.sharedReactives (spec : CompSpec) : Array Reactive :=
  spec.sharedUses.foldl (init := #[]) fun acc (_, fds) =>
    fds.foldl (init := acc) fun acc (xId, fd) =>
      acc.push { nameId := xId, name := fd.name, ty := mkCIdent fd.tyConst,
                 field := fld "sig_" fd.name, bit := 0, isProp := false, isModel := true, stx := xId }

private def CompSpec.locals (spec : CompSpec) : CommandElabM (Array (Name × Term)) := do
  let mut out : Array (Name × Term) :=
    (spec.props ++ spec.sharedReactives ++ spec.signals ++ spec.memos).map fun r => (r.name, r.ty)
  for cu in spec.ctxUses do
    out := out.push (cu.name, ← ctxTyTerm cu.ref)
  return out

private def arrayRowSchema (locals : Array (Name × Term)) (e : Term) : CommandElabM StoreSchema := do
  let row? ← withEnableInfoTree false <| liftTermElabM do
    let decls := locals.map fun (n, ty) => (n, fun (_ : Array Expr) => elabType ty)
    withLocalDeclsD decls fun _ => do
      let x ← elabTerm e none
      synthesizeSyntheticMVarsNoPostponing
      let ty ← whnfR (← instantiateMVars (← inferType x))
      match ty.getAppFn.constName?, ty.getAppArgs with
      | some ``Array, #[a] => return (← whnfR (← instantiateMVars a)).getAppFn.constName?
      | _, _ => return none
  let some n := row?
    | throwErrorAt e "Shief: <For each=\{…}> takes a table of the component or an `Array` of `Shief.Store` rows"
  let some s := (shiefStoreExt.getState (← getEnv)).find? (·.fullName == n)
    | throwErrorAt e s!"Shief: <For each=\{…}> iterates values of '{n}', which does not derive `Shief.Store`"
  return s

private def CompSpec.modelFullName (spec : CompSpec) : Name :=
  spec.fullName ++ `Model

private structure RowScope where
  rowVar  : Name
  slotVar : Name
  schema  : StoreSchema
  deriving Inhabited

private structure RowGen where
  parent    : CompSpec
  tbl       : Name
  schema    : StoreSchema
  rowVar    : Name
  slotVar   : Name
  slotT     : Syntax
  genFull   : Name
  isShow    : Bool := false
  scopes    : Array RowScope := #[]
  outerLocals : Array (Name × Term) := #[]
  shadowed  : Array Name := #[]
  fields    : Array Name := #[]
  usesSlot  : Bool := false
  usesRow   : Bool := false
  reactives : Array Name := #[]
  ctxs      : Array ModelCtxUse := #[]
  sels      : Array Term := #[]
  events    : Array EventDecl := #[]
  actions   : Array ActionDecl := #[]
  handlers  : Array (String × Term) := #[]
  payloads  : Array (Name × Array (Name × Name)) := #[]

private abbrev RowM := StateT RowGen CommandElabM

private def slotLocal (slotVar : Name) : Name := Name.mkSimple s!"{slotVar}✝"

private def RowGen.scopeVars (g : RowGen) : Array Name :=
  g.scopes.foldl (fun a sc => (a.push sc.rowVar).push sc.slotVar) #[]

private partial def extractSels (rowVar slotVar : Name) (inner : Array Name) (stx : Syntax)
    : StateM (Array Term) Syntax := do
  let t : Term := ⟨stx⟩
  let isSel := (matchSelector? slotVar t).any fun k =>
    let (kf, ks, kb) := rowSlotRefs rowVar slotVar k
    let ids := collectSyntaxIdents k.raw
    kf.isEmpty && !ks && kb.isNone && !inner.any ids.contains
  if isSel then
    let sels ← get
    set (sels.push t)
    return mkIdentFrom stx (Name.mkSimple s!"sel✝{sels.size}")
  match stx with
  | .node info kind args => return .node info kind (← args.mapM (extractSels rowVar slotVar inner))
  | s => return s

private partial def renameSlot (slotVar : Name) (slotT : Syntax) (stx : Syntax) : Syntax :=
  match stx with
  | .ident _ _ val _ =>
    if val == slotVar then slotT
    else match val.components with
      | r :: raw :: rest =>
        if r == slotVar && raw == `raw then mkIdentFrom stx (rest.foldl (· ++ ·) (slotLocal slotVar))
        else stx
      | _ => stx
  | .node info kind args => .node info kind (args.map (renameSlot slotVar slotT))
  | s => s

private def rowExpr (e0 : Term) : RowM Term := do
  let g ← get
  let (e1, sels) := (extractSels g.rowVar g.slotVar g.scopeVars e0.raw).run g.sels
  let (fields, usesSlot, bare?) := rowSlotRefs g.rowVar g.slotVar ⟨e1⟩
  for f in fields do
    unless g.schema.fields.any (·.name == f) do
      throwErrorAt e0 s!"Shief: unknown field '{f}' on store '{g.schema.shortName}'"
  let ids := collectSyntaxIdents e1
  let rs := g.parent.props ++ g.parent.sharedReactives ++ g.parent.signals ++ g.parent.memos
  let reactives := (rs.map (·.name)).filter fun n => ids.contains n && !g.shadowed.contains n && !g.reactives.contains n
  let ctxs := g.parent.ctxUses.filter fun cu => ids.contains cu.name && !g.shadowed.contains cu.name && !g.ctxs.any (·.name == cu.name)
  set { g with sels, usesSlot := g.usesSlot || usesSlot, usesRow := g.usesRow || bare?.isSome
               fields := fields.foldl (fun a f => if a.contains f then a else a.push f) g.fields
               reactives := g.reactives ++ reactives, ctxs := g.ctxs ++ ctxs }
  return ⟨renameSlot g.slotVar g.slotT (renameRowFields g.rowVar e1)⟩

private def rowHandler (h : Term) (payload : CommandElabM (Option Name)) : RowM Term := do
  let g ← get
  let (fs, _, bare?) := rowSlotRefs g.rowVar g.slotVar h
  for f in fs do
    unless g.schema.fields.any (·.name == f) do
      throwErrorAt h s!"Shief: unknown field '{f}' on store '{g.schema.shortName}'"
  let g := { g with fields := fs.foldl (fun a f => if a.contains f then a else a.push f) g.fields
                    usesRow := g.usesRow || bare?.isSome }
  let k := g.handlers.size
  let en := Name.mkSimple s!"h✝{k}"
  let fwd := Name.mkSimple s!"fwd✝{k}"
  let emit := mkIdent (en ++ `emit)
  let mut hLocals : Array (Name × Term) := g.outerLocals
  if g.schema.fullName != ``Unit then
    hLocals := hLocals.push (g.rowVar, (mkCIdent g.schema.fullName : Term))
  else
    -- Synthetic schema (match patVars / scoped slot args): fields are bound as `arg✝.<f>`.
    for sf in g.schema.fields do
      hLocals := hLocals.push (rowFieldLocal g.rowVar sf.name, (mkCIdent sf.ty : Term))
  hLocals := hLocals.push (g.slotVar, (mkCIdent ``Shief.Runtime.SlotId : Term))
  for sc in g.scopes do
    hLocals := hLocals ++ #[(sc.rowVar, (mkCIdent sc.schema.fullName : Term)),
      (sc.slotVar, (mkCIdent ``Shief.Runtime.SlotId : Term))]
  let hToCheck : Term := if g.schema.fullName == ``Unit then ⟨renameRowFields g.rowVar h.raw⟩ else h
  let takesPayload ← if g.parent.isUser then
      handlerTakesPayload hLocals g.parent.modelFullName hToCheck
    else
      pure (h.raw.getKind == ``Lean.Parser.Term.fun ||
        let fnArgs? : Option (Name × Nat) :=
          if h.raw.isIdent then some (h.raw.getId, 0)
          else if h.raw.getKind == ``Lean.Parser.Term.app && h.raw[0].isIdent then
            some (h.raw[0].getId, h.raw[1].getArgs.size)
          else none
        match fnArgs? with
        | some (fn, n) => g.parent.actions.any fun a => a.name == fn && a.params.size == n + 1
        | none => false)
  let dom? ← if takesPayload then payload else pure none
  let mut comps : Array (Name × Name) := #[]
  let mut vals : Array Term := #[]
  let mut params : Array (Name × Term) := #[]
  let mut args : Array Term := #[]
  let mut h' : Syntax := renameRowFields g.rowVar h.raw
  for f in fs do
    let some sf := g.schema.findField? f | throwErrorAt h s!"Shief: unknown field '{f}'"
    let x := rowFieldLocal g.rowVar f
    comps := comps.push (x, sf.ty)
    vals := vals.push (← `((← $(mkIdent (x ++ `get)):ident)))
  if bare?.isSome then
    let x := rowAllLocal g.rowVar
    comps := comps.push (x, g.schema.fullName)
    vals := vals.push (← `((← $(mkIdent (x ++ `get)):ident)))
  for sc in g.scopes do
    let (sfs, sl, sbare?) := rowSlotRefs sc.rowVar sc.slotVar h
    if sbare?.isSome then
      let x := rowAllLocal sc.rowVar
      comps := comps.push (x, sc.schema.fullName)
      vals := vals.push (mkIdent x)
      params := params.push (x, mkCIdent sc.schema.fullName)
      args := args.push (mkIdent sc.rowVar)
    for f in sfs do
      let some sf := sc.schema.findField? f
        | throwErrorAt h s!"Shief: unknown field '{f}' on store '{sc.schema.shortName}'"
      let x := rowFieldLocal sc.rowVar f
      comps := comps.push (x, sf.ty)
      vals := vals.push (mkIdent x)
      params := params.push (x, mkCIdent sf.ty)
      args := args.push (mkIdent (sc.rowVar ++ f))
    if sl then
      comps := comps.push (sc.slotVar, ``Shief.Runtime.SlotId)
      vals := vals.push (mkIdent sc.slotVar)
      params := params.push (sc.slotVar, mkCIdent ``Shief.Runtime.SlotId)
      args := args.push (mkIdent sc.slotVar)
    h' := renameRowFields sc.rowVar h'
  let vName := Name.mkSimple "v✝"
  if let some ty := dom? then
    comps := comps.push (vName, ty)
    vals := vals.push (mkIdent vName)
    params := params.push (vName, mkCIdent ty)
  let call : Term := if args.isEmpty then mkIdent fwd else ⟨Syntax.mkApp (mkIdent fwd) args⟩
  if comps.isEmpty then
    set { g with events := g.events.push { nameId := mkIdent en, name := en, payload := none }
                 actions := g.actions.push { name := fwd, params := #[], body := ← `($emit:ident) }
                 handlers := g.handlers.push (s!"h✝{k}", h) }
  else if fs.isEmpty && bare?.isNone && args.isEmpty then
    let ty := dom?.get!
    set { g with events := g.events.push { nameId := mkIdent en, name := en, payload := some (mkCIdent ty) }
                 actions := g.actions.push { name := fwd, params, body := ← `($emit:ident $(mkIdent vName):ident) }
                 handlers := g.handlers.push (s!"h✝{k}", h) }
  else
    let sn := Name.mkSimple s!"H✝{k}"
    let full := g.genFull ++ sn
    let fieldsOf := comps.mapIdx fun i (_, ty) => (Name.mkSimple s!"p{i}", ty)
    let locals : Array Term := comps.map fun (x, _) => mkIdent x
    let body' : Term := ⟨h'⟩
    let use ← if dom?.isSome then `($body' $(mkIdent vName)) else pure body'
    let parentH ← `(fun (shiefP : $(mkCIdent full)) => let ⟨$[$locals],*⟩ := shiefP; $use)
    set { g with events := g.events.push { nameId := mkIdent en, name := en, payload := some (mkCIdent full) }
                 actions := g.actions.push { name := fwd, params, body := ← `(do $emit:ident ⟨$[$vals],*⟩) }
                 handlers := g.handlers.push (s!"h✝{k}", parentH)
                 payloads := g.payloads.push (sn, fieldsOf) }
  return call

private def domEventPayload (ev : String) (ref : Syntax) : CommandElabM (Option Name) := do
  let some d := findEvent? (← getEnv) (← getCurrNamespace) ev.toName
    | throwErrorAt ref s!"Shief: unknown event '{ev}' (declare it with `shief_event`)"
  match (← getConstInfo d.fullName).type with
  | .app (.const ``Shief.Event _) (.const ty _) => pure (some ty)
  | t => throwErrorAt ref m!"Shief: a <For> row cannot pass on the payload of '{ev}' (type {t}); make the row a component"

private partial def rowNode : ViewNode → RowM ViewNode
  | .text v s => pure (.text v s)
  | .splice e s => return .splice (← rowExpr e) s
  | .showNode c chs s => return .showNode (← rowExpr c) (← chs.mapM rowNode) s
  | .matchNode sc cs s => do
    let sc' ← rowExpr sc
    let cs' ← cs.mapM fun (pat, body, csx) => do
      let patIds := (collectSyntaxIdents pat.raw).filter fun n => n.components.length == 1
      let prevShadow := (← get).shadowed
      modify fun g => { g with shadowed := g.shadowed ++ patIds }
      let body' ← body.mapM rowNode
      modify fun g => { g with shadowed := prevShadow }
      return (pat, body', csx)
    return .matchNode sc' cs' s
  | .matchRef idx s => pure (.matchRef idx s)
  | .provide bs chs s =>
    return .provide (← bs.mapM fun (n, e, b) => do pure (n, ← rowExpr e, b)) (← chs.mapM rowNode) s
  | .fill n chs s => return .fill n (← chs.mapM rowNode) s
  | .scopedSlot n args s => return .scopedSlot n (← args.mapM fun (k, e) => do pure (k, ← rowExpr e)) s
  | .slot n s => do
    let g ← get
    unless g.isShow && g.scopes.isEmpty do
      throwErrorAt s "Shief: a <Slot> can't be inside a <For> (each row would need its own copy of the content); it can be inside a <Show>"
    let p := slotProp n
    if g.parent.props.any (·.name == p) && !g.reactives.contains p then
      set { g with reactives := g.reactives.push p }
    return .slot n s
  | .forNode each key? rvId svId body s => do
    let rv := rvId.getId
    let sv := svId.getId
    let g ← get
    if each.raw.isIdent && g.parent.tables.any (·.name == each.raw.getId) then
      throwErrorAt each s!"Shief: a <For> inside a row iterates an array (a row field or a memo), not the table '{each.raw.getId}'"
    let rs := g.parent.props ++ g.parent.signals ++ g.parent.memos
    let taken := #[g.rowVar, g.slotVar] ++ g.scopeVars ++ rs.map (·.name)
    if taken.contains rv || taken.contains sv then
      throwErrorAt s s!"Shief: a nested <For> needs names of its own in as=(…), not '{rv}' or '{sv}'"
    let mut locals : Array (Name × Term) :=
      #[(g.rowVar, (mkCIdent g.schema.fullName : Term)), (g.slotVar, (mkCIdent ``Shief.Runtime.SlotId : Term))]
    for sc in g.scopes do
      locals := locals ++ #[(sc.rowVar, (mkCIdent sc.schema.fullName : Term)),
        (sc.slotVar, (mkCIdent ``Shief.Runtime.SlotId : Term))]
    let schema ← arrayRowSchema (locals ++ (← g.parent.locals)) each
    let each' ← rowExpr each
    let key' ← key?.mapM rowExpr
    modify fun g => { g with scopes := g.scopes.push { rowVar := rv, slotVar := sv, schema } }
    let body' ← body.mapM rowNode
    modify fun g => { g with scopes := g.scopes.pop }
    return .forNode each' key' rvId svId body' s
  | .elem tag attrs chs s ts cs => do
    let attrs ← attrs.mapM fun a => match a with
      | .staticAttr .. => pure a
      | .dyn "" "ref" _ astx _ => throwErrorAt astx "Shief: ref is not supported in a <For> row"
      | .dyn ns k e astx ks => return .dyn ns k (← rowExpr e) astx ks
      | .event ev h astx mods ks => do
        let payload : CommandElabM (Option Name) :=
          if isCompTag tag then do
            let some sig ← findCompSig? (← getCurrNamespace) (tagName tag)
              | throwErrorAt s s!"Shief: unknown component <{tag}>"
            let some (_, p) := sig.events.find? (·.1 == Name.mkSimple ev)
              | throwErrorAt astx s!"Shief: <{tag}> has no event '{ev}'"
            pure p
          else domEventPayload ev astx
        return .event ev (← rowHandler h payload) astx mods ks
    return .elem tag attrs (← chs.mapM rowNode) s ts cs

private def rowComponent (spec : CompSpec) (inSvg : Bool) (tbl : Name) (rowId slotId : Ident)
    (body : ViewNode) (fstx : Syntax) : CommandElabM (CompSpec × ViewNode) := do
  let rowVar := rowId.getId
  let slotVar := slotId.getId
  let some t := spec.tables.find? (·.name == tbl)
    | throwErrorAt fstx s!"Shief: <For> references undeclared table '{tbl}'"
  let str (n : Name) : String := n.toString (escape := false)
  let genName := s!"For✝{(str spec.nameId.getId).replace "." "✝"}✝{str tbl}"
  let genFull := (← getCurrNamespace) ++ Name.mkSimple genName
  let slotT ← `((Shief.Runtime.SlotId.mk $(mkIdent (slotLocal slotVar))))
  let (view, g) ← (rowNode body).run {
    parent := spec, tbl, schema := t.schema, rowVar, slotVar, slotT
    genFull, isShow := t.show?.isSome }
  let prop (n : Name) (ty : Term) : Reactive :=
    { nameId := mkIdent n, name := n, ty, field := fld "sig_" n, bit := 0, isProp := true, isModel := true, stx := fstx }
  let mut props : Array Reactive := #[]
  let mut attrs : Array ViewAttr := #[]
  for f in g.fields do
    let some sf := t.schema.findField? f | throwErrorAt fstx s!"Shief: unknown field '{f}'"
    let n := rowFieldLocal rowVar f
    props := props.push (prop n (mkCIdent sf.ty))
    attrs := attrs.push (.dyn "" (str n) (mkIdent (rowVar ++ f)) fstx .missing)
  if g.usesRow then
    let n := rowAllLocal rowVar
    props := props.push (prop n (mkCIdent t.schema.fullName))
    attrs := attrs.push (.dyn "" (str n) (mkIdent rowVar) fstx .missing)
  if g.usesSlot then
    props := props.push (prop (slotLocal slotVar) (← `(UInt32)))
    attrs := attrs.push (.dyn "" (str (slotLocal slotVar)) (mkIdent (slotVar ++ `raw)) fstx .missing)
  let rs := spec.props ++ spec.sharedReactives ++ spec.signals ++ spec.memos
  for n in g.reactives do
    let some r := rs.find? (·.name == n) | continue
    props := props.push (prop n r.ty)
    attrs := attrs.push (.dyn "" (str n) (mkIdent n) fstx .missing)
  for e in g.sels, i in [:g.sels.size] do
    let n := Name.mkSimple s!"sel✝{i}"
    props := props.push (prop n (← `(Bool)))
    attrs := attrs.push (.dyn "" (str n) e fstx .missing)
  for (en, h) in g.handlers do
    attrs := attrs.push (.event en h fstx 0 .missing)
  let row : CompSpec := {
    stx := fstx, fullName := genFull, nameId := mkIdent (Name.mkSimple genName), isUser := false,
    props, events := g.events, actions := g.actions, ctxUses := g.ctxs, view, svgRoot := inSvg, payloads := g.payloads }
  return (row, .elem genName attrs #[] body.stx .missing .missing)

private partial def desugarFors (spec : CompSpec) : CommandElabM (Array CompSpec × CompSpec) := do
  let rootSvg := spec.svgRoot || match spec.view with
    | .elem t .. => isSvgOnlyTag t
    | _ => false
  let (view, rows) ← (go spec rootSvg spec.view).run #[]
  return (rows, { spec with view })
where
  go (spec : CompSpec) (inSvg : Bool) : ViewNode → StateT (Array CompSpec) CommandElabM ViewNode
    | .elem tag attrs chs s ts cs => do
      let inner := inSvg || tag == "svg"
      return .elem tag attrs (← chs.mapM (go spec inner)) s ts cs
    | .fill n chs s => return .fill n (← chs.mapM (go spec inSvg)) s
    | .provide bs chs s => return .provide bs (← chs.mapM (go spec inSvg)) s
    | .showNode c chs s => return .showNode c (← chs.mapM (go spec inSvg)) s
    | .matchNode sc cs s => return .matchNode sc (← cs.mapM fun (p, chs, csx) => do pure (p, ← chs.mapM (go spec inSvg), csx)) s
    | .matchRef idx s => pure (.matchRef idx s)
    | n@(.forNode each key? rv sv body fs) => do
      if body.isEmpty then throwErrorAt fs "Shief: <For> needs a body"
      if let #[.elem tag _ #[] _ _ _] := body then
        if isCompTag tag then return n
      let b := match body with
        | #[b@(.elem tag ..)] => if isCompTag tag then wrapNodes inSvg body fs else b
        | _ => wrapNodes inSvg body fs
      let (row, b') ← rowComponent spec inSvg (forTable each) rv sv b fs
      modify (·.push row)
      return .forNode each key? rv sv #[b'] fs
    | n => pure n

private partial def desugarEach (spec : CompSpec) : CommandElabM CompSpec := do
  let (view, (memos, tables, _)) ← (go spec.view).run (spec.memos, spec.tables, 0)
  return { spec with view, memos, tables }
where
  go : ViewNode → StateT (Array Reactive × Array TableDecl × Nat) CommandElabM ViewNode
    | .elem tag attrs chs s ts cs => return .elem tag attrs (← chs.mapM go) s ts cs
    | .fill n chs s => return .fill n (← chs.mapM go) s
    | .provide bs chs s => return .provide bs (← chs.mapM go) s
    | n@(.forNode each key? rv sv body s) => do
      if each.raw.isIdent && spec.tables.any (·.name == each.raw.getId) then
        if let some k := key? then
          throwErrorAt k "Shief: key= is for a <For> over an array (a table's rows keep their slots)"
        return n
      let (memos, tables, i) ← get
      let rs := spec.props ++ spec.sharedReactives ++ spec.signals ++ memos
      let schema ← arrayRowSchema (← ({ spec with memos }).locals) each
      let rowT := mkCIdent schema.fullName
      let (src, memos) ← if each.raw.isIdent && rs.any (·.name == each.raw.getId) then
          pure (each.raw.getId, memos)
        else do
          let m := Name.mkSimple s!"items✝{i}"
          pure (m, memos.push { nameId := mkIdent m, name := m, ty := ← `(Array $rowT), field := fld "memo_" m,
                                bit := 0, isModel := false, memo? := each, stx := s })
      let keyFn ← key?.mapM fun k => `(fun ($rv : $rowT) => $k)
      let t := Name.mkSimple s!"each✝{i}"
      set (memos, tables.push { nameId := mkIdent t, name := t, rowTy := schema.fullName, schema, stx := s,
                                isModel := false, each? := some (src, keyFn) }, i + 1)
      return .forNode (mkIdent t) none rv sv body s
    | n => pure n

private def showRowSchema : StoreSchema :=
  { fullName := ``Shief.Collection.ShowRow, shortName := `ShowRow, fields := #[] }

private partial def desugarShows (spec : CompSpec) : CommandElabM CompSpec := do
  let rootSvg := spec.svgRoot || match spec.view with
    | .elem t .. => isSvgOnlyTag t
    | _ => false
  let (view, shows) ← (go rootSvg spec.view).run #[]
  let mut memos := spec.memos
  let mut tables := spec.tables
  for (c, s) in shows, k in [:shows.size] do
    let m := Name.mkSimple s!"shown✝{k}"
    memos := memos.push { nameId := mkIdent m, name := m, ty := ← `(Bool), field := fld "memo_" m,
                          bit := 0, isModel := false, memo? := c, stx := s }
    let tn := Name.mkSimple s!"show✝{k}"
    tables := tables.push { nameId := mkIdent tn, name := tn, rowTy := showRowSchema.fullName,
                            schema := showRowSchema, stx := s, isModel := false, show? := some m }
  return { spec with view, memos, tables }
where
  go (inSvg : Bool) : ViewNode → StateT (Array (Term × Syntax)) CommandElabM ViewNode
    | .elem tag attrs chs s ts cs => do
      let inner := inSvg || tag == "svg"
      return .elem tag attrs (← chs.mapM (go inner)) s ts cs
    | .fill n chs s => return .fill n (← chs.mapM (go inSvg)) s
    | .provide bs chs s => return .provide bs (← chs.mapM (go inSvg)) s
    | .showNode c chs s => do
      let k := (← get).size
      modify (·.push (c, s))
      let body := match chs with
        | #[b@(.elem ..)] => b
        | _ => wrapNodes inSvg chs s
      return .forNode (mkIdent (Name.mkSimple s!"show✝{k}")) none (mkIdent (Name.mkSimple "row✝")) (mkIdent (Name.mkSimple "slot✝")) #[body] s
    | n => pure n

private partial def viewSlots (n : ViewNode) (acc : Array String := #[]) : Array String :=
  match n with
  | .slot s _ => if acc.contains s then acc else acc.push s
  | .elem _ _ chs _ _ _ | .showNode _ chs _ | .forNode _ _ _ _ chs _ | .provide _ chs _ | .fill _ chs _ =>
    chs.foldl (fun a c => viewSlots c a) acc
  | .matchNode _ cs _ =>
    cs.foldl (fun a (_, chs, _) => chs.foldl (fun a c => viewSlots c a) a) acc
  | _ => acc

private partial def viewScopedSlots (n : ViewNode) (acc : Array (String × Syntax) := #[]) : Array (String × Syntax) :=
  match n with
  | .scopedSlot s _ stx => acc.push (s, stx)
  | .elem _ _ chs _ _ _ | .showNode _ chs _ | .forNode _ _ _ _ chs _ | .provide _ chs _ | .fill _ chs _ =>
    chs.foldl (fun a c => viewScopedSlots c a) acc
  | .matchNode _ cs _ =>
    cs.foldl (fun a (_, chs, _) => chs.foldl (fun a c => viewScopedSlots c a) a) acc
  | _ => acc

private def templateParts (t : TemplateDecl) : CommandElabM (Ident × Array (TSyntax `shiefTmplClause)) := do
  let `(command| shief_template $n:ident $_ps:shiefTypeParam* where $cls:shiefTmplClause*) := t.stx
    | throwErrorAt t.stx "Shief: internal error: not a template"
  return (n, cls)

private def addTypeAbbrev (n : Name) (v : Expr) : CommandElabM Unit := liftCoreM do
  addAndCompile <| .defnDecl (mkDefinitionValEx n [] (mkSort Level.one) v (.abbrev) .safe [n])
  setReducibilityStatus n .reducible

private def templateTypes (t : TemplateDecl) (tys : Array Term) : CommandElabM (Array Expr) :=
  withEnableInfoTree false <|
  withScope (fun sc => { sc with currNamespace := t.ns, openDecls := t.opens }) <| liftTermElabM do
    let decls := t.params.map fun p => (p, fun (_ : Array Expr) => pure (mkSort Level.one))
    withLocalDeclsD decls fun xs => tys.mapM fun ty => do
      let e ← elabType ty
      synthesizeSyntheticMVarsNoPostponing
      return (← instantiateMVars e).abstract xs

private def inferParams (t : TemplateDecl) (propTys : Array (Name × Expr)) (givenVals : Array (Name × Term))
    (locals : Array (Name × Term)) (ref : Syntax) : CommandElabM (Array Expr) :=
  withEnableInfoTree false <| liftTermElabM do
    let ms ← t.params.mapM fun _ => mkFreshExprMVar (mkSort Level.one)
    let decls := locals.map fun (n, ty) => (n, fun (_ : Array Expr) => elabType ty)
    withLocalDeclsD decls fun _ => do
      for (p, e) in givenVals do
        let some (_, pty) := propTys.find? (·.1 == p) | continue
        unless pty.hasLooseBVars do continue
        let want := pty.instantiateRev ms
        let x ← elabTerm e want
        synthesizeSyntheticMVarsNoPostponing
        let got ← instantiateMVars (← inferType x)
        unless ← isDefEq want got do
          throwErrorAt e m!"Shief: prop '{p}' takes {want}, given {got}"
      ms.mapIdxM fun i m => do
        let v ← instantiateMVars m
        if v.hasMVar then
          throwErrorAt ref s!"Shief: can't tell '{t.params[i]!}' of <{t.fullName.componentsRev.head!}> from the props given"
        return v

/-- The only InfoTree pass over user expressions; later codegen runs with InfoTree disabled to avoid duplicates. -/
private partial def typecheckViewInfo (spec : CompSpec) (md : ModelDesc) : CommandElabM Unit := do
  let env ← getEnv
  let currNs ← getCurrNamespace
  let rec collectNode (scopes : Array (Name × Term)) (node : ViewNode) : CommandElabM (Array (TSyntax `Lean.Parser.Term.doSeqItem)) := do
    match node with
    | .text .. | .matchRef .. | .slot .. => return #[]
    | .splice e _ => return #[← `(Lean.Parser.Term.doSeqItem| let _ := $e)]
    | .showNode c chs _ =>
      let mut items := #[← `(Lean.Parser.Term.doSeqItem| let _ : Bool := $c)]
      for ch in chs do items := items ++ (← collectNode scopes ch)
      return items
    | .provide bs chs _ =>
      let mut items : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
      for (cid, e, _) in bs do
        let cref ← resolveContext cid
        pushConstInfo cid cref.fullName
        items := items.push (← `(Lean.Parser.Term.doSeqItem| let _ : $(← ctxTyTerm cref) := $e))
      for ch in chs do items := items ++ (← collectNode scopes ch)
      return items
    | .fill _ chs _ =>
      let mut items : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
      for ch in chs do items := items ++ (← collectNode scopes ch)
      return items
    | .scopedSlot _ args _ =>
      args.mapM fun (_, e) => `(Lean.Parser.Term.doSeqItem| let _ := $e)
    | .forNode each key? rvId svId chs _ =>
      let mut items : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
      let schema? : Option StoreSchema ←
        if each.raw.isIdent then
          match md.tables.find? (·.name == each.raw.getId) with
          | some t =>
            pushConstInfo each (md.fullName ++ t.name)
            pure (some t.schema)
          | none =>
            items := items.push (← `(Lean.Parser.Term.doSeqItem| let _ := $each))
            try some <$> arrayRowSchema (scopes ++ (← spec.locals)) each catch _ => pure none
        else
          items := items.push (← `(Lean.Parser.Term.doSeqItem| let _ := $each))
          try some <$> arrayRowSchema (scopes ++ (← spec.locals)) each catch _ => pure none
      if let some schema := schema? then
        let rowTy : Term := mkCIdent schema.fullName
        let innerScopes := scopes ++ #[(rvId.getId, rowTy), (svId.getId, (mkCIdent ``Shief.Runtime.SlotId : Term))]
        let mut bodyItems : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
        if let some k := key? then
          bodyItems := bodyItems.push (← `(Lean.Parser.Term.doSeqItem| let _ := $k))
        for ch in chs do bodyItems := bodyItems ++ (← collectNode innerScopes ch)
        items := items.push (← `(Lean.Parser.Term.doSeqItem|
          let _ := fun ($rvId : $rowTy) ($svId : Shief.Runtime.SlotId) => Id.run do
            $[$bodyItems]*
            pure ()))
      return items
    | .matchNode scrut cases _ =>
      let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
      for (pat, body, _) in cases do
        let mut bItems : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
        for ch in body do bItems := bItems ++ (← collectNode scopes ch)
        alts := alts.push (← `(Lean.Parser.Term.matchAltExpr|
          | $pat => Id.run do $[$bItems]* pure ()))
      return #[← `(Lean.Parser.Term.doSeqItem|
        let _ : Unit := match $scrut:term with $alts:matchAlt*)]
    | .elem tag attrs chs s tagStx closeTagStx =>
      let mut items : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
      let tmpl? ← if isCompTag tag then resolveTemplate? currNs (tagName tag) tagStx else pure none
      if let some t := tmpl? then
        unless tagStx.isMissing do
          if env.contains t.fullName then pushConstInfo tagStx t.fullName
        unless closeTagStx.isMissing do
          if env.contains t.fullName then pushConstInfo closeTagStx t.fullName
      for a in attrs do
        match a with
        | .staticAttr .. => pure ()
        | .dyn "" "ref" e _ _ =>
          if e.raw.isIdent && md.refs.any (·.2 == e.raw.getId) then
            pushConstInfo e (md.fullName ++ e.raw.getId)
        | .dyn _ _ e _ _ => items := items.push (← `(Lean.Parser.Term.doSeqItem| let _ := $e))
        | .event _ h _ _ _ => items := items.push (← `(Lean.Parser.Term.doSeqItem| let _ := $h))
      match tmpl? with
      | some t =>
        let (_, clauses) ← templateParts t
        let tProps : Array (Name × Term) := clauses.filterMap fun cl => match cl with
          | `(shiefTmplClause| prop $x:ident : $ty) => some (x.getId, ty)
          | _ => none
        let tSlots : Array (String × Array (Name × Term)) := clauses.filterMap fun cl => match cl with
          | `(shiefTmplClause| slot $x:ident $ps:shiefSlotParam*) =>
            some (if x.getId == `default then defaultSlot else x.getId.toString,
                  ps.filterMap fun p => match p with
                    | `(shiefSlotParam| ($pn:ident : $pt)) => some (pn.getId, pt)
                    | _ => none)
          | _ => none
        let vals? : Option (Array Expr) ←
          if t.params.isEmpty then pure (some #[])
          else try
            let propTys ← templateTypes t (tProps.map (·.2))
            let given := attrs.filterMap fun | .dyn "" k e _ _ => some (Name.mkSimple k, e) | _ => none
            some <$> inferParams t ((tProps.map (·.1)).zip propTys) given (scopes ++ (← spec.locals)) s
          catch _ => pure none
        let defaultScoped := tSlots.any (·.1 == defaultSlot)
        let checkSlotBody (slotName : String) (bodyNodes : Array ViewNode) : CommandElabM (Array (TSyntax `Lean.Parser.Term.doSeqItem)) := do
          match vals?, tSlots.find? (·.1 == slotName) with
          | some vals, some (_, argDecls) =>
            let argTys ← templateTypes t (argDecls.map (·.2))
            let instTys := argTys.map (·.instantiateRev vals)
            let mut argBinds : Array (Ident × Term) := #[]
            let mut innerScopes := scopes
            for ((an, _), tyExpr) in argDecls.zip instTys do
              let tyStx ← liftTermElabM <| PrettyPrinter.delab tyExpr
              argBinds := argBinds.push (mkIdent an, tyStx)
              innerScopes := innerScopes.push (an, tyStx)
            let mut bItems : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
            for ch in bodyNodes do bItems := bItems ++ (← collectNode innerScopes ch)
            let mut fnTerm ← `(Id.run do $[$bItems]* pure ())
            for (anId, tyStx) in argBinds.reverse do
              fnTerm ← `(fun ($anId : $tyStx) => $fnTerm)
            return #[← `(Lean.Parser.Term.doSeqItem| let _ := $fnTerm)]
          | _, _ =>
            let mut bItems : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
            for ch in bodyNodes do bItems := bItems ++ (← collectNode scopes ch)
            return bItems
        for ch in chs do
          match ch with
          | .fill n cs _ => items := items ++ (← checkSlotBody n cs)
          | c =>
            if defaultScoped then items := items ++ (← checkSlotBody defaultSlot #[c])
            else items := items ++ (← collectNode scopes c)
      | none =>
        for ch in chs do items := items ++ (← collectNode scopes ch)
      return items

  let mut allItems : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
  for (cref, e) in spec.provides do
    allItems := allItems.push (← `(Lean.Parser.Term.doSeqItem| let _ : $(← ctxTyTerm cref) := $e))
  for tr in spec.triggers do
    for tk in tr.triggers do
      match tk with
      | .change id =>
        if md.modelRs.any (·.name == id.getId) then
          allItems := allItems.push (← `(Lean.Parser.Term.doSeqItem| let _ := $id))
      | .posedge id | .negedge id =>
        if md.modelRs.any (·.name == id.getId) then
          allItems := allItems.push (← `(Lean.Parser.Term.doSeqItem| let _ : Bool := $id))
  allItems := allItems ++ (← collectNode #[] spec.view)
  if allItems.isEmpty then return

  -- Binders reuse each reactive's `shief_model` syntax so go-to-definition lands on its clause.
  let mut checkTerm ← `(Id.run do $[$allItems]* pure ())
  for r in md.modelRs.reverse do
    checkTerm ← `(fun ($(r.nameId) : $(r.ty)) => $checkTerm)
  let checkTerm2 ← `(term| open Shief in $checkTerm)
  liftTermElabM <| withOptions (fun o => o.setBool `linter.unusedVariables false) do
    discard <| elabTerm checkTerm2 none
    synthesizeSyntheticMVarsNoPostponing

private partial def shiftWalkTags (off : Nat) (w : WalkNode) : WalkNode :=
  { w with
    events := w.events.map fun (idx, t, mods) => (idx, t + off, mods)
    children := w.children.map (shiftWalkTags off) }

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2000 in
private def elabSpec (spec : CompSpec) : CommandElabM CompSig := do
  let stx := spec.stx
  let nameId := spec.nameId
  let manifest? := spec.manifest?
  let isUser := spec.isUser
  let fullName := spec.fullName

  unless isUser do
    elabCommand (← `(command| namespace $nameId:ident))
  try
    let compNs ← getCurrNamespace
    -- Before `elabModelDesc`: `ModelOut` references them.
    for (pn, fs) in spec.payloads do
      let binders ← fs.mapM fun (f, ty) =>
        `(Parser.Command.structSimpleBinder| $(mkIdent f):ident : $(mkCIdent ty))
      withEnableInfoTree false do
        elabCommand (← `(command| structure $(mkIdent pn):ident where $[$binders]*))

    let md : ModelDesc ← match spec.modelDesc? with
      | some m => pure m
      | none =>
        let md0 : ModelDesc := {
          fullName := compNs, stx,
          props := spec.props.filter (·.isModel),
          signals := spec.signals,
          memos := spec.memos.filter (·.isModel),
          tables := spec.tables.filter (·.isModel),
          events := spec.events,
          callbacks := spec.callbacks,
          ctxUses := spec.ctxUses,
          sharedUses := spec.sharedUses,
          vars := spec.vars,
          refs := spec.refs
        }
        withEnableInfoTree false <| elabModelDesc md0 (emitMarker := false)

    unless spec.actions.isEmpty do
      let fxNs := mkIdent `Shief
      withEnableInfoTree false do
        for a in spec.actions do
          let mut ty ← `($(mkIdent `ActionM) Unit)
          let mut body := a.body
          for (pn, pt) in a.params.reverse do
            ty ← `($pt → $ty)
            body ← `(fun ($(mkIdent pn) : $pt) => $body)
          elabCommand (← `(command| open $fxNs:ident in def $(mkIdent a.name):ident : $ty := $body))

    let resolve : Resolvers := {
      comp := fun ts cs n => findCompSig? compNs n ts cs
      event := fun ks n => do
        let some d := findEvent? (← getEnv) compNs n.toName | return none
        unless ks.isMissing do pushConstInfo ks d.fullName
        return some d.fullName
      ctx := fun cid => do
        try some <$> resolveContext cid catch _ => pure none }
    let cv ← lowerView resolve (spec.tables.map fun t => (t.name, t.schema)) spec.view spec.svgRoot

    for (refId, _) in cv.refs do
      unless md.refs.any (·.2 == refId.getId) do
        throwErrorAt refId s!"Shief: undeclared ref '{refId.getId}' (add `ref {refId.getId}` to `shief_model`)"

    let matchArmSigs : Array (Array CompSig) ← cv.matchViews.mapM fun mb => do
      let md' := spec.matchDecls[mb.matchIdx]!
      md'.arms.mapM fun arm => do
        let some s ← findCompSig? compNs arm.comp
          | throwErrorAt arm.stx s!"Shief: internal error: match arm '{arm.comp}' not found"
        pure s

    let staticRecs := cv.children.foldl (init := #[]) fun acc c =>
      (if c.sig.api.isAnonymous then acc else acc.push c.sig.fullName) ++ c.sig.staticRecs
    if staticRecs.contains fullName then
      throwErrorAt stx s!"Shief: <{nameId.getId}> renders itself outside a <For> or <Show>, which never ends"

    let effectiveCtx (ov : Array (CtxRef × Term)) (c : CtxRef) : Option Term :=
      match (ov.reverse.find? (·.1.id == c.id)) with
      | some (_, e) => some e
      | none => (spec.provides.find? (·.1.id == c.id)).map (·.2)

    let mut ctxNeeds : Array CtxRef := md.ctxUses.map (·.ref)
    let addCtxNeed (ov : Array (CtxRef × Term)) (c : CtxRef) (acc : Array CtxRef) : Array CtxRef :=
      if (effectiveCtx ov c).isSome || acc.any (·.id == c.id) then acc else acc.push c
    for ch in cv.children do
      for c in ch.sig.ctxNeeds do ctxNeeds := addCtxNeed ch.ctxOverrides c ctxNeeds
    for cl in cv.compLists do
      for c in cl.sig.ctxNeeds do ctxNeeds := addCtxNeed cl.ctxOverrides c ctxNeeds
    for mb in cv.matchViews, armSigs in matchArmSigs do
      for asig in armSigs do
        for c in asig.ctxNeeds do ctxNeeds := addCtxNeed mb.ctxOverrides c ctxNeeds
    if let some pre := spec.predeclared? then
      ctxNeeds := pre ++ ctxNeeds.filter fun c => !pre.any (·.id == c.id)

    let mut ctxWrites : Array CtxRef := (md.ctxUses.filter (·.isMut)).map (·.ref)
    let checkWrite (ov : Array (CtxRef × Term)) (c : CtxRef) (acc : Array CtxRef) : CommandElabM (Array CtxRef) := do
      if acc.any (·.id == c.id) then return acc
      match effectiveCtx ov c with
      | some e =>
        unless e.raw.isIdent && md.signals.any (·.name == e.raw.getId) do
          throwErrorAt e s!"Shief: a descendant writes context '{c.fullName}', so it must be provided by a signal"
        return acc
      | none => return acc.push c
    for ch in cv.children do
      for c in ch.sig.ctxWrites do ctxWrites ← checkWrite ch.ctxOverrides c ctxWrites
    for cl in cv.compLists do
      for c in cl.sig.ctxWrites do ctxWrites ← checkWrite cl.ctxOverrides c ctxWrites
    for mb in cv.matchViews, armSigs in matchArmSigs do
      for asig in armSigs do
        for c in asig.ctxWrites do ctxWrites ← checkWrite mb.ctxOverrides c ctxWrites

    let viewSlotProps := spec.props.filter (!·.isModel)
    let passThroughCtxs := ctxNeeds.filter fun c => !md.ctxUses.any (·.ref.id == c.id)
    let passThroughCtxRs : Array Reactive ← passThroughCtxs.mapM fun c => do
      pure { nameId := mkIdent (ctxHidden c), name := ctxHidden c, ty := ← ctxTyTerm c,
             field := ctxField c, bit := 0, isProp := true, isModel := false, stx }
    let viewMemos := spec.memos.filter (!·.isModel)
    let mut rs : Array Reactive := md.modelRs
    for r in viewSlotProps ++ passThroughCtxRs ++ viewMemos do
      rs := rs.push { r with bit := rs.size, isModel := false }
    let viewMemoRs := rs.filter fun r => !r.isModel && r.memo?.isSome
    let ctxReactive (c : CtxRef) : Reactive := (rs.find? (·.field == ctxField c)).get!
    let ctxValueFor (ov : Array (CtxRef × Term)) (c : CtxRef) : Term :=
      match effectiveCtx ov c with
      | some e => e
      | none => mkIdent (ctxReactive c).name

    let hoist (rtT : Term) (es : Array Term) : CommandElabM (Array (TSyntax `Lean.Parser.Term.doSeqItem)) := do
      let ids := es.foldl (fun acc e => collectSyntaxIdents e.raw acc) #[]
      rs.filterMapM fun r =>
        if ids.contains r.name then do
          let v ← readReactive rtT r
          some <$> `(Lean.Parser.Term.doSeqItem| let $(mkIdent r.name) := $v)
        else pure none

    withEnableInfoTree false do
      for (c, e) in spec.provides do
        let cty ← ctxTyTerm c
        withReactiveLocals rs do
          let tyE ← elabType cty
          discard <| elabTermEnsuringType e tyE
          synthesizeSyntheticMVarsNoPostponing
      let allOverrides : Array (CtxRef × Term) :=
        (cv.children.map (·.ctxOverrides) ++ cv.compLists.map (·.ctxOverrides) ++
         cv.matchViews.map (·.ctxOverrides)).flatten
      for (c, e) in allOverrides do
        let cty ← ctxTyTerm c
        withReactiveLocals rs do
          let tyE ← elabType cty
          discard <| elabTermEnsuringType e tyE
          synthesizeSyntheticMVarsNoPostponing

    let mut shellOps : Array ShellOp := #[]
    for b in cv.shellBindings do
      let vals ← b.exprs.mapM fun e => match b.plan with
        | .pick .. => pure (e, Shape.bool)
        | _ => wireValue rs e
      let b := match b.sink, b.plan, vals[0]? with
        | .attr k, .val, some (_, .bool) =>
          if isBoolHtmlAttr k then { b with sink := .boolAttr k } else b
        | _, _, _ => b
      shellOps := shellOps.push { binding := b, vals, mask := b.exprs.foldl (fun m e => m ||| depMask rs e) 0 }

    let mut compTables : Array (TableDecl × CompListBinding) := #[]
    for t in spec.tables do
      let compsFor := cv.compLists.filter (·.tableName == t.name)
      let some cl := compsFor[0]? | throwErrorAt t.stx s!"Shief: table '{t.name}' must be rendered by a <For>"
      if compsFor.size > 1 then
        throwErrorAt t.stx s!"Shief: table '{t.name}' must be rendered by exactly one <For>"
      compTables := compTables.push (t, cl)

    let mut listProps : Array (Array ListProp) := #[]
    let mut nSel := 0
    for (t, cl) in compTables do
      let mut lps : Array ListProp := #[]
      for e0 in cl.props.map (·.2) ++ cl.sig.ctxNeeds.map (ctxValueFor cl.ctxOverrides) do
        let (fields, usesSlot, bare?) := rowSlotRefs cl.rowVar cl.slotVar e0
        for f in fields do
          unless t.schema.fields.any (·.name == f) do
            throwErrorAt e0 s!"Shief: unknown field '{f}' on store '{t.schema.shortName}'"
        let sel? := (matchSelector? cl.slotVar e0).filter fun k =>
          let (kf, ks, kb) := rowSlotRefs cl.rowVar cl.slotVar k
          kf.isEmpty && !ks && kb.isNone
        match sel? with
        | some k =>
          lps := lps.push { expr := e0, sel? := some (k, nSel) }
          nSel := nSel + 1
        | none => lps := lps.push { expr := ⟨renameRowFields cl.rowVar e0.raw⟩, fields, usesSlot,
                                    usesRow := bare?.isSome }
      listProps := listProps.push lps

    -- Only reactive triggers get an `fx_j` slot; mount/unmount-only ones need none.
    let mut edgeRs : Array Reactive := #[]
    let mut trigPlans : Array (Mask × Array (Nat × Bool) × Option Nat) := #[]
    let mut numFx : Nat := 0
    for tr in spec.triggers do
      let mut cm : Mask := 0
      let mut edges : Array (Nat × Bool) := #[]
      for tk in tr.triggers do
        let (id, kind) := match tk with
          | .change id => (id, 0)
          | .posedge id => (id, 1)
          | .negedge id => (id, 2)
        let some r := rs.find? (·.name == id.getId)
          | throwErrorAt id s!"Shief: unknown reactive '{id.getId}' in `on` trigger"
        if isUser && r.isModel then pushConstInfo id (compNs ++ r.name)
        if kind == 0 then
          cm := cm ||| bitOf r
        else
          let eIdx ← match edgeRs.findIdx? (·.name == r.name) with
            | some i => pure i
            | none =>
              let i := edgeRs.size
              edgeRs := edgeRs.push r
              pure i
          let isPos := kind == 1
          unless edges.any (fun (i, p) => i == eIdx && p == isPos) do
            edges := edges.push (eIdx, isPos)
      let fxIdx? ← if tr.isReactive then
          let i := numFx; numFx := numFx + 1; pure (some i)
        else pure none
      trigPlans := trigPlans.push (cm, edges, fxIdx?)
    let hasReactiveTriggers := numFx > 0

    -- Local tags: callbacks are 1 .. cbCount (matching `Callback.mk tag`), then DOM handlers up to `ownTags`.
    let cbCount := md.callbacks.size
    let ownTags := cbCount + cv.handlers.size
    let mut childOffsets : Array Nat := #[]
    let mut nextTag := ownTags
    for c in cv.children do
      childOffsets := childOffsets.push nextTag
      nextTag := nextTag + c.sig.handlerCount
    let mut listOffsets : Array Nat := #[]
    for _ in compTables do
      listOffsets := listOffsets.push nextTag
      nextTag := nextTag + 1
    let mut matchOffsets : Array (Nat × Nat) := #[]
    for armSigs in matchArmSigs do
      let w := armSigs.foldl (fun acc s => max acc s.handlerCount) 0
      matchOffsets := matchOffsets.push (nextTag, w)
      nextTag := nextTag + w

    let usesShared := !md.sharedUses.isEmpty ||
      cv.children.any (·.sig.usesShared) ||
      compTables.any (·.2.sig.usesShared) ||
      (matchArmSigs.flatten).any (·.usesShared)
    let isLeaf := cv.children.isEmpty && spec.tables.isEmpty && cv.matchViews.isEmpty &&
      spec.triggers.isEmpty && cv.frags.isEmpty && !usesShared
    let stateless := isLeaf && md.signals.isEmpty && md.memos.isEmpty && viewMemoRs.isEmpty &&
      md.vars.isEmpty && md.refs.isEmpty && spec.provides.isEmpty && rs.size ≤ 32

    let sig : CompSig := {
      fullName, handlerCount := nextTag
      props := (md.props ++ viewSlotProps).map (·.name)
      events := md.events.map fun e => (e.name, e.payloadConst?)
      ctxNeeds, ctxWrites, stateless, staticRecs, usesShared
    }
    let childTypes := (cv.children.map (·.sig.fullName) ++ compTables.map (·.2.sig.fullName) ++
                       (matchArmSigs.flatten).map (·.fullName)).foldl
      (fun acc n => if acc.contains n then acc else acc.push n) #[]
    let tmplOps (k : Nat) : Array ShellOp := shellOps.filter (·.binding.tmpl == k)
    let recWordsOf (ops : Array ShellOp) : Nat × Nat := ops.foldl (fun (a, b) op => op.vals.foldl (fun (a, b) (_, sh) =>
      let (x, y) := sh.words; (a + x, b + y)) (a, b)) (0, 0)
    let mut recWrites : Array Term := #[]
    for op in tmplOps 0 do
      recWrites := recWrites ++ (← valueWrites (← `(st)) rs op)
    let (recU32, recF64) := recWordsOf (tmplOps 0)
    let shiftTmpl (t : CompiledTemplate) : CompiledTemplate :=
      if cbCount == 0 then t else { t with root := shiftWalkTags cbCount t.root }
    let desc : CompDesc := {
      sig, children := childTypes
      js := { events := cv.events, shell := shiftTmpl cv.shellTmpl, frags := cv.frags.map shiftTmpl, css := spec.styles
              bindings := shellOps.map fun op => {
                tmpl := op.binding.tmpl
                slotOffset := op.binding.slotOffset, sink := op.binding.sink, plan := op.binding.plan
                shapes := op.vals.map (·.2) } }
    }
    modifyEnv (shiefCompExt.addEntry · desc)

    -- InfoTree stays enabled here so go-to-definition works in trigger and callback bodies.
    let fxNs := mkIdent `Shief
    let am := mkIdent `ActionM
    let mId := mkIdent `Model
    for tr in spec.triggers, k in [:spec.triggers.size] do
      let trId := mkIdent (Name.mkSimple s!"shiefTrigger_{k}")
      if tr.onUnmount then
        elabCommand (← `(command|
          open $fxNs:ident in
          def $trId:ident (m : $mId) : BaseIO Unit := do
            let ((), _) ← ($(tr.body) : $am Unit) m
            pure ()))
      else
        elabCommand (← `(command|
          open $fxNs:ident in
          def $trId:ident (m : $mId) : BaseIO (Shief.EffectOut $mId) := Shief.runEffect $(tr.body) m))
    for cb in md.callbacks, k in [:md.callbacks.size] do
      let some (_, h) := spec.cbBindings.find? (·.1 == cb.name)
        | throwErrorAt cb.nameId s!"Shief: callback '{cb.name}' is declared in `shief_model` but has no `on {cb.name} := ...` binding in `shief_view`"
      let cbFn := mkIdent (Name.mkSimple s!"shiefCb_{k}")
      match cb.payload with
      | some ty =>
        elabCommand (← `(command|
          open $fxNs:ident in
          @[inline] def $cbFn:ident (v : $ty) : $am Unit := Shief.PayloadHandler.deliver $h v))
      | none =>
        elabCommand (← `(command|
          open $fxNs:ident in
          @[inline] def $cbFn:ident : $am Unit := ($h : $am Unit)))

    withEnableInfoTree false do
      let st := mkIdent `State
      let iLink := mkIdent `shiefLink
      let iFlush := mkIdent `shiefFlush
      let iDispatch := mkIdent `shiefDispatch
      let iUnmount := mkIdent `shiefUnmount
      let iBubble := mkIdent `shiefBubble
      let iRef := mkIdent `gStateRef
      let iInit := mkIdent `shiefLeanInit
      let iDisp := mkIdent `shiefLeanDispatchEvent
      let sub ← u64Lit subBit
      let childFn (s : CompSig) (f : Name) : Ident := mkCIdent (s.apiNs ++ f)
      let kidFn (s : CompSig) (f : Name) : CommandElabM Term :=
        `($(mkCIdent (``Shief.Collection.Kid ++ f)) ($(childFn s `shiefKid) ()))
      let propsMk (s : CompSig) : Ident := mkCIdent (s.fullName ++ `Props ++ `mk)
      let fragArg (baseT a : Term) : CommandElabM Term := do
        match (List.range cv.frags.size).find? (fun k => a.raw.isIdent && a.raw.getId == fragLocal k) with
        | some k => `(($baseT + $(lit cv.fragRoots[k]!)))
        | none => pure a
      let childState (s : CompSig) : Ident := childFn s `State
      let childField (i : Nat) : Ident := mkIdent (Name.mkSimple s!"child_{i}")
      let tblField (t : TableDecl) : Ident := mkIdent (fld "tbl_" t.name)
      let domField (t : TableDecl) : Ident := mkIdent (fld "tblDom_" t.name)
      let colsTy (t : TableDecl) : Ident := mkCIdent (t.rowTy ++ `Columns)
      let rowTy (t : TableDecl) : Ident := mkCIdent t.rowTy
      let instTy (s : CompSig) : CommandElabM Term :=
        if s.stateless then `(Unit) else `($(childState s))

      if spec.predeclared?.isNone then
        elabCommand (← `(command|
          initialize $iLink:ident : IO.Ref Shief.Runtime.Link ← IO.mkRef {}))

      let mut outCtors : Array (TSyntax ``Lean.Parser.Command.ctor) :=
        #[← `(Lean.Parser.Command.ctor| | $(mkIdent `shiefNone):ident)]
      for e in md.events do
        outCtors := outCtors.push (← match e.payload with
          | some ty => `(Lean.Parser.Command.ctor| | $(mkIdent e.name):ident (v : $ty))
          | none => `(Lean.Parser.Command.ctor| | $(mkIdent e.name):ident))
      for c in ctxNeeds do
        outCtors := outCtors.push (← `(Lean.Parser.Command.ctor|
          | $(mkIdent (Name.mkSimple s!"ctx_{c.id}")):ident (v : $(← ctxTyTerm c))))
      if spec.predeclared?.isNone then
        elabCommand (← `(command| inductive $(mkIdent `Out):ident where $[$outCtors]*))

      let mut fields : Array (TSyntax ``Parser.Command.structSimpleBinder) := #[
        ← `(Parser.Command.structSimpleBinder| model : $mId := default),
        ← `(Parser.Command.structSimpleBinder| pBase : UInt32 := 0),
        ← `(Parser.Command.structSimpleBinder| dirty : UInt64 := 0),
        ← `(Parser.Command.structSimpleBinder| outbox : Array $(mkIdent `Out) := #[])]
      for r in rs.filter (!·.isModel) do
        fields := fields.push (← `(Parser.Command.structSimpleBinder| $(mkIdent r.field):ident : $(r.ty) := default))
      for (t, cl) in compTables do
        if t.isModel then
          fields := fields.push (← `(Parser.Command.structSimpleBinder|
            $(domField t):ident : Shief.Collection.TableDom $(← instTy cl.sig) := default))
        else
          fields := fields.push (← `(Parser.Command.structSimpleBinder|
            $(tblField t):ident : Shief.Collection.KeyedComps $(colsTy t) $(← instTy cl.sig) := default))
      for c in cv.children, i in [:cv.children.size] do
        fields := fields.push (← `(Parser.Command.structSimpleBinder| $(childField i):ident : $(childState c.sig) := default))
      for mi in [:cv.matchViews.size] do
        let msTy := mkIdent (Name.mkSimple s!"MatchState_{mi}")
        let mut mCtors : Array (TSyntax ``Lean.Parser.Command.ctor) :=
          #[← `(Lean.Parser.Command.ctor| | $(mkIdent `empty):ident)]
        for asig in matchArmSigs[mi]!, j in [:matchArmSigs[mi]!.size] do
          mCtors := mCtors.push (← `(Lean.Parser.Command.ctor|
            | $(mkIdent (Name.mkSimple s!"arm_{j}")):ident (s : $(childState asig))))
        elabCommand (← `(command| inductive $msTy:ident where $[$mCtors]* deriving Inhabited))
        fields := fields.push (← `(Parser.Command.structSimpleBinder|
          $(mkIdent (Name.mkSimple s!"match_{mi}")):ident : $msTy := .empty))
      for k in [:nSel] do
        fields := fields.push (← `(Parser.Command.structSimpleBinder|
          $(mkIdent (Name.mkSimple s!"selPrev_{k}")):ident : UInt32 := Shief.Runtime.INVALID_ID))
      for k in [:numFx] do
        fields := fields.push (← `(Parser.Command.structSimpleBinder|
          $(mkIdent (Name.mkSimple s!"fx_{k}")):ident : Shief.Handle := {}))
      for j in [:edgeRs.size] do
        fields := fields.push (← `(Parser.Command.structSimpleBinder|
          $(mkIdent (Name.mkSimple s!"edge_{j}")):ident : Bool := false))
      if usesShared then
        fields := fields.push (← `(Parser.Command.structSimpleBinder| sharedVer : UInt64 := 0))

      elabCommand (← `(command| structure $st:ident where $[$fields]* deriving Inhabited))

      -- Order must match `sig.props ++ sig.ctxNeeds`.
      let orderedPropRs : Array Reactive :=
        (md.props.map fun r => (rs.find? (·.name == r.name)).get!) ++
        (viewSlotProps.map fun r => (rs.find? (·.name == r.name)).get!) ++
        (ctxNeeds.map ctxReactive)
      if spec.predeclared?.isNone then
        elabCommand (← propsCmd (orderedPropRs.map fun r => (r.field, r.ty)))

      let modelPropRs := orderedPropRs.filter (·.isModel)
      let viewPropRs := orderedPropRs.filter (!·.isModel)
      let mut setMBody ← `(m)
      for r in modelPropRs.reverse do
        let f := mkIdent r.field
        let b ← u64Lit (bitOf r)
        setMBody ← `(let m := if m.$f == p.$f then m else { m with $f:ident := p.$f, dirty := m.dirty ||| $b }; $setMBody)
      let mut setVBody ← `(rt)
      for r in viewPropRs.reverse do
        let f := mkIdent r.field
        let b ← u64Lit (bitOf r)
        setVBody ← `(let rt := if rt.$f == p.$f then rt else { rt with $f:ident := p.$f, dirty := rt.dirty ||| $b }; $setVBody)
      let setPropsFull ← if modelPropRs.isEmpty then pure setVBody else
        `(let m := rt.model; let rt := { rt with model := default }; let m := $setMBody; let rt := { rt with model := m }; $setVBody)
      elabCommand (← `(command|
        @[inline] def $(mkIdent `shiefSetProps):ident (rt : $st) (p : $(mkIdent `Props)) : $st := $setPropsFull))

      elabCommand (← `(command|
        @[inline] def $iBubble:ident (m : $(mkIdent `Out)) (rt : $st) : $st :=
          let ob := rt.outbox
          let rt := { rt with outbox := #[] }
          { rt with outbox := ob.push m }))

      if md.hasModelOut then
        let mut liftAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) :=
          #[← `(Lean.Parser.Term.matchAltExpr| | $(mkIdent (`ModelOut ++ `shiefNone)) => $(mkIdent (`Out ++ `shiefNone)))]
        for e in md.events do
          liftAlts := liftAlts.push (← match e.payload with
            | some _ => `(Lean.Parser.Term.matchAltExpr| | $(mkIdent (modelOutEvent e.name)) v => $(mkIdent (outEvent e.name)) v)
            | none => `(Lean.Parser.Term.matchAltExpr| | $(mkIdent (modelOutEvent e.name)) => $(mkIdent (outEvent e.name))))
        for cu in md.ctxUses.filter (·.isMut) do
          liftAlts := liftAlts.push (← `(Lean.Parser.Term.matchAltExpr|
            | $(mkIdent (modelOutCtx cu.ref)) v => $(mkIdent (outCtx cu.ref)) v))
        elabCommand (← `(command|
          @[inline] def $(mkIdent `shiefLiftOut):ident (o : $(mkIdent `ModelOut)) : $(mkIdent `Out) :=
            match o with $liftAlts:matchAlt*))
        elabCommand (← `(command|
          @[inline] def $(mkIdent `shiefRunModel):ident (act : $am Unit) (rt : $st) : BaseIO (Unit × $st) := do
            let m := rt.model
            let rt := { rt with model := default }
            let ((), m) ← act m
            let mob := m.outbox
            if mob.isEmpty then
              return ((), { rt with model := m })
            else
              let m := { m with outbox := #[] }
              let mut ob := rt.outbox
              let rt := { rt with outbox := #[] }
              for o in mob do ob := ob.push ($(mkIdent `shiefLiftOut) o)
              return ((), { rt with model := m, outbox := ob })))
      else
        elabCommand (← `(command|
          @[inline] def $(mkIdent `shiefRunModel):ident (act : $am Unit) (rt : $st) : BaseIO (Unit × $st) := do
            let m := rt.model
            let rt := { rt with model := default }
            let ((), m) ← act m
            return ((), { rt with model := m })))

      let propBit (i : Nat) : Nat := 1 <<< min i 31
      let vtName (t : TableDecl) : Ident := mkIdent (Name.mkSimple s!"shiefVt_{t.name}")
      let itName (t : TableDecl) : Ident := mkIdent (Name.mkSimple s!"shiefTbl_{t.name}")
      for (t, cl) in compTables, li in [:compTables.size] do
        let cs := cl.sig
        let lps := listProps[li]!
        let sT ← `(s)
        let rd := colsRead t.schema (← `(cols)) (← `(i))
        let lets ← hoist (← `(rt)) (lps.filterMap fun lp => if lp.sel?.isNone then some lp.expr else none)
        let args ← lps.mapM fun lp => match lp.sel? with
          | some (_, k) => `(($sT == rt.$(mkIdent (Name.mkSimple s!"selPrev_{k}")):ident))
          | none => listPropAt cl.rowVar cl.slotVar lp rd sT
        let propsFn := mkIdent (t.name ++ Name.mkSimple "props✝")
        elabCommand (← `(command|
          @[inline] def $propsFn:ident (rt : $st) (cols : $(colsTy t)) (i s : UInt32) : $(mkCIdent (cs.fullName ++ `Props)) :=
            Id.run do
              $[$lets]*
              pure ($(mkCIdent (cs.fullName ++ `Props ++ `mk)) $args*)))
        let mut fbBody ← `((0 : UInt32))
        for sf in t.schema.fields, k in [:t.schema.fields.size] do
          let pb := (List.range lps.size).foldl (init := 0) fun m i =>
            if lps[i]!.sel?.isNone && lps[i]!.reads sf.name then m ||| propBit i else m
          if pb != 0 then
            fbBody ← `($fbBody ||| (if fb &&& $(lit (1 <<< k)) != 0 then ($(lit pb) : UInt32) else 0))
        if t.isModel then
          let tf := tblField t
          let df := domField t
          let mk := mkCIdent (if cs.stateless then ``Shief.Collection.ViewTable.stateless else ``Shief.Collection.ViewTable.stateful)
          elabCommand (← `(command|
            @[macro_inline] def $(vtName t):ident :
                Shief.Collection.ViewTable $st $(colsTy t) $(← instTy cs) $(mkCIdent (cs.fullName ++ `Out)) :=
              $mk
                (fun rt => rt.model.$tf)
                (fun rt td => let m := rt.model; let rt := { rt with model := default }; { rt with model := { m with $tf:ident := td } })
                (fun rt => rt.$df)
                (fun rt dom dirty => { rt with $df:ident := dom, dirty := if dirty then rt.dirty ||| $sub else rt.dirty })
                ($(childFn cs `shiefKid) ()) $propsFn (fun fb => $fbBody)))
        else
          let tf := tblField t
          let mk := mkCIdent (if cs.stateless then ``Shief.Collection.Table.stateless else ``Shief.Collection.Table.stateful)
          elabCommand (← `(command|
            @[macro_inline] def $(itName t):ident :
                Shief.Collection.Table $st $(colsTy t) $(← instTy cs) $(mkCIdent (cs.fullName ++ `Out)) :=
              $mk (fun rt => rt.$tf) (fun rt kc m => { rt with $tf:ident := kc, dirty := if m then rt.dirty ||| $sub else rt.dirty })
                ($(childFn cs `shiefKid) ()) $propsFn (fun fb => $fbBody)))
          if let some m := t.show? then
            let r := (rs.find? (·.name == m)).get!
            elabCommand (← `(command|
              def $(mkIdent (t.name ++ `toggle)):ident (rt : $st) : BaseIO (Unit × $st) :=
                if $(← readReactive (← `(rt)) r) then Shief.Collection.Table.push $(itName t) {} rt
                else Shief.Collection.Table.clear $(itName t) rt))
          if let some (src, key?) := t.each? then
            let r := (rs.find? (·.name == src)).get!
            let srcVal ← readReactive (← `(rt)) r
            let body ← match key? with
              | some kf => `(Shief.Collection.Table.setAll $(itName t) $srcVal $kf rt)
              | none => `(Shief.Collection.Table.setAllIndexed $(itName t) $srcVal rt)
            elabCommand (← `(command| def $(mkIdent (t.name ++ `sync)):ident (rt : $st) : BaseIO (Unit × $st) := $body))

      let pbT ← `(pb)
      let baseT ← `(base)
      elabCommand (← `(command| def $(mkIdent `shiefRecord):ident (st : $st) : BaseIO Unit :=
        $(← doSeq recWrites)))

      let fromProps (body : Term) : CommandElabM Term :=
        orderedPropRs.foldrM (init := body) fun r b => `(let $(mkIdent r.name) := p.$(mkIdent r.field); $b)
      if stateless then
        let mut writes : Array Term := #[]
        for op in tmplOps 0 do
          writes := writes ++ (← valueWrites (← `(st)) #[] op)
        elabCommand (← `(command| @[inline] def $(mkIdent `shiefRecordP):ident (p : $(mkIdent `Props)) : BaseIO Unit :=
          $(← fromProps (← doSeq writes))))
        let mut patches : Array Term := #[]
        for op in shellOps, k in [:shellOps.size] do
          if op.mask == 0 then continue
          let t ← patchTerm (← `(st)) pbT baseT #[] k op
          patches := patches.push (← `(if (mask &&& $(← u64Lit op.mask)) != 0 then $t else pure ()))
        elabCommand (← `(command|
          @[inline] def $(mkIdent `shiefPatch):ident (base pb : UInt32) (mask : UInt64) (p : $(mkIdent `Props)) : BaseIO Unit :=
            $(← fromProps (← doSeq patches))))

      let mut matchDeps : Array Mask := #[]
      for mb in cv.matchViews, mi in [:cv.matchViews.size] do
        let md' := spec.matchDecls[mb.matchIdx]!
        let armSigs := matchArmSigs[mi]!
        let (mOff, _) := matchOffsets[mi]!
        let msTy := mkIdent (Name.mkSimple s!"MatchState_{mi}")
        let unmFn := mkIdent (Name.mkSimple s!"shiefMatchUnmount_{mi}")
        let dirtyFn := mkIdent (Name.mkSimple s!"shiefMatchDirty_{mi}")
        let flushFn := mkIdent (Name.mkSimple s!"shiefMatchFlush_{mi}")
        let syncFn := mkIdent (Name.mkSimple s!"shiefMatchSync_{mi}")
        let mut unmAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) :=
          #[← `(Lean.Parser.Term.matchAltExpr| | .empty => pure ())]
        let mut dirtyAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) :=
          #[← `(Lean.Parser.Term.matchAltExpr| | .empty => false)]
        let mut flushAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) :=
          #[← `(Lean.Parser.Term.matchAltExpr| | .empty => pure .empty)]
        let mut syncAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
        let mut mDep : Mask := depMask rs md'.scrut
        for arm in md'.arms, asig in armSigs, j in [:md'.arms.size] do
          let ctor := mkIdent (Name.mkSimple s!"arm_{j}")
          let unm ← kidFn asig `unmount
          let dirty ← kidFn asig `dirty
          let fl ← kidFn asig `flush
          let setP ← kidFn asig `setProps
          let kid ← `($(childFn asig `shiefKid) ())
          unmAlts := unmAlts.push (← `(Lean.Parser.Term.matchAltExpr| | .$ctor:ident c => $unm c detach))
          dirtyAlts := dirtyAlts.push (← `(Lean.Parser.Term.matchAltExpr| | .$ctor:ident c => $dirty c))
          flushAlts := flushAlts.push (← `(Lean.Parser.Term.matchAltExpr|
            | .$ctor:ident c => do
              let c ← if force || $dirty c then ($fl c) else pure c
              pure (.$ctor:ident c)))
          let mut propArgs : Array Term := #[]
          for v in arm.patVars do
            propArgs := propArgs.push (mkIdent v)
          for (_, e) in arm.passes do
            mDep := mDep ||| depMask rs e
            propArgs := propArgs.push (← withReactives (← `(rt)) rs (← fragArg (← `(rt.model.base.raw)) e))
          for c in asig.ctxNeeds do
            let ce := ctxValueFor mb.ctxOverrides c
            mDep := mDep ||| depMask rs ce
            propArgs := propArgs.push (← withReactives (← `(rt)) rs ce)
          let pTerm ← `($(propsMk asig) $propArgs*)
          syncAlts := syncAlts.push (← `(Lean.Parser.Term.matchAltExpr|
            | $(arm.pat) => do
              let p := $pTerm
              (match ms with
              | .$ctor:ident c => do
                let c := $setP c p
                let c ← if $dirty c then ($fl c) else pure c
                pure (.$ctor:ident c)
              | other => do
                ($unmFn:ident other true)
                let c ← Shief.Collection.Kid.mount $kid Shief.Runtime.NodeId.none
                  ⟨rt.model.base.raw + $(lit mb.slotOffset)⟩ (rt.model.hBase + $(lit mOff)) p
                pure (.$ctor:ident c))))
        matchDeps := matchDeps.push mDep
        elabCommand (← `(command|
          def $unmFn:ident (ms : $msTy) (detach : Bool) : BaseIO Unit :=
            match ms with $unmAlts:matchAlt*))
        elabCommand (← `(command|
          @[inline] def $dirtyFn:ident (ms : $msTy) : Bool :=
            match ms with $dirtyAlts:matchAlt*))
        elabCommand (← `(command|
          def $flushFn:ident (ms : $msTy) (force : Bool) : BaseIO $msTy :=
            match ms with $flushAlts:matchAlt*))
        let scrutT ← withReactives (← `(rt)) rs md'.scrut
        elabCommand (← `(command|
          def $syncFn:ident (rt : $st) (ms : $msTy) : BaseIO $msTy :=
            match $scrutT:term with $syncAlts:matchAlt*))

      let mut unmItems : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
      if isLeaf then
        unmItems := unmItems.push (← `(Lean.Parser.Term.doSeqItem|
          if detach then Shief.Runtime.OpBuf.removeNode rt.model.base))
        unmItems := unmItems.push (← `(Lean.Parser.Term.doSeqItem|
          Shief.Runtime.OpBuf.releaseNodes rt.model.base $(lit cv.shellTmpl.stride)))
      else
        unmItems := unmItems.push (← `(Lean.Parser.Term.doSeqItem|
          if detach then Shief.Runtime.OpBuf.removeNode rt.model.base))
        for tr in spec.triggers, k in [:spec.triggers.size] do
          if tr.onUnmount then
            let trId := mkIdent (Name.mkSimple s!"shiefTrigger_{k}")
            unmItems := unmItems.push (← `(Lean.Parser.Term.doSeqItem| ($trId:ident rt.model)))
        for k in [:numFx] do
          let fxf := mkIdent (Name.mkSimple s!"fx_{k}")
          unmItems := unmItems.push (← `(Lean.Parser.Term.doSeqItem|
            if (rt.$fxf).id != 0 then Shief.Runtime.Host.cancel (rt.$fxf).id))
        for c in cv.children, i in [:cv.children.size] do
          let unm ← kidFn c.sig `unmount
          let cf := childField i
          unmItems := unmItems.push (← `(Lean.Parser.Term.doSeqItem| ($unm rt.$cf false)))
        for (t, _) in compTables do
          if t.isModel then
            unmItems := unmItems.push (← `(Lean.Parser.Term.doSeqItem| Shief.Collection.ViewTable.release $(vtName t) rt))
          else
            unmItems := unmItems.push (← `(Lean.Parser.Term.doSeqItem| Shief.Collection.Table.release $(itName t) rt))
        for mi in [:cv.matchViews.size] do
          let unmFn := mkIdent (Name.mkSimple s!"shiefMatchUnmount_{mi}")
          let mf := mkIdent (Name.mkSimple s!"match_{mi}")
          unmItems := unmItems.push (← `(Lean.Parser.Term.doSeqItem| ($unmFn:ident rt.$mf false)))
        unmItems := unmItems.push (← `(Lean.Parser.Term.doSeqItem|
          Shief.Runtime.OpBuf.releaseNodes rt.model.base $(lit cv.shellTmpl.stride)))
      elabCommand (← `(command|
        def $iUnmount:ident (rt : $st) (detach : Bool) : BaseIO Unit := do
          $[$unmItems]*
          pure ()))

      let cur := mkIdent `cur
      let curT : Term := cur
      let mut flushItems : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
      if usesShared then
        flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
          let shiefGv ← Shief.Shared.getGlobalVersion))
        flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
          let shiefSharedChanged := shiefGv != ($cur).sharedVer))
        if !md.sharedUses.isEmpty then
          let mut pullItems : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
          for (sd, fds) in md.sharedUses do
            for (_, fd) in fds do
              let r := (rs.find? (·.name == fd.name)).get!
              let f := mkIdent r.field
              let b ← u64Lit (bitOf r)
              let sAcc := mkCIdent (sd.fullName ++ fd.name)
              pullItems := pullItems.push (← `(Lean.Parser.Term.doSeqItem| let v ← ($sAcc).get))
              pullItems := pullItems.push (← `(Lean.Parser.Term.doSeqItem|
                if v != ($cur).model.$f then
                  let m := ($cur).model
                  $cur:ident := { $cur with model := default }
                  $cur:ident := { $cur with model := { m with $f:ident := v } }
                  mask := mask ||| $b))
          flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
            if shiefSharedChanged then
              $[$pullItems]*
              $cur:ident := { $cur with sharedVer := shiefGv }))
        else
          flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
            if shiefSharedChanged then
              $cur:ident := { $cur with sharedVer := shiefGv }))

      unless md.memoOrder.isEmpty do
        flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem| let m := ($cur).model))
        flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem| $cur:ident := { $cur with model := default }))
        flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem| let (m, mask') := $(mkIdent `shiefFlushModelMemos) m mask))
        flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem| $cur:ident := { $cur with model := m }))
        flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem| mask := mask'))
      for m in viewMemoRs do
        let dm := depMask rs m.memo?.get!
        if dm == 0 then continue
        let f := mkIdent m.field
        let mb ← u64Lit (bitOf m)
        let body ← withReactives curT rs m.memo?.get!
        flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
          if $(← maskTest dm) then
            let v : $(m.ty) := $body
            if v != ($cur).$f then
              $cur:ident := { $cur with $f:ident := v }
              mask := mask ||| $mb))
      for op in shellOps, k in [:shellOps.size] do
        if op.mask == 0 then continue
        let t ← patchTerm curT pbT baseT rs k op
        flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
          if $(← maskTest op.mask) then ($t:term)))
      for c in cv.children, i in [:cv.children.size] do
        let cf := childField i
        let es := c.props.map (·.2) ++ c.sig.ctxNeeds.map (ctxValueFor c.ctxOverrides)
        let dm := es.foldl (fun m e => m ||| depMask rs e) 0
        let dirty ← kidFn c.sig `dirty
        let flush ← kidFn c.sig `flush
        let setP ← if dm == 0 then pure #[] else do
          let vals ← es.mapM fun e => do withReactives curT rs (← fragArg (← `(base)) e)
          let setProps ← kidFn c.sig `setProps
          pure #[← `(Lean.Parser.Term.doSeqItem|
            if $(← maskTest dm) then c := $setProps c ($(propsMk c.sig) $vals*))]
        let baseCond ← if dm == 0 then `($dirty ($cur).$cf) else `($(← maskTest dm) || $dirty ($cur).$cf)
        let cond ← if c.sig.usesShared then `(shiefSharedChanged || $baseCond) else pure baseCond
        let flushCond ← if c.sig.usesShared then `(shiefSharedChanged || $dirty c) else `($dirty c)
        flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
          if $cond then
            let mut c := ($cur).$cf
            $cur:ident := { $cur with $cf:ident := default }
            $[$setP]*
            if $flushCond then c ← ($flush c)
            $cur:ident := { $cur with $cf:ident := c }))
      for (t, _) in compTables, li in [:compTables.size] do
        let (tSlotFn, tAllFn, tblId) :=
          if t.isModel then (mkCIdent ``Shief.Collection.ViewTable.touchSlot, mkCIdent ``Shief.Collection.ViewTable.touchAll, vtName t)
          else (mkCIdent ``Shief.Collection.Table.touchSlot, mkCIdent ``Shief.Collection.Table.touchAll, itName t)
        let mut anyDm : Mask := 0
        let mut bits : Array Term := #[]
        for lp in listProps[li]!, i in [:listProps[li]!.size] do
          let bitT ← `(($(lit (propBit i)) : UInt32))
          match lp.sel? with
          | some (key, k) =>
            let dm := depMask rs key
            if dm == 0 then continue
            let lets ← hoist curT #[key]
            let selF := mkIdent (Name.mkSimple s!"selPrev_{k}")
            flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
              if $(← maskTest dm) then
                $[$lets]*
                let v : UInt32 := $key
                let p := ($cur).$selF
                if v != p then
                  $cur:ident := { $cur with $selF:ident := v }
                  $cur:ident := $tSlotFn $tblId ⟨v⟩ $bitT ($tSlotFn $tblId ⟨p⟩ $bitT $cur)))
          | none =>
            let dm := depMask rs lp.expr
            if dm == 0 then continue
            anyDm := anyDm ||| dm
            bits := bits.push (← `(if $(← maskTest dm) then $bitT else 0))
        unless anyDm == 0 do
          let all ← bits.foldlM (fun acc b => `($acc ||| $b)) (← `((0 : UInt32)))
          flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
            if $(← maskTest anyDm) then $cur:ident := $tAllFn $tblId $all $cur))
      for t in spec.tables do
        let (src, act) := match t.show?, t.each? with
          | some m, _ => (m, `toggle)
          | none, some (src, _) => (src, `sync)
          | none, none => (.anonymous, .anonymous)
        if src.isAnonymous then continue
        let r := (rs.find? (·.name == src)).get!
        flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
          if $(← maskTest (bitOf r)) then
            let ((), c) ← $(mkIdent (t.name ++ act)):ident $cur
            $cur:ident := c))
      for (t, cl) in compTables do
        if t.isModel then
          flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
            $cur:ident ← Shief.Collection.ViewTable.sync $(vtName t) $cur))
          if cl.sig.usesShared then
            flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
              if shiefSharedChanged then
                $cur:ident ← Shief.Collection.ViewTable.flushAll $(vtName t) $cur))
        else
          flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
            $cur:ident ← Shief.Collection.Table.flushDirty $(itName t) $cur))
          if cl.sig.usesShared then
            flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
              if shiefSharedChanged then
                $cur:ident ← Shief.Collection.Table.flushAll $(itName t) $cur))
      for mi in [:cv.matchViews.size] do
        let mf := mkIdent (Name.mkSimple s!"match_{mi}")
        let dirtyFn := mkIdent (Name.mkSimple s!"shiefMatchDirty_{mi}")
        let flushFn := mkIdent (Name.mkSimple s!"shiefMatchFlush_{mi}")
        let syncFn := mkIdent (Name.mkSimple s!"shiefMatchSync_{mi}")
        let armUsesShared := matchArmSigs[mi]!.any (·.usesShared)
        let dm := matchDeps[mi]!
        let flushCond ← if armUsesShared then `(shiefSharedChanged || $dirtyFn:ident ($cur).$mf) else `($dirtyFn:ident ($cur).$mf)
        let forceArg ← if armUsesShared then `(shiefSharedChanged) else `(false)
        if dm == 0 then
          flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
            if $flushCond then
              let ms := ($cur).$mf
              $cur:ident := { $cur with $mf:ident := .empty }
              let ms ← $flushFn:ident ms $forceArg
              $cur:ident := { $cur with $mf:ident := ms }))
        else
          flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
            if $(← maskTest dm) then
              let ms := ($cur).$mf
              $cur:ident := { $cur with $mf:ident := .empty }
              let ms ← $syncFn:ident $cur ms
              let ms ← if $forceArg then $flushFn:ident ms true else pure ms
              $cur:ident := { $cur with $mf:ident := ms }
            else if $flushCond then
              let ms := ($cur).$mf
              $cur:ident := { $cur with $mf:ident := .empty }
              let ms ← $flushFn:ident ms $forceArg
              $cur:ident := { $cur with $mf:ident := ms }))

      let iFlushStep := mkIdent `shiefFlushStep
      if !hasReactiveTriggers then
        elabCommand (← `(command|
          def $iFlush:ident (rt : $st) : BaseIO $st := do
            let pb := rt.pBase
            let base := rt.model.base.raw
            let mut $cur:ident := rt
            let mut mask := rt.dirty ||| rt.model.dirty
            $[$flushItems]*
            let m := ($cur).model
            $cur:ident := { $cur with model := default }
            return { $cur with model := { m with dirty := 0 }, dirty := 0 }))
      else
        let mut edgeSyncItems : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
        for r in edgeRs, j in [:edgeRs.size] do
          let ef := mkIdent (Name.mkSimple s!"edge_{j}")
          let oldId := mkIdent (Name.mkSimple s!"edgeOld_{j}")
          let curId := mkIdent (Name.mkSimple s!"edgeCur_{j}")
          let rd ← readReactive curT r
          edgeSyncItems := edgeSyncItems.push (← `(Lean.Parser.Term.doSeqItem| let $oldId:ident : Bool := ($cur).$ef))
          edgeSyncItems := edgeSyncItems.push (← `(Lean.Parser.Term.doSeqItem| let $curId:ident : Bool := $rd))
          edgeSyncItems := edgeSyncItems.push (← `(Lean.Parser.Term.doSeqItem| $cur:ident := { $cur with $ef:ident := $curId }))
        let mut trigItems : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
        for k in [:spec.triggers.size] do
          let (cm, edges, fxIdx?) := trigPlans[k]!
          let some fi := fxIdx? | continue
          let mut condParts : Array Term := #[]
          if cm != 0 then
            condParts := condParts.push (← maskTest cm)
          for (eIdx, isPos) in edges do
            let oldId := mkIdent (Name.mkSimple s!"edgeOld_{eIdx}")
            let curId := mkIdent (Name.mkSimple s!"edgeCur_{eIdx}")
            condParts := condParts.push (← if isPos then `(!$oldId && $curId) else `($oldId && !$curId))
          if condParts.isEmpty then continue
          let cond ← condParts.extract 1 condParts.size |>.foldlM (init := condParts[0]!) fun acc c => `($acc || $c)
          let fxf := mkIdent (Name.mkSimple s!"fx_{fi}")
          let trId := mkIdent (Name.mkSimple s!"shiefTrigger_{k}")
          trigItems := trigItems.push (← `(Lean.Parser.Term.doSeqItem|
            if $cond then
              let prev := ($cur).$fxf
              if prev.id != 0 then Shief.Runtime.Host.cancel prev.id
              let m := ($cur).model
              $cur:ident := { $cur with model := default, $fxf:ident := {} }
              let ⟨h, m⟩ ← ($trId:ident m)
              $cur:ident := { $cur with model := m, $fxf:ident := h }))
        elabCommand (← `(command|
          def $iFlushStep:ident (runTrigs : Bool) : Nat → $st → BaseIO $st
            | 0, rt => pure { rt with model := { rt.model with dirty := 0 }, dirty := 0 }
            | fuel + 1, rt => do
              let pb := rt.pBase
              let base := rt.model.base.raw
              let mut $cur:ident := rt
              let mut mask := rt.dirty ||| rt.model.dirty
              $[$flushItems]*
              let m := ($cur).model
              $cur:ident := { $cur with model := default }
              $cur:ident := { $cur with model := { m with dirty := 0 }, dirty := 0 }
              $[$edgeSyncItems]*
              if runTrigs then
                $[$trigItems]*
                if ($cur).dirty != 0 || ($cur).model.dirty != 0 then ($iFlushStep:ident true fuel $cur) else pure $cur
              else
                pure $cur))
        elabCommand (← `(command|
          @[inline] def $iFlush:ident (rt : $st) : BaseIO $st := $iFlushStep true 4 rt))

      let mut modelInitArgs : Array Term := #[← `(baseRaw), ← `(hBase)]
      for (_, rn) in md.refs do
        let off := (cv.refs.find? (·.1.getId == rn)).map (·.2) |>.getD 0
        modelInitArgs := modelInitArgs.push (← `(Shief.Runtime.NodeId.mk (baseRaw + $(lit off))))
      for r in md.modelRs.filter (·.isProp) do
        modelInitArgs := modelInitArgs.push (← `(p.$(mkIdent r.field)))
      let mut mountItems : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[
        ← `(Lean.Parser.Term.doSeqItem| let shiefM := $(mkIdent `shiefInitModel) $modelInitArgs*)]
      for r in md.modelRs do
        mountItems := mountItems.push (← `(Lean.Parser.Term.doSeqItem| let $(mkIdent r.name) := shiefM.$(mkIdent r.field)))
      for r in rs.filter fun r => !r.isModel && r.isProp do
        mountItems := mountItems.push (← `(Lean.Parser.Term.doSeqItem| let $(mkIdent r.name) := p.$(mkIdent r.field)))
      for m in viewMemoRs do
        mountItems := mountItems.push (← `(Lean.Parser.Term.doSeqItem| let $(mkIdent m.name) : $(m.ty) := $(m.memo?.get!)))

      let mut stateVals : Array Term := #[← `(shiefM), ← `(link.patchBase), ← `(0), ← `(#[])]
      for r in rs.filter (!·.isModel) do stateVals := stateVals.push (mkIdent r.name)
      for (t, cl) in compTables, li in [:compTables.size] do
        let anchor ← match cl.anchorSlotOffset with
          | some a => `(Shief.Runtime.NodeId.mk (baseRaw + $(lit a)))
          | none => `(Shief.Runtime.NodeId.none)
        if t.isModel then
          stateVals := stateVals.push (← `(Shief.Collection.TableDom.empty
            (Shief.Runtime.NodeId.mk (baseRaw + $(lit cl.parentSlotOffset))) $anchor
            (hBase + $(lit (listOffsets[li]! + 1)))))
        else
          stateVals := stateVals.push (← `(Shief.Collection.KeyedComps.empty (Row := $(rowTy t))
            (Shief.Runtime.NodeId.mk (baseRaw + $(lit cl.parentSlotOffset))) $anchor
            (hBase + $(lit (listOffsets[li]! + 1)))))
      for _ in cv.children do stateVals := stateVals.push (← `(default))
      for _ in [:cv.matchViews.size] do stateVals := stateVals.push (← `(.empty))
      for lps in listProps do
        for lp in lps do
          if let some (key, _) := lp.sel? then stateVals := stateVals.push (← `(($key : UInt32)))
      for _ in [:numFx] do stateVals := stateVals.push (← `(({} : Shief.Handle)))
      for r in edgeRs do stateVals := stateVals.push (← `(($(mkIdent r.name) : Bool)))
      if usesShared then stateVals := stateVals.push (← `((0 : UInt64)))

      let mut restItems : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
      unless cv.frags.isEmpty do
        restItems := restItems.push (← `(Lean.Parser.Term.doSeqItem| let link ← ST.Ref.get $iLink))
      for _ in cv.frags, k in [:cv.frags.size] do
        let ops := tmplOps (k + 1)
        let (u, f) := recWordsOf ops
        let mut items : Array Term := #[← `(Shief.Runtime.OpBuf.mountHead ⟨(link.tmplBase + $(lit (k + 1))).toUInt16⟩
            Shief.Runtime.NodeId.none Shief.Runtime.NodeId.none 1 0 st.model.base st.model.hBase $(lit u) $(lit f))]
        for op in ops do items := items ++ (← valueWrites (← `(st)) rs op)
        items := items.push (← `(Shief.Runtime.OpBuf.mountEnd))
        restItems := restItems.push (← `(Lean.Parser.Term.doSeqItem| $(← doSeq items):term))
      for c in cv.children, i in [:cv.children.size] do
        let args ← (c.props.map (·.2) ++ c.sig.ctxNeeds.map (ctxValueFor c.ctxOverrides)).mapM fun e => do
          withReactives (← `(st)) rs (← fragArg (← `(st.model.base.raw)) e)
        restItems := restItems.push (← `(Lean.Parser.Term.doSeqItem|
          let st := { st with $(childField i):ident := ← (Shief.Collection.Kid.mount ($(childFn c.sig `shiefKid) ())
            Shief.Runtime.NodeId.none ⟨st.model.base.raw + $(lit c.slotOffset)⟩ (st.model.hBase + $(lit childOffsets[i]!))
            ($(propsMk c.sig) $args*)) }))
      for t in spec.tables do
        if let some m := t.show? then
          let r := (rs.find? (·.name == m)).get!
          restItems := restItems.push (← `(Lean.Parser.Term.doSeqItem|
            let st ← if $(← readReactive (← `(st)) r) then
                (do let ((), st) ← $(mkIdent (t.name ++ `toggle)):ident st; pure st)
              else pure st))
        if t.each?.isSome then
          restItems := restItems.push (← `(Lean.Parser.Term.doSeqItem|
            let st ← (do let ((), st) ← $(mkIdent (t.name ++ `sync)):ident st; pure st)))
      for mi in [:cv.matchViews.size] do
        let mf := mkIdent (Name.mkSimple s!"match_{mi}")
        let syncFn := mkIdent (Name.mkSimple s!"shiefMatchSync_{mi}")
        restItems := restItems.push (← `(Lean.Parser.Term.doSeqItem|
          let st := { st with $mf:ident := ← ($syncFn:ident st .empty) }))

      let mut initHookItems : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
      if usesShared then
        if hasReactiveTriggers then
          initHookItems := initHookItems.push (← `(Lean.Parser.Term.doSeqItem| let st ← $iFlushStep:ident false 1 st))
        else
          initHookItems := initHookItems.push (← `(Lean.Parser.Term.doSeqItem| let st ← $iFlush:ident st))
      for tr in spec.triggers, k in [:spec.triggers.size] do
        if tr.onMount then
          let trId := mkIdent (Name.mkSimple s!"shiefTrigger_{k}")
          match trigPlans[k]!.2.2 with
          | some fi =>
            let fxf := mkIdent (Name.mkSimple s!"fx_{fi}")
            initHookItems := initHookItems.push (← `(Lean.Parser.Term.doSeqItem|
              let st ← (do
                let m := st.model
                let st := { st with model := default }
                let ⟨h, m⟩ ← ($trId:ident m)
                pure { st with model := m, $fxf:ident := h })))
          | none =>
            initHookItems := initHookItems.push (← `(Lean.Parser.Term.doSeqItem|
              let st ← (do
                let m := st.model
                let st := { st with model := default }
                let ⟨_, m⟩ ← ($trId:ident m)
                pure { st with model := m })))
      if !initHookItems.isEmpty then
        initHookItems := initHookItems.push (← `(Lean.Parser.Term.doSeqItem|
          let st ← (do
            let st := { st with outbox := #[] }
            if st.dirty != 0 || st.model.dirty != 0 then $iFlush:ident st else pure st)))

      elabCommand (← `(command|
        @[inline] def $(mkIdent `shiefInit):ident (baseRaw hBase : UInt32) (link : Shief.Runtime.Link) (p : $(mkIdent `Props))
            : $st := Id.run do
          $[$mountItems]*
          return ⟨$[$stateVals],*⟩))
      elabCommand (← `(command|
        def $(mkIdent `shiefRest):ident (st : $st) : BaseIO $st := do
          $[$restItems]*
          $[$initHookItems]*
          return st))

      let mT : Term := mkIdent `shiefMsg
      let runM := mkIdent `shiefRunModel
      let deliverChain (ov : Array (CtxRef × Term)) (cs : CompSig) (evs : Array (Nat × Term)) : CommandElabM (Option Term) := do
        let ctor (n : Name) : Ident := mkCIdent (cs.fullName ++ n)
        let vT : Term := mkIdent `shiefV
        let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
        for (en, payload?) in cs.events, idx in [:cs.events.size] do
          let hasPayload := payload?.isSome
          let arm ← match evs.find? (·.1 == idx) with
            | some (_, h) =>
              if hasPayload then `($runM (Shief.PayloadHandler.deliver $h $vT) rt)
              else `($runM ($h : $am Unit) rt)
            | none => `(pure ((), rt))
          alts := alts.push (← if hasPayload
            then `(Lean.Parser.Term.matchAltExpr| | $(ctor (outEvent en)) $(mkIdent `shiefV) => $arm)
            else `(Lean.Parser.Term.matchAltExpr| | $(ctor (outEvent en)) => $arm))
        for c in cs.ctxNeeds do
          let arm ← match effectiveCtx ov c with
            | some e =>
              match (if e.raw.isIdent then md.signals.find? (·.name == e.raw.getId) else none) with
              | some s => `($runM ($(mkIdent s.name).set $vT) rt)
              | none => `(pure ((), rt))
            | none => `(pure ((), $iBubble ($(mkIdent (outCtx c)) $vT) rt))
          alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $(ctor (outCtx c)) $(mkIdent `shiefV) => $arm))
        if alts.isEmpty then return none
        alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $(ctor (`Out ++ `shiefNone)) => pure ((), rt)))
        return some (← `(match $mT:term with $alts:matchAlt*))

      let deliverLoop (d : Term) : CommandElabM Term := do
        `(do
          let mut rt := rt
          for $(mkIdent `shiefMsg):ident in msgs do
            let ((), rt') ← $d:term
            rt := rt'
          pure ((), rt))

      let mut arms : Array (Nat × Nat × Term) := #[]
      for (t, cl) in compTables.reverse, li in (List.range compTables.size).reverse do
        let off := listOffsets[li]!
        let deliver ← deliverChain cl.ctxOverrides cl.sig cl.events
        let sv := mkIdent cl.slotVar
        let tail ← match deliver with
          | none => `(let _ := r; pure ((), rt))
          | some d => do
            let dl ← deliverLoop d
            `(match r with
            | none => pure ((), rt)
            | some msgs =>
              if msgs.isEmpty then pure ((), rt) else
              let $sv:ident : Shief.Runtime.SlotId := Shief.Runtime.SlotId.mk s
              $dl)
        let dispCall ← if t.isModel then `(Shief.Collection.ViewTable.dispatchSlot $(vtName t) ⟨s⟩ rt)
          else `(Shief.Collection.Table.dispatchSlot $(itName t) ⟨s⟩ rt)
        arms := arms.push (off + 1, off + 1, ← `(do
            let s ← Shief.Runtime.In.routeNext
            let (r, rt) ← ($dispCall:term)
            $tail:term))

      for mb in cv.matchViews.reverse, mi in (List.range cv.matchViews.size).reverse do
        let (off, w) := matchOffsets[mi]!
        if w == 0 then continue
        let md' := spec.matchDecls[mb.matchIdx]!
        let armSigs := matchArmSigs[mi]!
        let mf := mkIdent (Name.mkSimple s!"match_{mi}")
        let mut mAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) :=
          #[← `(Lean.Parser.Term.matchAltExpr| | .empty => pure ((), rt))]
        for arm in md'.arms, asig in armSigs, j in [:md'.arms.size] do
          let ctor := mkIdent (Name.mkSimple s!"arm_{j}")
          let deliver ← deliverChain mb.ctxOverrides asig arm.events
          let tail ← match deliver with
            | none => `(let _ := msgs; pure ((), rt))
            | some d => do
              let dl ← deliverLoop d
              `(if msgs.isEmpty then pure ((), rt) else $dl)
          let (dispatch, takeOut, dirty) := (← kidFn asig `dispatch, ← kidFn asig `takeOut, ← kidFn asig `dirty)
          mAlts := mAlts.push (← `(Lean.Parser.Term.matchAltExpr|
            | .$ctor:ident c => do
              let ((), c) ← ($dispatch (tag - $(lit off)) c)
              let (msgs, c) := $takeOut c
              let d := $dirty c
              let rt := { rt with $mf:ident := .$ctor:ident c, dirty := if d then rt.dirty ||| $sub else rt.dirty }
              $tail:term))
        arms := arms.push (off + 1, off + w, ← `(do
            let ms := rt.$mf
            let rt := { rt with $mf:ident := .empty }
            (match ms with $mAlts:matchAlt*)))

      for c in cv.children.reverse, i in (List.range cv.children.size).reverse do
        if c.sig.handlerCount == 0 then continue
        let off := childOffsets[i]!
        let cf := childField i
        let deliver ← deliverChain c.ctxOverrides c.sig c.events
        let tail ← match deliver with
          | none => `(let _ := msgs; pure ((), rt))
          | some d => do
            let dl ← deliverLoop d
            `(if msgs.isEmpty then pure ((), rt) else $dl)
        let (dispatch, takeOut, dirty) := (← kidFn c.sig `dispatch, ← kidFn c.sig `takeOut, ← kidFn c.sig `dirty)
        arms := arms.push (off + 1, off + c.sig.handlerCount, ← `(do
            let c := rt.$cf
            let rt := { rt with $cf:ident := default }
            let ((), c) ← ($dispatch (tag - $(lit off)) c)
            let (msgs, c) := $takeOut c
            let d := $dirty c
            let rt := { rt with $cf:ident := c, dirty := if d then rt.dirty ||| $sub else rt.dirty }
            $tail:term))

      for cb in md.callbacks, k in [:md.callbacks.size] do
        let cbFn := mkIdent (Name.mkSimple s!"shiefCb_{k}")
        let arm ← match cb.payload with
          | some ty => `(do let shiefPayload : $ty ← Shief.HostRepr.read; ($runM:ident ($cbFn shiefPayload) rt))
          | none => `($runM $cbFn rt)
        arms := arms.push (cb.tag, cb.tag, arm)

      for hb in cv.handlers.reverse do
        let actualTag := cbCount + hb.tag
        let arm ← `($runM (Shief.EventHandler.dispatch $(hb.expr) (Shief.Event.read $(mkCIdent hb.event))) rt)
        arms := arms.push (actualTag, actualTag, arm)

      let sorted := arms.qsort (·.1 < ·.1)
      let none ← `(pure ((), rt))
      let body ← tagSearch sorted none 0 sorted.size
      elabCommand (← `(command|
        open $fxNs:ident in
        def $iDispatch:ident (tag : UInt32) (rt : $st) : BaseIO (Unit × $st) := $body))

      let leafT ← if isLeaf then `(true) else `(false)
      let kidT ← `({
        link := ST.Ref.get $iLink
        info := fun link => { tmpl := ⟨link.tmplBase.toUInt16⟩, stride := $(lit cv.shellTmpl.stride)
                              recU32 := $(lit recU32), recF64 := $(lit recF64), leaf := $leafT }
        init := $(mkIdent `shiefInit), record := $(mkIdent `shiefRecord), rest := $(mkIdent `shiefRest), setProps := $(mkIdent `shiefSetProps)
        flush := $iFlush, dispatch := $iDispatch, unmount := $iUnmount
        takeOut := fun c => (c.outbox, { c with outbox := #[] })
        dirty := fun c => c.dirty != 0 || c.model.dirty != 0 })
      let kidTy ← `(Shief.Collection.Kid $st $(mkIdent `Props) $(mkIdent `Out))
      let kidT ← if !stateless then pure kidT else `({ ($kidT : $kidTy) with
        recordP := $(mkIdent `shiefRecordP), patch := $(mkIdent `shiefPatch)
        release := fun base d => do
          if d then Shief.Runtime.OpBuf.removeNode ⟨base⟩
          Shief.Runtime.OpBuf.releaseNodes ⟨base⟩ $(lit cv.shellTmpl.stride) })
      elabCommand (← `(command|
        set_option compiler.extract_closed false in
        @[inline] def $(mkIdent `shiefKid):ident (_ : Unit) : $kidTy := $kidT))

      if let some mstr := manifest? then
        let envNow ← getEnv
        let rootDesc := ((shiefCompExt.getState envNow).reverse.find? (·.sig.fullName == fullName)).getD desc
        let linked ← match link envNow rootDesc with
          | .ok l => pure l
          | .error e => throwErrorAt stx e
        let host ← match linkHost envNow linked with
          | .ok h => pure h
          | .error e => throwErrorAt stx e
        try writeManifestFile mstr.getString linked host (← getMainModule).toString
        catch e => throwErrorAt mstr m!"Shief: failed to write manifest: {e.toMessageData}"
        let mut initItems : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
        for l in linked do
          let ref := mkCIdent (l.desc.sig.fullName ++ `shiefLink)
          initItems := initItems.push (← `(Lean.Parser.Term.doSeqItem|
            ST.Ref.set $ref ⟨$(lit l.patchBase), $(lit l.tmplBase)⟩))
        let defaults : Array Term ← ctxNeeds.mapM ctxDefaultTerm
        elabCommand (← `(command| initialize $iRef:ident : IO.Ref $st:ident ← IO.mkRef default))
        let sharedFlushT ← if usesShared then
            `(Lean.Parser.Term.doSeqItem| Shief.Shared.flushAll)
          else `(Lean.Parser.Term.doSeqItem| pure ())
        elabCommand (← `(command|
          @[export $(mkIdent `shief_lean_init):ident]
          def $iInit:ident (rootNodeId : UInt32) : BaseIO Unit := do
            $[$initItems]*
            $sharedFlushT:doSeqItem
            let st ← Shief.Collection.Kid.mount ($(mkIdent `shiefKid) ()) ⟨rootNodeId⟩ Shief.Runtime.NodeId.none 0
              ($(mkIdent `Props.mk) $defaults*)
            ST.Ref.set $iRef st
            Shief.Runtime.OpBuf.flush))
        elabCommand (← `(command|
          @[export $(mkIdent `shief_lean_dispatch_event):ident]
          def $iDisp:ident (_tag : UInt32) : BaseIO Unit := do
            let rt ← ST.Ref.swap $iRef default
            let ((), rt) ← ($iDispatch (← Shief.Runtime.In.levelTag) rt)
            $sharedFlushT:doSeqItem
            let rt := { rt with outbox := #[] }
            let rt ← ($iFlush rt)
            ST.Ref.set $iRef rt
            Shief.Runtime.OpBuf.flush))
    return sig
  finally
    unless isUser do
      elabCommand (← `(command| end $nameId:ident))

private def recSym (fullName : Name) (f : String) : String := s!"shief_rec_{fullName.hash}_{f}"

private def declareErased (spec : CompSpec) (sig : CompSig) : CommandElabM Unit := do
  withEnableInfoTree false do
    let mut ctors : Array (TSyntax ``Lean.Parser.Command.ctor) :=
      #[← `(Lean.Parser.Command.ctor| | $(mkIdent `shiefNone):ident)]
    for e in spec.events do
      ctors := ctors.push (← match e.payload with
        | some ty => `(Lean.Parser.Command.ctor| | $(mkIdent e.name):ident (v : $ty))
        | none => `(Lean.Parser.Command.ctor| | $(mkIdent e.name):ident))
    for c in sig.ctxNeeds do
      ctors := ctors.push (← `(Lean.Parser.Command.ctor|
        | $(mkIdent (Name.mkSimple s!"ctx_{c.id}")):ident (v : $(← ctxTyTerm c))))
    elabCommand (← `(command| inductive $(mkIdent `Out):ident where $[$ctors]*))
    let ctxPropFs ← sig.ctxNeeds.mapM fun c => do pure (ctxField c, ← ctxTyTerm c)
    elabCommand (← propsCmd (spec.props.map (fun r => (r.field, r.ty)) ++ ctxPropFs))
    elabCommand (← `(command| initialize $(mkIdent `shiefLink):ident : IO.Ref Shief.Runtime.Link ← IO.mkRef {}))
    let kidTy ← `(Shief.Collection.Kid Shief.Collection.AnyState $(mkIdent `Props) $(mkIdent `Out))
    elabCommand (← `(command| namespace $(mkIdent `shiefRec):ident))
    elabCommand (← `(command| abbrev $(mkIdent `State):ident : Type := Shief.Collection.AnyState))
    let ext (f : String) (ty : Term) : CommandElabM Unit := do
      elabCommand (← `(command|
        @[extern $(Syntax.mkStrLit (recSym sig.fullName f)):str] opaque $(mkIdent (Name.mkSimple s!"{f}✝")):ident : $ty))
    ext "kid" (← `(Unit → $kidTy))
    ext "init" (← `(UInt32 → UInt32 → Shief.Runtime.Link → $(mkIdent `Props) → Shief.Collection.AnyState))
    ext "dispatch" (← `(UInt32 → Shief.Collection.AnyState → BaseIO (Unit × Shief.Collection.AnyState)))
    elabCommand (← `(command| @[inline] def $(mkIdent `shiefKid):ident (u : Unit) : $kidTy :=
      { $(mkIdent (Name.mkSimple "kid✝")) u with
        init := $(mkIdent (Name.mkSimple "init✝")), dispatch := $(mkIdent (Name.mkSimple "dispatch✝")) }))
    elabCommand (← `(command| end $(mkIdent `shiefRec):ident))

private def defineErased (sig : CompSig) : CommandElabM Unit := do
  withEnableInfoTree false do
    let real (n : Name) : Ident := mkCIdent (sig.fullName ++ n)
    let any ← `(Shief.Collection.AnyState)
    let impl (f : String) (ty body : Term) : CommandElabM Unit := do
      elabCommand (← `(command|
        @[export $(mkIdent (Name.mkSimple (recSym sig.fullName f))):ident]
        unsafe def $(mkIdent (`_root_ ++ sig.fullName ++ `shiefRec ++ Name.mkSimple s!"impl✝{f}")):ident : $ty := $body))
    impl "kid" (← `(Unit → Shief.Collection.Kid $any $(real `Props) $(real `Out))) (← `(fun _ => unsafeCast ($(real `shiefKid) ())))
    impl "init" (← `(UInt32 → UInt32 → Shief.Runtime.Link → $(real `Props) → $any))
      (← `(fun b h l p => unsafeCast ($(real `shiefInit) b h l p)))
    impl "dispatch" (← `(UInt32 → $any → BaseIO (Unit × $any)))
      (← `(fun t s => do let ((), c) ← ($(real `shiefDispatch) t (unsafeCast s)); pure ((), unsafeCast c)))

private partial def renameArgs (args : Array Name) (v : Name) (stx : Syntax) : Syntax :=
  match stx with
  | .ident _ _ val _ => if args.contains val.getRoot then mkIdentFrom stx (v ++ val) else stx
  | .node info kind args' => .node info kind (args'.map (renameArgs args v))
  | s => s

private def argVar : Name := Name.mkSimple "arg✝"

private structure ScopedUse where
  slot     : String
  comp     : Name
  args     : Array Name
  passes   : Array (Name × Name × Term)
  events   : Array EventDecl
  handlers : Array Term

private def contentComponent (parent : CompSpec) (scopes : Array (Name × Name × TableDecl)) (genName : Name) (slot : String)
    (args : Array (Name × Expr)) (body : Array ViewNode) (ref : Syntax) : CommandElabM (CompSpec × ScopedUse) := do
  let genFull := (← getCurrNamespace) ++ genName
  let mut fields : Array StoreField := #[]
  for (x, ty) in args, i in [:args.size] do
    let n := genFull ++ Name.mkSimple s!"arg✝{i}"
    addTypeAbbrev n ty
    fields := fields.push { name := x, ty := n }
  let schema : StoreSchema := { fullName := ``Unit, shortName := genName, fields }
  let body := body.map (ViewNode.mapTerms (renameArgs (args.map (·.1)) argVar))
  let prop (n : Name) (ty : Term) : Reactive :=
    { nameId := mkIdent n, name := n, ty, field := fld "sig_" n, bit := 0, isProp := true, isModel := true, stx := ref }
  let mut scopeProps : Array (Reactive × Term) := #[]
  let ident (n : Name) : Term := mkIdent n
  for (rv, sv, tbl) in scopes do
    for f in tbl.schema.fields do
      scopeProps := scopeProps.push (prop (rowFieldLocal rv f.name) (mkCIdent f.ty), ident (rv ++ f.name))
    scopeProps := scopeProps.push (prop (rowAllLocal rv) (mkCIdent tbl.rowTy), ident rv)
    scopeProps := scopeProps.push (prop sv (mkCIdent ``Shief.Runtime.SlotId), ident sv)
  let body := body.map (ViewNode.mapTerms (handlers := false) fun stx =>
    scopes.foldl (fun s (rv, _, _) => renameRowFields rv s) stx)
  let parent := { parent with props := parent.props ++ scopeProps.map (·.1) }
  let b := match body with
    | #[b@(.elem tag ..)] => if isCompTag tag then wrapNodes parent.svgRoot body ref else b
    | _ => wrapNodes parent.svgRoot body ref
  let slotT ← `((Shief.Runtime.SlotId.mk 0))
  let outerLocals : Array (Name × Term) := scopes.foldl (init := #[]) fun acc (rv, sv, tbl) =>
    acc ++ #[(rv, (mkCIdent tbl.rowTy : Term)), (sv, (mkCIdent ``Shief.Runtime.SlotId : Term))]
  let (view, g) ← (rowNode b).run {
    parent, tbl := .anonymous, schema, rowVar := argVar, slotVar := Name.mkSimple "argSlot✝", slotT, genFull, outerLocals }
  let mut props : Array Reactive := #[]
  for f in g.fields do
    let some sf := schema.findField? f | throwErrorAt ref s!"Shief: unknown slot value '{f}'"
    props := props.push (prop (rowFieldLocal argVar f) (mkCIdent sf.ty))
  let rs := parent.props ++ parent.sharedReactives ++ parent.signals ++ parent.memos
  let mut passes : Array (Name × Name × Term) := #[]
  for n in g.reactives, i in [:g.reactives.size] do
    let some r := rs.find? (·.name == n) | continue
    let tyN := genFull ++ Name.mkSimple s!"pass✝{i}"
    let ty ← withEnableInfoTree false <| liftTermElabM do
      let e ← elabType r.ty
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    addTypeAbbrev tyN ty
    props := props.push (prop n (mkCIdent tyN))
    let v : Term := ((scopeProps.find? (·.1.name == n)).map (·.2)).getD (mkIdent n)
    passes := passes.push (n, tyN, v)
  let spec : CompSpec := {
    stx := ref, fullName := genFull, nameId := mkIdent genName, isUser := false, props, events := g.events
    actions := g.actions, ctxUses := g.ctxs, view, svgRoot := parent.svgRoot, payloads := g.payloads }
  return (spec, { slot, comp := genFull, args := g.fields, passes, events := g.events
                  handlers := g.handlers.map (·.2) })

private def passProp (slot : String) (r : Name) : Name := Name.mkSimple s!"pass✝{slot}✝{r}"
private def outEventOf (slot : String) (k : Nat) : Name := Name.mkSimple s!"out✝{slot}✝{k}"
private def fwdActionOf (slot : String) (k : Nat) : Name := Name.mkSimple s!"fwd✝{slot}✝{k}"

private partial def plumbInstance (spec : CompSpec) (uses : Array ScopedUse) : CommandElabM CompSpec := do
  let str (n : Name) : String := n.toString (escape := false)
  let mut props := spec.props
  let mut events := spec.events
  let mut actions := spec.actions
  for u in uses do
    for (r, tyN, _) in u.passes do
      props := props.push { nameId := mkIdent (passProp u.slot r), name := passProp u.slot r,
                            ty := mkCIdent tyN, field := fld "sig_" (passProp u.slot r),
                            bit := 0, isProp := true, isModel := true, stx := spec.stx }
    for e in u.events, k in [:u.events.size] do
      let out := outEventOf u.slot k
      events := events.push { nameId := mkIdent out, name := out, payload := e.payload }
      let emit := mkIdent (out ++ `emit)
      let v := Name.mkSimple "v✝"
      actions := actions.push <| ← match e.payload with
        | some p => do pure { name := fwdActionOf u.slot k, params := #[(v, p)], body := ← `($emit:ident $(mkIdent v):ident) }
        | none => do pure { name := fwdActionOf u.slot k, params := #[], body := ← `($emit:ident) }
  let isScoped (n : String) : Bool := spec.scopedSlots.any (·.1 == n)
  let useSlot (n : String) (args : Array (String × Term)) (s : Syntax) : CommandElabM (Array ViewNode) := do
    let some u := uses.find? (·.slot == n) | return #[]
    let mut attrs : Array ViewAttr := #[]
    for x in u.args do
      let some (_, e) := args.find? (·.1 == str x)
        | throwErrorAt s s!"Shief: <Slot name=\"{n}\"> needs {x}=\{…}"
      attrs := attrs.push (.dyn "" (str (rowFieldLocal argVar x)) e s .missing)
    for (r, _, _) in u.passes do
      attrs := attrs.push (.dyn "" (str r) (mkIdent (passProp n r)) s .missing)
    for e in u.events, k in [:u.events.size] do
      attrs := attrs.push (.event (str e.name) (mkIdent (fwdActionOf n k)) s 0 .missing)
    return #[.elem (str u.comp) attrs #[] s .missing .missing]
  let rec go : ViewNode → CommandElabM (Array ViewNode)
    | .slot n s => if isScoped n then useSlot n #[] s else pure #[.slot n s]
    | .scopedSlot n args s => useSlot n args s
    | .elem tag attrs chs s ts cs => do return #[.elem tag attrs (← chs.flatMapM go) s ts cs]
    | .showNode c chs s => do return #[.showNode c (← chs.flatMapM go) s]
    | .forNode e k rv sv chs s => do return #[.forNode e k rv sv (← chs.flatMapM go) s]
    | .matchNode sc cs s => do return #[.matchNode sc (← cs.mapM fun (p, chs, csx) => do pure (p, ← chs.flatMapM go, csx)) s]
    | .provide bs chs s => do return #[.provide bs (← chs.flatMapM go) s]
    | .fill n chs s => do return #[.fill n (← chs.flatMapM go) s]
    | n => pure #[n]
  let view ← match ← go spec.view with
    | #[v] => pure v
    | _ => throwErrorAt spec.stx "Shief: a component's view can't be only a <Slot>"
  return { spec with props, events, actions, view }

initialize shiefPatCaptureRef : IO.Ref (Array (Array (Name × Expr))) ← IO.mkRef #[]
initialize shiefPatBaseFVarsRef : IO.Ref (Array FVarId) ← IO.mkRef #[]

syntax (name := shiefCapturePatTerm) "shief_capture_pat_vars%" num : term

@[term_elab shiefCapturePatTerm]
def elabShiefCapturePat : TermElab := fun stx _ => do
  let `(term| shief_capture_pat_vars% $idx:num) := stx | throwUnsupportedSyntax
  let i := idx.getNat
  let base ← shiefPatBaseFVarsRef.get
  let lctx ← getLCtx
  let mut vars : Array (Name × Expr) := #[]
  for decl in lctx do
    if !decl.isAuxDecl && !decl.userName.hasMacroScopes && !base.contains decl.fvarId then
      let ty ← instantiateMVars decl.type
      vars := vars.push (decl.userName, ty)
  shiefPatCaptureRef.modify fun arr => if i < arr.size then arr.set! i vars else arr
  return mkConst ``Unit.unit

private def extractMatchPatVars (locals : Array (Name × Term)) (scrut : Term)
    (cases : Array (Term × Array ViewNode × Syntax)) : CommandElabM (Array (Array (Name × Expr))) :=
  withEnableInfoTree false <| liftTermElabM <| withOptions (fun o => o.setBool `linter.unusedVariables false) do
    let decls := locals.map fun (n, ty) => (n, fun (_ : Array Expr) => elabType ty)
    withLocalDeclsD decls fun _ => do
      let base := (← getLCtx).getFVarIds
      shiefPatBaseFVarsRef.set base
      shiefPatCaptureRef.set (Array.replicate cases.size #[])
      let alts ← cases.mapIdxM fun i (pat, _, _) =>
        `(Lean.Parser.Term.matchAltExpr| | $pat => shief_capture_pat_vars% $(Syntax.mkNumLit (toString i)))
      let mStx ← `(match $scrut:term with $alts:matchAlt*)
      discard <| elabTerm mStx (some (mkConst ``Unit))
      synthesizeSyntheticMVarsNoPostponing
      shiefPatCaptureRef.get

private def matchArmComponent (parent : CompSpec) (inSvg : Bool) (genName : Name) (pat : Term)
    (patVars : Array (Name × Expr)) (body : Array ViewNode) (ref : Syntax)
    : CommandElabM (CompSpec × MatchArmDecl) := do
  let genFull := (← getCurrNamespace) ++ genName
  let mut fields : Array StoreField := #[]
  for (x, ty) in patVars, i in [:patVars.size] do
    let n := genFull ++ Name.mkSimple s!"pat✝{i}"
    addTypeAbbrev n ty
    fields := fields.push { name := x, ty := n }
  let schema : StoreSchema := { fullName := ``Unit, shortName := genName, fields }
  let body := body.map (ViewNode.mapTerms (renameArgs (patVars.map (·.1)) argVar))
  let prop (n : Name) (ty : Term) : Reactive :=
    { nameId := mkIdent n, name := n, ty, field := fld "sig_" n, bit := 0, isProp := true, isModel := true, stx := ref }
  let b := match body with
    | #[b@(.elem tag ..)] => if isCompTag tag then wrapNodes inSvg body ref else b
    | _ => wrapNodes inSvg body ref
  let slotT ← `((Shief.Runtime.SlotId.mk 0))
  let (view, g) ← (rowNode b).run {
    parent, tbl := .anonymous, schema, rowVar := argVar, slotVar := Name.mkSimple "patSlot✝",
    slotT, genFull, isShow := true }
  let mut props : Array Reactive := #[]
  for f in g.fields do
    let some sf := schema.findField? f | throwErrorAt ref s!"Shief: unknown pattern variable '{f}'"
    props := props.push (prop (rowFieldLocal argVar f) (mkCIdent sf.ty))
  let rs := parent.props ++ parent.sharedReactives ++ parent.signals ++ parent.memos
  let mut passes : Array (Name × Term) := #[]
  for n in g.reactives do
    let some r := rs.find? (·.name == n) | continue
    props := props.push (prop n r.ty)
    passes := passes.push (n, mkIdent n)
  let armEvents := g.handlers.mapIdx fun i (_, h) => (i, h)
  let spec : CompSpec := {
    stx := ref, fullName := genFull, nameId := mkIdent genName, isUser := false, props, events := g.events
    actions := g.actions, ctxUses := g.ctxs, view, svgRoot := inSvg, payloads := g.payloads }
  return (spec, { pat, comp := genFull, patVars := g.fields, passes, events := armEvents, stx := ref })

private partial def desugarMatches (spec : CompSpec) : CommandElabM (Array CompSpec × CompSpec) := do
  let rootSvg := spec.svgRoot || match spec.view with
    | .elem t .. => isSvgOnlyTag t
    | _ => false
  let (view, (armsOut, matchesOut)) ← (go rootSvg spec.view).run (#[], spec.matchDecls)
  return (armsOut, { spec with view, matchDecls := matchesOut })
where
  go (inSvg : Bool) : ViewNode → StateT (Array CompSpec × Array MatchDecl) CommandElabM ViewNode
    | .elem tag attrs chs s ts cs => do
      let inner := inSvg || tag == "svg"
      return .elem tag attrs (← chs.mapM (go inner)) s ts cs
    | .fill n chs s => return .fill n (← chs.mapM (go inSvg)) s
    | .provide bs chs s => return .provide bs (← chs.mapM (go inSvg)) s
    | .showNode c chs s => return .showNode c (← chs.mapM (go inSvg)) s
    | .matchNode scrut cases s => do
      let patVarsArr ← extractMatchPatVars (← spec.locals) scrut cases
      let (_, ms) ← get
      let mi := ms.size
      let str (n : Name) : String := n.toString (escape := false)
      let pshort := (str spec.nameId.getId).replace "." "✝"
      let mut armSpecs : Array CompSpec := #[]
      let mut armDecls : Array MatchArmDecl := #[]
      for (pat, body, csx) in cases, j in [:cases.size] do
        let genName := Name.mkSimple s!"Match✝{pshort}✝{mi}✝{j}"
        let (aspec, adecl) ← matchArmComponent spec inSvg genName pat patVarsArr[j]! body csx
        armSpecs := armSpecs.push aspec
        armDecls := armDecls.push adecl
      modify fun (a, m) => (a ++ armSpecs, m.push { scrut, arms := armDecls, stx := s })
      return .matchRef mi s
    | n => pure n

private def parseTemplateSpec (stx : Syntax) (nameId : Ident) (clauses : Array (TSyntax `shiefTmplClause))
    : CommandElabM CompSpec := do
  let currNs ← getCurrNamespace
  let short := nameId.getId
  let fullName := currNs ++ short
  let mut props : Array Reactive := #[]
  let mut signals : Array Reactive := #[]
  let mut memos : Array Reactive := #[]
  let mut tables : Array TableDecl := #[]
  let mut actions : Array ActionDecl := #[]
  let mut events : Array EventDecl := #[]
  let mut callbacks : Array CallbackDecl := #[]
  let mut cbBindings : Array (Name × Term) := #[]
  let mut ctxUses : Array ModelCtxUse := #[]
  let mut provides : Array (CtxRef × Term) := #[]
  let mut sharedUses : Array (SharedDecl × Array (Ident × SharedFieldDecl)) := #[]
  let mut vars : Array (Ident × Name × Term × Term) := #[]
  let mut refs : Array (Ident × Name) := #[]
  let mut view? : Option ViewNode := none
  let mut rawOns : Array (Syntax × Array (TSyntax `shiefTrigger) × Term) := #[]
  let mut triggers : Array TriggerDecl := #[]
  let mut styles : Array String := #[]
  let mut scopedSlots : Array (String × Array (Name × Term)) := #[]
  let mut names : Array Name := #[]
  for cl in clauses do
    let fresh (x : Ident) (ns : Array Name) : CommandElabM (Array Name) := do
      if ns.contains x.getId then throwErrorAt x s!"Shief: duplicate '{x.getId}'"
      return ns.push x.getId
    match cl with
    | `(shiefTmplClause| prop $x:ident : $ty) =>
      names ← fresh x names
      props := props.push { nameId := x, name := x.getId, ty, field := fld "sig_" x.getId, bit := 0, isProp := true, isModel := true, stx := cl }
    | `(shiefTmplClause| signal $x:ident : $ty := $e) =>
      names ← fresh x names
      signals := signals.push { nameId := x, name := x.getId, ty, field := fld "sig_" x.getId, bit := 0, isModel := true, init? := e, stx := cl }
    | `(shiefTmplClause| memo $x:ident : $ty := $e) =>
      names ← fresh x names
      memos := memos.push { nameId := x, name := x.getId, ty, field := fld "memo_" x.getId, bit := 0, isModel := true, memo? := e, stx := cl }
    | `(shiefTmplClause| table $x:ident : $row:ident) =>
      names ← fresh x names
      let schema ← resolveStoreSchema row
      tables := tables.push { nameId := x, name := x.getId, rowTy := schema.fullName, schema, stx := cl, isModel := true }
    | `(shiefTmplClause| context $x:ident) =>
      names ← fresh x names
      let ref ← resolveContext x
      ctxUses := ctxUses.push { nameId := x, name := x.getId, ref, isMut := false }
    | `(shiefTmplClause| context mut $x:ident) =>
      names ← fresh x names
      let ref ← resolveContext x
      ctxUses := ctxUses.push { nameId := x, name := x.getId, ref, isMut := true }
    | `(shiefTmplClause| use $s:ident $[ ( $fs?:ident,* ) ]?) =>
      let sd ← resolveShared s
      let picked ← match fs? with
        | none => pure (sd.fields.map fun fd => (mkIdentFrom s fd.name, fd))
        | some xs => xs.getElems.mapM fun x => do
            let some fd := sd.fields.find? (·.name == x.getId)
              | throwErrorAt x s!"Shief: shared store '{s.getId}' has no signal or memo '{x.getId}'"
            pushConstInfo x (sd.fullName ++ fd.name)
            pure (⟨x⟩, fd)
      for (xId, _) in picked do names ← fresh xId names
      sharedUses := sharedUses.push (sd, picked)
    | `(shiefTmplClause| var $x:ident : $ty := $e) =>
      names ← fresh x names
      vars := vars.push (x, x.getId, ty, e)
    | `(shiefTmplClause| ref $x:ident) =>
      names ← fresh x names
      refs := refs.push (x, x.getId)
    | `(shiefTmplClause| provide $x:ident := $e) =>
      let ref ← resolveContext x
      provides := provides.push (ref, e)
    | `(shiefTmplClause| event $x:ident $[: $ty?]?) =>
      events := events.push { nameId := x, name := x.getId, payload := ty? }
    | `(shiefTmplClause| callback $x:ident $[: $ty?]?) =>
      callbacks := callbacks.push { nameId := x, name := x.getId, payload := ty?, tag := callbacks.size + 1 }
    | `(shiefTmplClause| on $ts:shiefTrigger,* := $body) =>
      rawOns := rawOns.push (cl, ts.getElems, body)
    | `(shiefTmplClause| action $x:ident $ps:shiefParam* := $body) =>
      let params ← ps.mapM fun p => match p with
        | `(shiefParam| ($pn:ident : $pt)) => pure (pn.getId, pt)
        | _ => throwErrorAt p "Shief: invalid parameter"
      actions := actions.push { name := x.getId, params, body }
    | `(shiefTmplClause| slot $x:ident $ps:shiefSlotParam*) =>
      let n := if x.getId == `default then defaultSlot else x.getId.toString
      let args ← ps.mapM fun p => match p with
        | `(shiefSlotParam| ($pn:ident : $pt)) => pure (pn.getId, pt)
        | _ => throwErrorAt p "Shief: invalid slot value"
      scopedSlots := scopedSlots.push (n, args)
    | `(shiefTmplClause| style $css:str) => styles := styles.push css.getString
    | `(shiefTmplClause| view { $v:shiefViewNode }) => view? := some (← parseViewNode v)
    | _ => throwErrorAt cl "Shief: invalid shief_template clause"
  for (cl, ts, body) in rawOns do
    match ← parseOnClause cl ts body callbacks with
    | .cb name id h =>
      if cbBindings.any (·.1 == name) then throwErrorAt id s!"Shief: duplicate `on {name}` binding"
      cbBindings := cbBindings.push (name, h)
    | .trig decl => triggers := triggers.push decl
  let some view := view? | throwErrorAt stx s!"Shief: '{short}' is missing a view"
  for (n, sstx) in viewScopedSlots view do
    unless scopedSlots.any (·.1 == n) do
      throwErrorAt sstx s!"Shief: <Slot name=\"{n}\"> passes values; declare them with `slot {n} (x : T) …`"
  for n in (viewSlots view).filter (fun n => !scopedSlots.any (·.1 == n)) do
    props := props.push { nameId := mkIdent (slotProp n), name := slotProp n, ty := ← `(UInt32),
                          field := fld "sig_" (slotProp n), bit := 0, isProp := true, isModel := false, stx }
  return { stx, fullName, nameId, isUser := false, props, signals, memos, tables, actions, events, callbacks,
           cbBindings, ctxUses, provides, sharedUses, vars, refs, view, triggers, styles, scopedSlots }

mutual

partial def expandSpec (spec : CompSpec) : CommandElabM (Array CompSpec) := do
  let spec ← instantiateTemplates (← desugarShows (← desugarEach spec))
  let (mArms, spec) ← desugarMatches spec
  let (rows, spec) ← desugarFors spec
  let mut out := #[]
  for a in mArms do out := out ++ (← expandSpec a)
  for r in rows do out := out ++ (← expandSpec r)
  return out.push spec

partial def elabPlain (spec : CompSpec) : CommandElabM Unit := do
  for s in ← expandSpec spec do discard <| elabSpec s

partial def instantiateTemplates (spec : CompSpec) : CommandElabM CompSpec := do
  let env ← getEnv
  if (shiefTemplateExt.getState env).isEmpty then return spec
  let ns ← getCurrNamespace
  let rec go (scopes : Array (Name × Name × TableDecl)) : ViewNode → StateT Nat CommandElabM ViewNode
    | .elem tag attrs chs s ts cs => do
      if isCompTag tag then
        if let some t ← resolveTemplate? ns (tagName tag) ts then
          let i ← get
          set (i + 1)
          return ← instantiate spec scopes t attrs chs s i
      return .elem tag attrs (← chs.mapM (go scopes)) s ts cs
    | .showNode c chs s => do return .showNode c (← chs.mapM (go scopes)) s
    | .provide bs chs s => do return .provide bs (← chs.mapM (go scopes)) s
    | .fill n chs s => do return .fill n (← chs.mapM (go scopes)) s
    | .forNode e k rv sv chs s => do
      let some tbl := spec.tables.find? (·.name == forTable e)
        | return .forNode e k rv sv chs s
      let scopes := scopes.push (rv.getId, sv.getId, tbl)
      return .forNode e k rv sv (← chs.mapM (go scopes)) s
    | n => pure n
  let (view, _) ← (go #[] spec.view).run 0
  return { spec with view }

partial def instantiate (spec : CompSpec) (scopes : Array (Name × Name × TableDecl)) (t : TemplateDecl)
    (attrs : Array ViewAttr) (chs : Array ViewNode) (stx : Syntax) (idx : Nat) : CommandElabM ViewNode := do
  let str (n : Name) : String := n.toString (escape := false)
  let (tName, clauses) ← templateParts t
  let short := tName.getId
  let props : Array (Name × Term) := clauses.filterMap fun cl => match cl with
    | `(shiefTmplClause| prop $x:ident : $ty) => some (x.getId, ty)
    | _ => none
  let slots : Array (String × Array (Name × Term)) := clauses.filterMap fun cl => match cl with
    | `(shiefTmplClause| slot $x:ident $ps:shiefSlotParam*) =>
      some (if x.getId == `default then defaultSlot else x.getId.toString,
            ps.filterMap fun p => match p with
              | `(shiefSlotParam| ($pn:ident : $pt)) => some (pn.getId, pt)
              | _ => none)
    | _ => none
  let vals ← if t.params.isEmpty then pure #[] else do
    let propTys ← templateTypes t (props.map (·.2))
    let given := attrs.filterMap fun | .dyn "" k e _ _ => some (Name.mkSimple k, e) | _ => none
    let locals := scopes.foldl (fun acc (rv, sv, tbl) =>
      acc ++ #[(rv, (mkCIdent tbl.rowTy : Term)), (sv, (mkCIdent ``Shief.Runtime.SlotId : Term))]) (← spec.locals)
    inferParams t ((props.map (·.1)).zip propTys) given locals stx
  let mut content : Array (String × Array ViewNode × Syntax) := #[]
  let mut rest : Array ViewNode := #[]
  let defaultScoped := slots.any (·.1 == defaultSlot)
  for c in chs do
    match c with
    | .fill n cs fs =>
      if slots.any (·.1 == n) then content := content.push (n, cs, fs) else rest := rest.push c
    | c =>
      if defaultScoped then
        content := match content.findIdx? (·.1 == defaultSlot) with
          | some j => content.modify j fun (n, cs, fs) => (n, cs.push c, fs)
          | none => content.push (defaultSlot, #[c], c.stx)
      else rest := rest.push c
  let mut uses : Array ScopedUse := #[]
  for (n, cs, fs) in content do
    let some (_, argDecls) := slots.find? (·.1 == n) | continue
    let argTys ← templateTypes t (argDecls.map (·.2))
    let args := (argDecls.map (·.1)).zip (argTys.map (·.instantiateRev vals))
    let pshort := (str spec.nameId.getId).replace "." "✝"
    let genName := Name.mkSimple s!"Fill✝{pshort}✝{short}✝{n}✝{idx}"
    let (cspec, u) ← contentComponent spec scopes genName n args cs fs
    elabPlain cspec
    uses := uses.push u
  let h := uses.foldl (fun h u => mixHash h u.comp.hash)
    (vals.foldl (fun h v => mixHash h v.hash) (mixHash t.fullName.hash (← getMainModule).hash))
  let instNs := t.fullName ++ Name.mkSimple s!"inst✝{h}"
  let instFull := instNs ++ short
  let making ← shiefInstantiatingRef.get
  if making.contains t.fullName then
    throwErrorAt stx s!"Shief: <{short}> is a template, and renders itself (a template can't)"
  unless (findComp? (← getEnv) .anonymous instFull).isSome do
    for p in t.params, v in vals do addTypeAbbrev (instNs ++ p) v
    shiefInstantiatingRef.set (making.push t.fullName)
    try
      withEnableInfoTree false <|
      withScope (fun sc => { sc with currNamespace := instNs, openDecls := t.opens }) do
        let spec0 ← parseTemplateSpec t.stx tName clauses
        elabPlain (← plumbInstance spec0 uses)
    finally
      shiefInstantiatingRef.set making
  let mut attrs := attrs
  for u in uses do
    for (r, _, v) in u.passes do
      attrs := attrs.push (.dyn "" (str (passProp u.slot r)) v stx .missing)
    for h in u.handlers, k in [:u.handlers.size] do
      attrs := attrs.push (.event (str (outEventOf u.slot k)) h stx 0 .missing)
  return .elem (str instFull) attrs rest stx .missing .missing

end

private def elabRec (spec : CompSpec) : CommandElabM Unit := do
  let name := spec.fullName
  let st0 ← get
  let outer ← shiefDefiningRef.get
  let recursive ← try
      shiefDefiningRef.set name
      elabPlain spec
      pure false
    catch
      | .internal id _ => if id == shiefRecEx then pure true else throw (.internal id)
      | e => throw e
    finally shiefDefiningRef.set outer
  unless recursive do return
  set st0
  if spec.manifest?.isSome then throwErrorAt spec.stx "Shief: a shief_app can't render itself"
  let events := spec.events.map fun e => (e.name, e.payloadConst?)
  let mut sig : CompSig := { fullName := name, api := name ++ `shiefRec, props := spec.props.map (·.name), events
                             handlerCount := 0, ctxNeeds := spec.ctxUses.map (·.ref) }
  let saved ← shiefPendingRef.get
  try
    for _ in [:6] do
      let st ← get
      shiefPendingRef.set (saved.push sig)
      declareErased spec sig
      let mut got := sig
      for s in ← expandSpec { spec with predeclared? := some sig.ctxNeeds } do
        got ← elabSpec s
      let writes := sig.ctxWrites ++ got.ctxWrites.filter fun c => !sig.ctxWrites.any (·.id == c.id)
      if got.handlerCount == sig.handlerCount && got.ctxNeeds.size == sig.ctxNeeds.size &&
          writes.size == sig.ctxWrites.size then
        return ← defineErased sig
      set st
      sig := { sig with handlerCount := got.handlerCount, ctxNeeds := got.ctxNeeds, ctxWrites := writes }
    throwErrorAt spec.stx s!"Shief: <{spec.nameId.getId}> renders itself outside a <For> or <Show>, which never ends"
  finally
    shiefPendingRef.set saved

private def parseViewClauses (stx : Syntax) (clauses : Array (TSyntax `shiefViewClause))
    (manifest? : Option (TSyntax `str)) : CommandElabM CompSpec := do
  let fullName ← getCurrNamespace
  if fullName.isAnonymous then
    throwErrorAt stx "Shief: `shief_view` / `shief_app` must be inside a `namespace <ComponentName>`"
  let short := fullName.componentsRev.head!
  let isApp := manifest?.isSome
  let md ← match findModelDesc? (← getEnv) fullName with
    | some m => pure m
    | none => elabModelDesc { fullName, stx } (emitMarker := true)
  if isApp && !md.props.isEmpty then
    throwErrorAt stx "Shief: `shief_app` cannot declare props"
  if isApp && !md.events.isEmpty then
    throwErrorAt stx "Shief: `shief_app` cannot declare events"

  let mut provides : Array (CtxRef × Term) := #[]
  let mut triggers : Array TriggerDecl := #[]
  let mut styles : Array String := #[]
  let mut cbBindings : Array (Name × Term) := #[]
  let mut view? : Option ViewNode := none
  for cl in clauses do
    match cl with
    | `(shiefViewClause| provide $x:ident := $e) =>
      let ref ← resolveContext x
      if provides.any (·.1.id == ref.id) then throwErrorAt x s!"Shief: '{x.getId}' is provided twice"
      provides := provides.push (ref, e)
    | `(shiefViewClause| style $css:str) =>
      styles := styles.push css.getString
    | `(shiefViewClause| on $ts:shiefTrigger,* := $body) =>
      match ← parseOnClause cl ts.getElems body md.callbacks with
      | .cb name id h =>
        pushConstInfo id (fullName ++ name)
        if cbBindings.any (·.1 == name) then throwErrorAt id s!"Shief: duplicate `on {name}` binding"
        cbBindings := cbBindings.push (name, h)
      | .trig decl =>
        triggers := triggers.push decl
    | `(shiefViewClause| view { $v:shiefViewNode }) =>
      if view?.isSome then throwErrorAt cl "Shief: duplicate view"
      view? := some (← parseViewNode v)
    | _ => throwErrorAt cl "Shief: invalid shief_view clause"

  let some view := view? | throwErrorAt stx s!"Shief: '{short}' is missing a `view \{ ... }` clause"
  if !(viewScopedSlots view).isEmpty then
    throwErrorAt stx "Shief: scoped <Slot> with arguments requires `shief_template`"
  let mut props := md.props
  for n in viewSlots view do
    if isApp then throwErrorAt stx "Shief: `shief_app` cannot have a <Slot>"
    props := props.push { nameId := mkIdent (slotProp n), name := slotProp n, ty := ← `(UInt32),
                          field := fld "sig_" (slotProp n), bit := 0, isProp := true, isModel := false, stx }
  return {
    stx, fullName, nameId := mkIdent short, isUser := true, modelDesc? := some md, manifest?,
    props, signals := md.signals, memos := md.memos, tables := md.tables, events := md.events,
    callbacks := md.callbacks, cbBindings, ctxUses := md.ctxUses, provides,
    sharedUses := md.sharedUses, vars := md.vars, refs := md.refs, view, triggers, styles
  }

private def runUserView (spec : CompSpec) : CommandElabM Unit := do
  if let some md := spec.modelDesc? then
    typecheckViewInfo spec md
  elabRec spec

@[command_elab shiefViewShortCmd]
def elabShiefViewShort : CommandElab := fun stx => do
  let `(command| shief_view { $v:shiefViewNode }) := stx | throwUnsupportedSyntax
  let vc ← `(shiefViewClause| view { $v })
  runUserView (← parseViewClauses stx #[vc] none)

@[command_elab shiefViewCmd]
def elabShiefView : CommandElab := fun stx => do
  let `(command| shief_view where $clauses:shiefViewClause*) := stx | throwUnsupportedSyntax
  runUserView (← parseViewClauses stx clauses none)

@[command_elab shiefAppShortCmd]
def elabShiefAppShort : CommandElab := fun stx => do
  let `(command| shief_app $[manifest := $m?:str]? { $v:shiefViewNode }) := stx | throwUnsupportedSyntax
  let m := m?.getD (Syntax.mkStrLit s!"dist/{← getMainModule}-manifest.js")
  let vc ← `(shiefViewClause| view { $v })
  runUserView (← parseViewClauses stx #[vc] (some m))

@[command_elab shiefAppCmd]
def elabShiefApp : CommandElab := fun stx => do
  let `(command| shief_app $[manifest := $m?:str]? where $clauses:shiefViewClause*) := stx | throwUnsupportedSyntax
  let m := m?.getD (Syntax.mkStrLit s!"dist/{← getMainModule}-manifest.js")
  runUserView (← parseViewClauses stx clauses (some m))

@[command_elab shiefTemplateCmd]
def elabShiefTemplate : CommandElab := fun stx => do
  let `(command| shief_template $n:ident $ps:shiefTypeParam* where $_cls:shiefTmplClause*) := stx
    | throwUnsupportedSyntax
  let params ← ps.mapM fun p => match p with
    | `(shiefTypeParam| ($x:ident : Type)) => pure x.getId
    | _ => throwErrorAt p "Shief: invalid type parameter"
  let ns ← getCurrNamespace
  let fullName := ns ++ n.getId
  if (findTemplate? (← getEnv) .anonymous fullName).isSome || (findComp? (← getEnv) .anonymous fullName).isSome then
    throwErrorAt n s!"Shief: '{fullName}' is already defined"
  withRef n do
    elabCommand (← `(command| def $n:ident : Shief.TemplateMarker := {}))
  modifyEnv (shiefTemplateExt.addEntry · { fullName, stx, ns, opens := (← getScope).openDecls, params })

end Shief.Compiler
