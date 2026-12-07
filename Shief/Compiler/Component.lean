/-
  Shief.Compiler.Component — `shief_component` and `shief_app`.

    shief_component Counter where
      prop   label : String
      event  changed : UInt32
      signal count : UInt32 := 0
      memo   doubled : UInt32 := count * 2
      action inc := do
        count.modify (· + 1)
        changed.emit (← count.get)
      view { <div>{label}": "{count}<button on:click={inc}>"+"</button></div> }

    shief_app App manifest:="dist/app-manifest.js" where   -- default: dist/<module>-manifest.js
      signal total : UInt32 := 0
      action onChanged (v : UInt32) := total.set v
      view { <main><Counter label="A" on:changed={onChanged} />{total}</main> }

  A component compiles once, in its own module, to plain Lean declarations in
  `namespace <Name>`: `State`, `ActionM`, signal/memo/table/event accessors, the user's
  actions, and `shiefMount` / `shiefFlush` / `shiefDispatch`. Parents embed a child's
  `State` as a field and call those three functions; nothing about the child is inlined.

  Per instance, the state records:
  - `base`: first DOM handle of its shell (handles come from a global allocator),
  - `hBase`: offset of its handler tags (parents give each child a static tag range),
  - `strBase`: offset of its strings in the linked manifest (from `shiefLink`).

  Each component has its own 64 dirty bits (props, signals, memos, row selections).
  `shiefFlush` updates memos in topological order, patches bindings, pushes changed
  props into children and then flushes the children.

  `shief_app` additionally links every reachable component into one JS manifest and
  exports `shief_lean_init` / `shief_lean_dispatch_event` for the WASM bridge.
-/
import Lean
import Shief.Runtime.Types
import Shief.Runtime.OpBuf
import Shief.Runtime.Host
import Shief.Runtime.Text
import Shief.Collection
import Shief.Compiler.Store
import Shief.Compiler.ViewAst
import Shief.Compiler.ManifestEmit
import Shief.Compiler.Context
import Shief.Compiler.Host

namespace Shief.Compiler

open Lean Elab Command Term Meta

/-! ### Syntax -/

declare_syntax_cat shiefParam
syntax "(" ident " : " ident ")" : shiefParam

declare_syntax_cat shiefClause (behavior := both)
syntax &"prop" ident " : " ident : shiefClause
syntax &"event" ident (" : " ident)? : shiefClause
syntax "signal " ident " : " ident " := " term : shiefClause
syntax "memo "   ident " : " ident " := " term : shiefClause
syntax "table "  ident " : " ident : shiefClause
syntax "action " ident shiefParam* " := " term : shiefClause
syntax "view " "{" shiefViewNode "}" : shiefClause
syntax &"context" ident : shiefClause
syntax &"var" ident " : " term " := " term : shiefClause
syntax &"provide" ident " := " term : shiefClause
syntax &"mount" " := " term : shiefClause

syntax (name := shiefComponentCmd)
  "shief_component " ident " where" ppLine withPosition((colGe shiefClause)+) : command

syntax (name := shiefAppCmd)
  "shief_app " ident (&"manifest" ":=" str)? " where" ppLine withPosition((colGe shiefClause)+) : command

/-! ### Parsed declarations -/

/-- A prop, signal or memo: one dirty bit and one `State` field each. -/
structure Reactive where
  name   : Name
  kind   : ValKind
  field  : Name
  bit    : Nat
  isProp : Bool := false
  init?  : Option Term := none
  memo?  : Option Term := none
  stx    : Syntax
  deriving Inhabited

structure TableDecl where
  name   : Name
  rowTy  : Name
  schema : StoreSchema
  stx    : Syntax
  deriving Inhabited

structure ActionDecl where
  name   : Name
  params : Array (Name × Ident × Name)   -- (name, type syntax, resolved type)
  body   : Term
  deriving Inhabited

structure EventDecl where
  name    : Name
  /-- The payload type, if the event carries one (any type). -/
  payload : Option Ident
  deriving Inhabited

/-! ### Small syntax helpers -/

private def lit (n : Nat) : Term := ⟨Syntax.mkNumLit (toString n)⟩
private def u64Lit (n : UInt64) : CommandElabM Term := `(($(lit n.toNat) : UInt64))
private def fld (pfx : String) (n : Name) : Name := Name.mkSimple (pfx ++ n.toString)
private def bitOf (r : Reactive) : UInt64 := (1 : UInt64) <<< r.bit.toUInt64

/-- Bits of the reactives an expression mentions (syntactically). -/
private def depMask (rs : Array Reactive) (e : Term) : UInt64 :=
  let ids := collectSyntaxIdents e.raw
  rs.foldl (fun m r => if ids.contains r.name then m ||| bitOf r else m) 0

/-- `let x := rt.sig_x; ...; e` for the reactives `e` mentions. -/
private def withReactives (rt : Term) (rs : Array Reactive) (e : Term) : CommandElabM Term := do
  let ids := collectSyntaxIdents e.raw
  rs.foldrM (init := e) fun r acc =>
    if ids.contains r.name then `(let $(mkIdent r.name) := ($rt).$(mkIdent r.field); $acc)
    else pure acc

private def strId (sb : Term) (n : Nat) : CommandElabM Term :=
  `(Shief.Runtime.StrId.mk ($sb + $(lit n)).toUInt16)

/-- Elaborates a text splice to find its scalar kind. -/
private def inferKind (rs : Array Reactive) (e : Term) : CommandElabM ValKind := do
  if e.raw.isIdent then
    if let some r := rs.find? (·.name == e.raw.getId) then return r.kind
  liftTermElabM do
    let decls := rs.map fun r => (r.name, fun (_ : Array Expr) => pure r.kind.typeExpr)
    withLocalDeclsD decls fun _ => do
      let x ← elabTerm e none
      synthesizeSyntheticMVarsNoPostponing
      let ty ← whnf (← inferType x)
      let some k := ValKind.fromExprType? ty
        | throwErrorAt e m!"Shief: unsupported splice type '{ty}' (expected UInt32, Int32, UInt64, Bool, Float, or String)"
      return k

/-! ### DOM binding statements -/

/-- An attribute or style value assembled on the JS side: the literal chunks of a
    format string (interned, joined by `\u0000`) with one value per hole. -/
structure FmtSpec where
  fmtId : Nat
  holes : Array (Term × ValKind)
  deriving Inhabited

structure ShellOp where
  binding : ShellBinding
  kind?   : Option ValKind   -- text splices only
  trueId  : Nat := 0
  falseId : Nat := 0
  fmt?    : Option FmtSpec := none
  mask    : UInt64
  deriving Inhabited

private def ShellBindingKind.expr : ShellBindingKind → Term
  | .textSplice e | .showHidden e _ | .toggleClass _ e | .dynClassIf e _ _
  | .dynClassStr e _ | .propValue e | .propBool _ e | .dynAttr _ e
  | .styleProp _ e | .showSvg e _ _ => e

private def doSeq (ts : Array Term) : CommandElabM Term := do
  let items ← ts.mapM fun t => `(Lean.Parser.Term.doSeqItem| $t:term)
  `(do $[$items]* pure ())

/-- Splits `s!"a{x}b{y}c"` into its literal chunks and holes. -/
private def interpParts? (e : Term) : Option (Array String × Array Term) := Id.run do
  unless e.raw.getKind == `termS!_ do return none
  let mut chunks : Array String := #[]
  let mut holes : Array Term := #[]
  let mut cur := ""
  for a in e.raw[1].getArgs do
    match a.isInterpolatedStrLit? with
    | some lit => cur := cur ++ lit
    | none =>
      chunks := chunks.push cur
      cur := ""
      holes := holes.push ⟨a⟩
  return some (chunks.push cur, holes)

private def fmtHoleTerm (v : Term) : ValKind → CommandElabM Term
  | .str => `(Shief.Runtime.OpBuf.fmtStr $v)
  | .f64 => `(Shief.Runtime.OpBuf.fmtNum $v)
  | .u32 => `(Shief.Runtime.OpBuf.fmtNum (UInt32.toFloat $v))
  | .u64 => `(Shief.Runtime.OpBuf.fmtNum (UInt64.toFloat $v))
  | .i32 => `(Shief.Runtime.OpBuf.fmtNum (Float.ofInt (Int32.toInt $v)))
  | .bool => `(Shief.Runtime.OpBuf.fmtStr (if $v then "true" else "false"))

private def shellOpTerm (rt sb base : Term) (rs : Array Reactive) (op : ShellOp) : CommandElabM Term := do
  let n ← `(Shief.Runtime.NodeId.mk ($base + $(lit op.binding.slotOffset)))
  if let some f := op.fmt? then
    let (nameId, target) := match op.binding.kind with
      | .styleProp p _ => (p, 1)
      | .dynAttr a _ => (a, 0)
      | _ => (0, 0)
    let mut items : Array Term := #[← `(Shief.Runtime.OpBuf.setFmtHead $n $(← strId sb nameId)
      $(lit target) $(← strId sb f.fmtId) $(lit f.holes.size))]
    for (h, k) in f.holes do
      items := items.push (← fmtHoleTerm (← withReactives rt rs h) k)
    return ← doSeq items
  let v ← withReactives rt rs op.binding.kind.expr
  let tId ← strId sb op.trueId
  let fId ← strId sb op.falseId
  let pair (t f : Nat) : CommandElabM (Term × Term) := return (← strId sb t, ← strId sb f)
  match op.binding.kind with
  | .textSplice _ =>
    match op.kind?.getD .str with
    | .u32  => `(Shief.Runtime.OpBuf.setTextU32 $n $v)
    | .i32  => `(Shief.Runtime.OpBuf.setTextI32 $n $v)
    | .u64  => `(Shief.Runtime.OpBuf.setTextF64 $n ($v).toFloat)
    | .f64  => `(Shief.Runtime.OpBuf.setTextF64 $n $v)
    | .str  => `(Shief.Runtime.OpBuf.setTextStr $n $v)
    | .bool => `(Shief.Runtime.OpBuf.setTextStatic $n (if $v then $tId else $fId))
  | .showHidden _ h => do `(Shief.Runtime.OpBuf.setPropBool $n $(← strId sb h) (!$v))
  | .toggleClass c _ => do `(Shief.Runtime.OpBuf.toggleClass $n $(← strId sb c) $v)
  | .dynClassIf _ t f => do
    let (a, b) ← pair t f
    `(Shief.Runtime.OpBuf.setClassStatic $n (if $v then $a else $b))
  | .dynClassStr _ a => do `(Shief.Runtime.OpBuf.setAttrDyn $n $(← strId sb a) $v)
  | .propValue _ => `(Shief.Runtime.OpBuf.setInputValue $n $v)
  | .propBool p _ => do `(Shief.Runtime.OpBuf.setPropBool $n $(← strId sb p) $v)
  | .dynAttr a _ => do `(Shief.Runtime.OpBuf.setAttrDyn $n $(← strId sb a) $v)
  | .styleProp p _ => do `(Shief.Runtime.OpBuf.setStyleProp $n $(← strId sb p) $v)
  | .showSvg _ d nn => do
    let dT ← strId sb d
    let nT ← strId sb nn
    `(if $v then Shief.Runtime.OpBuf.removeAttr $n $dT
      else Shief.Runtime.OpBuf.setAttrStatic $n $dT $nT)

private def recEncOf : ValKind → RecEnc
  | .u32 => .u32
  | .i32 => .i32
  | .u64 | .f64 => .f64
  | .str => .str
  | .bool => .bool

/-- Writes one value of a mount record. -/
private def recWriteTerm (v : Term) : ValKind → CommandElabM Term
  | .u32 => `(Shief.Runtime.OpBuf.wireU32 $v)
  | .i32 => `(Shief.Runtime.OpBuf.wireU32 ($v).toUInt32)
  | .u64 => `(Shief.Runtime.OpBuf.wireF64 ($v).toFloat)
  | .f64 => `(Shief.Runtime.OpBuf.wireF64 $v)
  | .str => `(Shief.Runtime.OpBuf.wireStrTagged $v)
  | .bool => `(Shief.Runtime.OpBuf.wireU32 (if $v then 1 else 0))

/-- A shell binding's part of the mount record: how JS applies it, and the writes. -/
private def recordOf (rt : Term) (rs : Array Reactive) (op : ShellOp) : CommandElabM (RecField × Array Term) := do
  let fld (o : RecOp) : RecField := { slotOffset := op.binding.slotOffset, op := o }
  if let some f := op.fmt? then
    let (nameId, target) := match op.binding.kind with
      | .styleProp p _ => (p, 1)
      | .dynAttr a _ => (a, 0)
      | _ => (0, 0)
    let ws ← f.holes.mapM fun (h, k) => do recWriteTerm (← withReactives rt rs h) k
    return (fld (.fmt nameId target f.fmtId (f.holes.map (recEncOf ·.2))), ws)
  let v ← withReactives rt rs op.binding.kind.expr
  let w (k : ValKind) : CommandElabM (Array Term) := do return #[← recWriteTerm v k]
  match op.binding.kind with
  | .textSplice _ =>
    let k := op.kind?.getD .str
    match k with
    | .bool => return (fld (.textBool op.trueId op.falseId), ← w k)
    | .str => return (fld .textStr, ← w k)
    | _ => return (fld (.textNum (recEncOf k)), ← w k)
  | .showHidden _ h => return (fld (.propHidden h), ← w .bool)
  | .toggleClass c _ => return (fld (.toggleClass c), ← w .bool)
  | .dynClassIf _ t f => return (fld (.classIf t f), ← w .bool)
  | .dynClassStr _ a => return (fld (.attrStr a), ← w .str)
  | .propValue _ => return (fld .propValue, ← w .str)
  | .propBool p _ => return (fld (.propBool p), ← w .bool)
  | .dynAttr a _ => return (fld (.attrStr a), ← w .str)
  | .styleProp p _ => return (fld (.style p), ← w .str)
  | .showSvg _ d n => return (fld (.svgShow d n), ← w .bool)

/-- Row-field DOM patch for `set_/modify_/updateEvery_/toggle_<field>`. -/
private def rowFieldTerm (sb rowBase v : Term) (b : RowFieldBinding) : CommandElabM Term := do
  let n ← `(Shief.Runtime.NodeId.mk ($rowBase + $(lit b.slotOffset)))
  match b.kind with
  | .textU32 => `(Shief.Runtime.OpBuf.setTextU32 $n $v)
  | .textU64 => `(Shief.Runtime.OpBuf.setTextF64 $n ($v).toFloat)
  | .textF64 => `(Shief.Runtime.OpBuf.setTextF64 $n $v)
  | .textStr => `(Shief.Runtime.OpBuf.setTextStr $n $v)
  | .textBool t f => do
    let a ← strId sb t
    let b ← strId sb f
    `(Shief.Runtime.OpBuf.setTextStatic $n (if $v then $a else $b))
  | .toggleClass c => do `(Shief.Runtime.OpBuf.toggleClass $n $(← strId sb c) $v)
  | .propBool p => do `(Shief.Runtime.OpBuf.setPropBool $n $(← strId sb p) $v)
  | .propValue => `(Shief.Runtime.OpBuf.setInputValue $n $v)
  | .dynAttr a => do `(Shief.Runtime.OpBuf.setAttrDyn $n $(← strId sb a) $v)

/-- Writes one row's batch record: slot, then each field the template reads. -/
private def rowWriteTerms (row slot : Term) (fields : Array StoreField) : CommandElabM (Array Term) := do
  let mut out := #[← `(Shief.Runtime.OpBuf.mountBatchPushU32 $slot)]
  for f in fields do
    let x ← `(($row).$(mkIdent f.name))
    match f.kind with
    | .u32 => out := out.push (← `(Shief.Runtime.OpBuf.mountBatchPushU32 $x))
    | .i32 => out := out.push (← `(Shief.Runtime.OpBuf.mountBatchPushU32 ($x).toUInt32))
    | .u64 =>
      out := out.push (← `(Shief.Runtime.OpBuf.mountBatchPushU32 ($x).toUInt32))
      out := out.push (← `(Shief.Runtime.OpBuf.mountBatchPushU32 (($x) >>> 32).toUInt32))
    | .bool => out := out.push (← `(Shief.Runtime.OpBuf.mountBatchPushBool $x))
    | .f64 => out := out.push (← `(Shief.Runtime.OpBuf.mountBatchPushF64 $x))
    | .str => out := out.push (← `(Shief.Runtime.OpBuf.mountBatchPushStr $x))
  return out

/-! ### Event handler calls -/

/-- If `h` is `act a₁ … aₖ` for an action expecting one more argument, applies it to `arg`
    (the payload) and says so; otherwise `h` is used as is. -/
private def completeCall (actions : Array ActionDecl) (h arg : Term) : CommandElabM (Term × Bool) := do
  let (fn, n) ← match h with
    | `($f:ident) => pure (f.getId, 0)
    | `($f:ident $args*) => pure (f.getId, args.size)
    | _ => return (h, false)
  let some a := actions.find? (·.name == fn) | return (h, false)
  if a.params.size != n + 1 then return (h, false)
  return (← `($h $arg), true)

/-! ### Callbacks

An action with at most one parameter, named as an argument in an action body (`fetch req
loaded`, `after 700 save`), is a `Shief.Callback`: its handler tag. JS calls it with the
parameter's value. -/

/-- Visits the identifiers in argument position (not the function of an application). -/
private partial def argIdents (stx : Syntax) (acc : Array Name := #[]) : Array Name :=
  match stx with
  | .node _ kind args =>
    let acc := if kind == ``Lean.Parser.Term.app then
        args[1]!.getArgs.foldl (fun acc a => if a.isIdent then acc.push a.getId else acc) acc
      else acc
    args.foldl (fun acc a => argIdents a acc) acc
  | _ => acc

private partial def rewriteCallbacks (cbs : Array (Name × Nat × Term)) (stx : Syntax) : CommandElabM Syntax := do
  let .node info kind args := stx | return stx
  let args ← args.mapM (rewriteCallbacks cbs)
  unless kind == ``Lean.Parser.Term.app do return .node info kind args
  let fnArgs ← args[1]!.getArgs.mapM fun a => do
    if !a.isIdent then return a
    let some (_, tag, ty) := cbs.find? (·.1 == a.getId) | return a
    return (← `((Shief.Callback.mk $(lit tag) : Shief.Callback $ty))).raw
  return .node info kind #[args[0]!, args[1]!.setArgs fnArgs]

/-! ### The command -/

/-- Dirty bit set when something below the component (a child instance or a list
    instance) needs a flush. User reactives and selections use bits 0‥62. -/
private def subBit : UInt64 := (1 : UInt64) <<< 63

private def ctxField (c : CtxRef) : Name := Name.mkSimple s!"ctx_{c.id}"
private def ctxSetter (c : CtxRef) : Name := Name.mkSimple s!"shiefSetCtx_{c.id}"
/-- Name of a context the component only passes through (not readable by user code). -/
private def ctxHidden (c : CtxRef) : Name := Name.mkSimple s!"shiefCtx✝{c.id}"

/-- Constructor of a component's `Out` type (its messages to the parent) for event `e`. -/
private def outEvent (e : Name) : Name := `Out ++ e
/-- Constructor of `Out` for a write to context `c`. -/
private def outCtx (c : CtxRef) : Name := `Out ++ Name.mkSimple s!"ctx_{c.id}"

/-- The hidden signal behind `t.selectSlot` / `t.isSelected` (the selected slot's raw id). -/
private def selSignal (t : Name) : Name := Name.mkSimple s!"{t}✝sel"

/-- Rewrites `t.isSelected slot` (for the list's own `slot`) to `slot.raw == t✝sel`. -/
private partial def rewriteIsSelected (t slotVar : Name) (stx : Syntax) : Syntax :=
  if matchIsSelected? t slotVar ⟨stx⟩ then
    Syntax.node SourceInfo.none ``Lean.Parser.Term.paren #[Syntax.atom .none "(",
      Syntax.node .none `«term_==_» #[mkIdentFrom stx (slotVar ++ `raw), Syntax.atom .none "==",
        mkIdent (selSignal t)], Syntax.atom .none ")"]
  else match stx with
    | .node info kind args => .node info kind (args.map (rewriteIsSelected t slotVar))
    | s => s

/-- How a list instance's prop is computed and kept current (see `ListProp`). -/
private structure ListProp where
  /-- The child's setter (`shiefSetProp_p` or `shiefSetCtx_id`). -/
  setter : Name
  expr   : Term
  /-- `slot.raw == key` with `key` reading only the parent's reactives: pushed to the old
      and new key's instance when `key` changes. The index names its `selPrev` field. -/
  sel?   : Option (Term × Nat) := none
  /-- Row fields the expression reads (`row.f`). -/
  fields : Array Name := #[]
  usesSlot : Bool := false
  deriving Inhabited

/-- The local that holds row field `f` in a list prop's expression (`row.f` is renamed to it). -/
private def rowFieldLocal (rowVar f : Name) : Name := Name.mkSimple s!"{rowVar}✝{f}"

/-- Renames `row.f.rest` to `row✝f.rest`, so that each field read is one local. -/
private partial def renameRowFields (rowVar : Name) (stx : Syntax) : Syntax :=
  match stx with
  | .ident _ _ val _ =>
    match val.components with
    | r :: f :: rest =>
      if r == rowVar then mkIdentFrom stx (rest.foldl (· ++ ·) (rowFieldLocal rowVar f)) else stx
    | _ => stx
  | .node info kind args => .node info kind (args.map (renameRowFields rowVar))
  | s => s

/-- A list prop's value for one instance: its expression with each field it reads bound
    to `rowField f`, and `slot := ⟨slotT⟩` when it reads the slot. -/
private def listPropAt (rowVar slotVar : Name) (lp : ListProp) (rowField : Name → CommandElabM Term)
    (slotT : Term) : CommandElabM Term := do
  let mut e := lp.expr
  if lp.usesSlot then e ← `(let $(mkIdent slotVar) : Shief.Runtime.SlotId := ⟨$slotT⟩; $e)
  for f in lp.fields do
    e ← `(let $(mkIdent (rowFieldLocal rowVar f)) := $(← rowField f); $e)
  pure e

/-- Field `f` of the row at `slotT`, read from the list's columns. -/
private def colRead (schema : StoreSchema) (colsT slotT : Term) (f : Name) : CommandElabM Term := do
  let some sf := schema.findField? f | throwError s!"Shief: unknown field '{f}'"
  `(Shief.Collection.Column.get (α := $(sf.kind.typeSyntax)) ($colsT).$(mkIdent sf.colName) $slotT)

/-- Row fields read by `e` (`row.f`), whether it reads `slot`, and the first bare use of
    `row` (which list props do not support). -/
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

/-- `slot.raw == key` / `key == slot.raw` (possibly parenthesized) → `key`. -/
private partial def matchSelector? (slotVar : Name) (e : Term) : Option Term :=
  let isSlotRaw (t : Term) : Bool := t.raw.isIdent && t.raw.getId == slotVar ++ `raw
  match e with
  | `(($x)) => matchSelector? slotVar x
  | `($a == $b) => if isSlotRaw a then some b else if isSlotRaw b then some a else none
  | _ => none

set_option maxHeartbeats 2000000 in
private def elabComponent (stx : Syntax) (nameId : Ident) (clauses : Array (TSyntax `shiefClause))
    (manifest? : Option (TSyntax `str)) : CommandElabM Unit := do
  let isApp := manifest?.isSome
  let short := nameId.getId
  let currNs ← getCurrNamespace
  let fullName := currNs ++ short
  let env ← getEnv

  -- 1. Parse clauses
  let mut props : Array Reactive := #[]
  let mut signals : Array Reactive := #[]
  let mut memos : Array Reactive := #[]
  let mut tables : Array TableDecl := #[]
  let mut actions : Array ActionDecl := #[]
  let mut events : Array EventDecl := #[]
  let mut ctxUses : Array (Name × CtxDecl) := #[]
  let mut provides : Array (CtxDecl × Term) := #[]
  let mut vars : Array (Name × Term × Term) := #[]
  let mut view? : Option ViewNode := none
  let mut mount? : Option Term := none
  let mut names : Array Name := #[]
  for cl in clauses do
    let fresh (x : Ident) (names : Array Name) : CommandElabM (Array Name) := do
      if names.contains x.getId then throwErrorAt x s!"Shief: duplicate '{x.getId}'"
      return names.push x.getId
    match cl with
    | `(shiefClause| prop $x:ident : $ty:ident) =>
      if isApp then throwErrorAt cl "Shief: shief_app cannot declare props"
      names ← fresh x names
      let kind ← ValKind.parse ty (← resolveGlobalConstNoOverload ty)
      props := props.push { name := x.getId, kind, field := fld "sig_" x.getId, bit := 0, isProp := true, stx := cl }
    | `(shiefClause| signal $x:ident : $ty:ident := $e) =>
      names ← fresh x names
      let kind ← ValKind.parse ty (← resolveGlobalConstNoOverload ty)
      signals := signals.push { name := x.getId, kind, field := fld "sig_" x.getId, bit := 0, init? := e, stx := cl }
    | `(shiefClause| memo $x:ident : $ty:ident := $e) =>
      names ← fresh x names
      let kind ← ValKind.parse ty (← resolveGlobalConstNoOverload ty)
      memos := memos.push { name := x.getId, kind, field := fld "memo_" x.getId, bit := 0, memo? := e, stx := cl }
    | `(shiefClause| table $x:ident : $row:ident) =>
      names ← fresh x names
      let some schema := findStoreSchema? env currNs row.getId
        | throwErrorAt row s!"Shief: unknown shief_store '{row.getId}'"
      tables := tables.push { name := x.getId, rowTy := schema.fullName, schema, stx := cl }
    | `(shiefClause| context $x:ident) =>
      names ← fresh x names
      let some d := findCtx? env currNs x.getId
        | throwErrorAt x s!"Shief: unknown context '{x.getId}' (declare it with `shief_context`)"
      ctxUses := ctxUses.push (x.getId, d)
    | `(shiefClause| var $x:ident : $ty := $e) =>
      names ← fresh x names
      vars := vars.push (x.getId, ty, e)
    | `(shiefClause| provide $x:ident := $e) =>
      let some d := findCtx? env currNs x.getId
        | throwErrorAt x s!"Shief: unknown context '{x.getId}' (declare it with `shief_context`)"
      if provides.any (·.1.ref.id == d.ref.id) then throwErrorAt x s!"Shief: '{x.getId}' is provided twice"
      provides := provides.push (d, e)
    | `(shiefClause| event $x:ident $[: $ty?:ident]?) =>
      if isApp then throwErrorAt cl "Shief: shief_app cannot declare events"
      if events.any (·.name == x.getId) then throwErrorAt x s!"Shief: duplicate event '{x.getId}'"
      events := events.push { name := x.getId, payload := ty? }
    | `(shiefClause| action $x:ident $ps:shiefParam* := $body) =>
      if actions.any (·.name == x.getId) then throwErrorAt x s!"Shief: duplicate action '{x.getId}'"
      let params ← ps.mapM fun p => do
        let `(shiefParam| ($pn:ident : $pt:ident)) := p | throwErrorAt p "Shief: invalid parameter"
        pure (pn.getId, pt, ← resolveGlobalConstNoOverload pt)
      actions := actions.push { name := x.getId, params, body }
    | `(shiefClause| mount := $body) =>
      if mount?.isSome then throwErrorAt cl "Shief: duplicate mount"
      mount? := some body
    | `(shiefClause| view { $v:shiefViewNode }) =>
      if view?.isSome then throwErrorAt cl "Shief: duplicate view"
      view? := some (← parseViewNode v)
    | _ => throwErrorAt cl "Shief: invalid clause"
  let some viewNode := view? | throwErrorAt stx s!"Shief: '{short}' is missing a view"

  -- 2. Lower the view
  let resolve : Resolvers := {
    comp := fun n => pure ((findComp? env currNs n).map (·.sig))
    event := fun n => pure ((findEvent? env currNs n.toName).map (·.fullName)) }
  let cv ← lowerView resolve (tables.map fun t => (t.name, t.schema)) viewNode

  -- 3. Contexts: the ones read here, plus the ones the subtree reads and this does not provide
  let mut ctxNeeds : Array CtxRef := ctxUses.map (·.2.ref)
  for c in (cv.children.map (·.sig.ctxNeeds) ++ cv.compLists.map (·.sig.ctxNeeds)).flatten do
    unless provides.any (·.1.ref.id == c.id) || ctxNeeds.any (·.id == c.id) do
      ctxNeeds := ctxNeeds.push c
  let ctxRs : Array Reactive := ctxNeeds.map fun c =>
    let nm := match ctxUses.find? (·.2.ref.id == c.id) with
      | some (n, _) => n
      | none => ctxHidden c
    { name := nm, kind := c.kind, field := ctxField c, bit := 0, isProp := true, stx := stx }

  -- Lists of components get a hidden selection signal when `t.isSelected` / `t.selectSlot`
  -- is used (`t.isSelected slot` in a prop is then a keyed selector, see `ListProp`)
  let mut selTables : Array Name := #[]
  for cl in cv.compLists do
    let t := cl.tableName
    let srcs := actions.map (·.body.raw) ++ mount?.toArray.map (·.raw) ++ cl.props.map (·.2.raw)
    let ids := srcs.foldl (fun acc s => collectSyntaxIdents s acc) #[]
    if ids.any (fun n => n == t ++ `isSelected || n == t ++ `selectSlot || n == t ++ `selected) then
      selTables := selTables.push t
      signals := signals.push { name := selSignal t, kind := .u32, field := fld "sig_" (selSignal t), bit := 0,
                                init? := some (← `(Shief.Runtime.INVALID_ID)), stx := cl.stx }

  -- 4. Dirty bits: props, contexts, signals, memos, then row selections
  let mut rs : Array Reactive := #[]
  for r in props ++ ctxRs ++ signals ++ memos do
    rs := rs.push { r with bit := rs.size }
  let signalsAndProps := rs.filter (·.memo?.isNone)
  let memoRs := rs.filter (·.memo?.isSome)
  let ctxReactive (c : CtxRef) : Reactive := (rs.find? (·.field == ctxField c)).get!
  -- What a child that needs context `c` is given
  let ctxValue (c : CtxRef) : Term :=
    match provides.find? (·.1.ref.id == c.id) with
    | some (_, e) => e
    | none => mkIdent (ctxReactive c).name
  -- `let x := rt.sig_x` for each reactive the expressions read (bound outside of closures,
  -- so that a closure captures values and not the state)
  let hoist (rtT : Term) (es : Array Term) : CommandElabM (Array (TSyntax `Lean.Parser.Term.doSeqItem)) := do
    let ids := es.foldl (fun acc e => collectSyntaxIdents e.raw acc) #[]
    rs.filterMapM fun r =>
      if ids.contains r.name then
        some <$> `(Lean.Parser.Term.doSeqItem| let $(mkIdent r.name) := ($rtT).$(mkIdent r.field))
      else pure none
  for (d, e) in provides do
    let k ← inferKind rs e
    unless k == d.ref.kind do throwErrorAt e s!"Shief: '{d.shortName}' has a different type"

  -- 5. Memo topological order (Kahn), rejecting cycles
  let memoDeps : Array (Array Nat) := memoRs.map fun m =>
    let ids := collectSyntaxIdents m.memo?.get!.raw
    (memoRs.filter (ids.contains ·.name)).map (·.bit)
  let mut memoOrder : Array Reactive := #[]
  let mut pending := memoRs
  while !pending.isEmpty do
    let ready := pending.filter fun m =>
      (memoDeps[m.bit - signalsAndProps.size]!).all fun d => memoOrder.any (·.bit == d)
    if ready.isEmpty then
      throwErrorAt stx s!"Shief: cyclic memo dependency among: {pending.map (·.name)}"
    memoOrder := memoOrder ++ ready
    pending := pending.filter fun m => !ready.any (·.bit == m.bit)

  -- 6. Shell bindings: masks, splice kinds, bool strings, format strings
  let mut strings := cv.strings
  let intern (ss : Array String) (s : String) : Array String × Nat :=
    match ss.findIdx? (· == s) with
    | some i => (ss, i)
    | none => (ss.push s, ss.size)
  let mut shellOps : Array ShellOp := #[]
  for b in cv.shellBindings do
    let mut op : ShellOp := { binding := b, kind? := none, mask := depMask rs b.kind.expr }
    let valueExpr? := match b.kind with
      | .dynAttr _ e | .styleProp _ e => some e
      | _ => none
    if let some e := valueExpr? then
      let (chunks, holes) ← match interpParts? e with
        | some ch => pure ch
        | none =>
          let k ← inferKind rs e
          if k == .str then pure (#[], #[]) else pure (#["", ""], #[e])
      unless holes.isEmpty do
        let kinds ← holes.mapM (inferKind rs ·)
        let (s1, fid) := intern strings ("\u0000".intercalate chunks.toList)
        strings := s1
        op := { op with fmt? := some { fmtId := fid, holes := holes.zip kinds } }
    if let .textSplice e := b.kind then
      let k ← inferKind rs e
      op := { op with kind? := some k }
      if k == .bool then
        let (s1, t) := intern strings "true"
        let (s2, f) := intern s1 "false"
        strings := s2
        op := { op with trueId := t, falseId := f }
    shellOps := shellOps.push op

  let mut nextBit := rs.size
  let mut selBits : Array (Name × Nat) := #[]
  for fl in cv.forLoops do
    if fl.selection?.isSome then
      selBits := selBits.push (fl.tableName, nextBit)
      nextBit := nextBit + 1
  if nextBit > 63 then
    throwErrorAt stx s!"Shief: '{short}' needs {nextBit} dirty bits; a component supports 63 (split it into child components)"

  -- 7. Tables are rendered either as template rows or as component instances
  let mut rowTables : Array (TableDecl × CompiledForLoop) := #[]
  let mut compTables : Array (TableDecl × CompListBinding) := #[]
  for t in tables do
    let rowsFor := cv.forLoops.filter (·.tableName == t.name)
    let compsFor := cv.compLists.filter (·.tableName == t.name)
    if rowsFor.size + compsFor.size != 1 then
      throwErrorAt t.stx s!"Shief: table '{t.name}' must be rendered by exactly one <For>"
    if let some fl := rowsFor[0]? then rowTables := rowTables.push (t, fl)
    if let some cl := compsFor[0]? then
      compTables := compTables.push (t, cl)
  -- List props: any expression over the row, the slot and this component's reactives
  let mut listProps : Array (Array ListProp) := #[]
  let mut nSel := 0
  for (t, cl) in compTables do
    let feeds : Array (Name × Term) :=
      cl.props.map (fun (p, e) => (fld "shiefSetProp_" p, e)) ++
      cl.sig.ctxNeeds.map fun x => (ctxSetter x, ctxValue x)
    let mut lps : Array ListProp := #[]
    for (setter, e0) in feeds do
      let e : Term := if selTables.contains t.name then ⟨rewriteIsSelected t.name cl.slotVar e0.raw⟩ else e0
      let (fields, usesSlot, bare?) := rowSlotRefs cl.rowVar cl.slotVar e
      if let some b := bare? then
        throwErrorAt b s!"Shief: read the row's fields ('{cl.rowVar}.field'), not '{cl.rowVar}' itself"
      for f in fields do
        unless t.schema.fields.any (·.name == f) do
          throwErrorAt e0 s!"Shief: unknown field '{f}' on store '{t.schema.shortName}'"
      let sel? := (matchSelector? cl.slotVar e).filter fun k =>
        let (kf, ks, _) := rowSlotRefs cl.rowVar cl.slotVar k
        kf.isEmpty && !ks
      match sel? with
      | some k =>
        lps := lps.push { setter, expr := e, sel? := some (k, nSel) }
        nSel := nSel + 1
      | none => lps := lps.push { setter, expr := ⟨renameRowFields cl.rowVar e.raw⟩, fields, usesSlot }
    listProps := listProps.push lps

  -- 8. Handler tags: view handlers, then callbacks (actions with at most one parameter
  --    named as an argument), then one range per child instance and per component list
  let used := (actions.map (·.body.raw) ++ mount?.toArray.map (·.raw)).foldl (fun acc b => argIdents b acc) #[]
  let cbActs := actions.filter fun a => a.params.size ≤ 1 && used.contains a.name
  let cbTag (i : Nat) : Nat := cv.handlers.size + 1 + i
  let mut cbs : Array (Name × Nat × Term) := #[]
  for a in cbActs, i in [:cbActs.size] do
    let ty ← match a.params[0]? with
      | some (_, t, _) => pure (t : Term)
      | none => `(Unit)
    cbs := cbs.push (a.name, cbTag i, ty)
  actions ← actions.mapM fun a => do
    pure { a with body := ⟨← rewriteCallbacks cbs a.body.raw⟩ }
  mount? ← mount?.mapM fun b => do pure (⟨← rewriteCallbacks cbs b.raw⟩ : Term)
  -- Define each action after the ones it calls (on a cycle, keep source order and let Lean report it)
  let mut actionOrder : Array ActionDecl := #[]
  let mut restActs := actions
  while !restActs.isEmpty do
    let ready := restActs.filter fun a =>
      let ids := collectSyntaxIdents a.body.raw
      restActs.all fun b => b.name == a.name || !ids.contains b.name
    if ready.isEmpty then
      actionOrder := actionOrder ++ restActs
      break
    actionOrder := actionOrder ++ ready
    restActs := restActs.filter fun a => !ready.any (·.name == a.name)
  let ownTags := cv.handlers.size + cbActs.size
  let mut childOffsets : Array Nat := #[]
  let mut nextTag := ownTags
  for c in cv.children do
    childOffsets := childOffsets.push nextTag
    nextTag := nextTag + c.sig.handlerCount
  let mut listOffsets : Array Nat := #[]
  for (_, cl) in compTables do
    listOffsets := listOffsets.push nextTag
    nextTag := nextTag + cl.sig.handlerCount
  let sig : CompSig := {
    fullName, handlerCount := nextTag
    props := props.map fun p => (p.name, p.kind)
    events := events.map fun e => (e.name, e.payload.isSome)
    ctxNeeds
  }
  let childTypes := (cv.children.map (·.sig.fullName) ++ compTables.map (·.2.sig.fullName)).foldl
    (fun acc n => if acc.contains n then acc else acc.push n) #[]
  -- Mount record: the first value of every shell binding, in order
  let mut recFields : Array RecField := #[]
  let mut recWrites : Array Term := #[]
  for op in shellOps do
    let (f, ws) ← recordOf (← `(st)) rs op
    recFields := recFields.push f
    recWrites := recWrites ++ ws
  let recEncs := recFields.flatMap (·.op.encs)
  let recU32 := recEncs.foldl (· + ·.u32Words) 0
  let recF64 := (recEncs.filter (· == .f64)).size
  let isLeaf := cv.children.isEmpty && tables.isEmpty && mount?.isNone
  let desc : CompDesc := {
    sig, children := childTypes
    js := { strings, events := cv.events, shell := cv.shellTmpl, record := recFields
            rows := cv.forLoops.map fun fl => (fl.tmpl, fl.batchFields) }
  }
  modifyEnv (shiefCompExt.addEntry · desc)

  -- 9. Generate declarations inside `namespace <Name>`
  elabCommand (← `(command| namespace $nameId:ident))
  try
    let st := mkIdent (Name.mkSimple "State")
    let iLink := mkIdent `shiefLink
    let iMount := mkIdent `shiefMount
    let iFlush := mkIdent `shiefFlush
    let iDispatch := mkIdent `shiefDispatch
    let iUnmount := mkIdent `shiefUnmount
    let iBubble := mkIdent `shiefBubble
    let iRef := mkIdent `gStateRef
    let iInit := mkIdent `shiefLeanInit
    let iDisp := mkIdent `shiefLeanDispatchEvent
    let am := mkIdent `ActionM
    let sub ← u64Lit subBit
    let childFn (s : CompSig) (f : Name) : Ident := mkCIdent (s.fullName ++ f)
    let childState (s : CompSig) : Ident := childFn s (Name.mkSimple "State")
    let childField (i : Nat) : Ident := mkIdent (Name.mkSimple s!"child_{i}")
    let tblField (t : TableDecl) : Ident := mkIdent (fld "tbl_" t.name)
    let colsTy (t : TableDecl) : Ident := mkCIdent (t.rowTy ++ (Name.mkSimple "Columns"))
    let rowTy (t : TableDecl) : Ident := mkCIdent t.rowTy

    elabCommand (← `(command|
      initialize $iLink:ident : IO.Ref Shief.Runtime.Link ← IO.mkRef {}))

    -- State
    let mut fields : Array (TSyntax ``Parser.Command.structSimpleBinder) := #[
      ← `(Parser.Command.structSimpleBinder| base : Shief.Runtime.NodeId := Shief.Runtime.NodeId.none),
      ← `(Parser.Command.structSimpleBinder| hBase : UInt32 := 0),
      ← `(Parser.Command.structSimpleBinder| strBase : UInt32 := 0),
      ← `(Parser.Command.structSimpleBinder| dirty : UInt64 := 0),
      ← `(Parser.Command.structSimpleBinder| outbox : Array $(mkIdent `Out) := #[])]
    for r in rs do
      fields := fields.push (← `(Parser.Command.structSimpleBinder| $(mkIdent r.field):ident : $(r.kind.typeSyntax) := default))
    for (v, ty, _) in vars do
      fields := fields.push (← `(Parser.Command.structSimpleBinder| $(mkIdent (fld "var_" v)):ident : $ty := default))
    for (t, _) in rowTables do
      fields := fields.push (← `(Parser.Command.structSimpleBinder|
        $(tblField t):ident : Shief.Collection.KeyedList $(colsTy t) := default))
    for (t, cl) in compTables do
      fields := fields.push (← `(Parser.Command.structSimpleBinder|
        $(tblField t):ident : Shief.Collection.KeyedComps $(colsTy t) $(childState cl.sig) := default))
    for c in cv.children, i in [:cv.children.size] do
      fields := fields.push (← `(Parser.Command.structSimpleBinder| $(childField i):ident : $(childState c.sig) := default))
    -- The key each list selector last rendered
    for k in [:nSel] do
      fields := fields.push (← `(Parser.Command.structSimpleBinder|
        $(mkIdent (Name.mkSimple s!"selPrev_{k}")):ident : UInt32 := Shief.Runtime.INVALID_ID))
    -- Out: what an instance sends to its parent (its events, and writes to contexts it uses
    -- or passes through)
    -- (`shiefNone` keeps a one-message `Out` from being represented as its bare payload,
    -- which would box scalar payloads in the outbox array)
    let mut outCtors : Array (TSyntax ``Lean.Parser.Command.ctor) :=
      #[← `(Lean.Parser.Command.ctor| | $(mkIdent `shiefNone):ident)]
    for e in events do
      outCtors := outCtors.push (← match e.payload with
        | some ty => `(Lean.Parser.Command.ctor| | $(mkIdent e.name):ident (v : $ty))
        | none => `(Lean.Parser.Command.ctor| | $(mkIdent e.name):ident))
    for c in ctxNeeds do
      outCtors := outCtors.push (← `(Lean.Parser.Command.ctor|
        | $(mkIdent (Name.mkSimple s!"ctx_{c.id}")):ident (v : $(c.kind.typeSyntax))))
    elabCommand (← `(command| inductive $(mkIdent `Out):ident where $[$outCtors]*))
    elabCommand (← `(command| structure $st:ident where $[$fields]* deriving Inhabited))
    elabCommand (← `(command| abbrev $am:ident (α : Type) := StateT $st BaseIO α))
    elabCommand (← `(command| instance : Shief.Instance $st := ⟨fun s => s.base, fun s => s.hBase⟩))

    -- Outbox: messages for the parent
    elabCommand (← `(command| @[inline] def $iBubble:ident (m : $(mkIdent `Out)) : $am Unit := fun rt =>
      let ob := rt.outbox
      let rt := { rt with outbox := #[] }
      pure ((), { rt with outbox := ob.push m })))

    -- Props: readable in actions, written by the parent
    for p in props do
      let p := (rs.find? (·.field == p.field)).get!
      let f := mkIdent p.field
      let bit ← u64Lit (bitOf p)
      elabCommand (← `(command| @[inline] def $(mkIdent (p.name ++ (Name.mkSimple "get"))):ident : $am $(p.kind.typeSyntax) :=
        fun rt => pure (rt.$f, rt)))
      elabCommand (← `(command| @[inline] def $(mkIdent (fld "shiefSetProp_" p.name)):ident (rt : $st) (v : $(p.kind.typeSyntax)) : $st :=
        if rt.$f == v then rt else { rt with $f:ident := v, dirty := rt.dirty ||| $bit }))

    -- Contexts: set by the parent; readable and writable (through the provider) when used
    for c in ctxNeeds do
      let r := ctxReactive c
      let f := mkIdent r.field
      let bit ← u64Lit (bitOf r)
      let ty := r.kind.typeSyntax
      elabCommand (← `(command| @[inline] def $(mkIdent (ctxSetter c)):ident (rt : $st) (v : $ty) : $st :=
        if rt.$f == v then rt else { rt with $f:ident := v, dirty := rt.dirty ||| $bit }))
      if ctxUses.any (·.2.ref.id == c.id) then
        let setId := mkIdent (r.name ++ (Name.mkSimple "set"))
        elabCommand (← `(command| @[inline] def $(mkIdent (r.name ++ (Name.mkSimple "get"))):ident : $am $ty :=
          fun rt => pure (rt.$f, rt)))
        elabCommand (← `(command| @[inline] def $setId:ident (v : $ty) : $am Unit :=
          $iBubble ($(mkIdent (outCtx c)) v)))
        elabCommand (← `(command| @[inline] def $(mkIdent (r.name ++ (Name.mkSimple "modify"))):ident (g : $ty → $ty) : $am Unit :=
          fun rt => $setId (g rt.$f) rt))

    -- Signals
    for s in signals do
      let s := (rs.find? (·.name == s.name)).get!
      let f := mkIdent s.field
      let bit ← u64Lit (bitOf s)
      let ty := s.kind.typeSyntax
      elabCommand (← `(command| @[inline] def $(mkIdent (s.name ++ (Name.mkSimple "get"))):ident : $am $ty := fun rt => pure (rt.$f, rt)))
      elabCommand (← `(command| @[inline] def $(mkIdent (s.name ++ (Name.mkSimple "set"))):ident (v : $ty) : $am Unit := fun rt =>
        if rt.$f == v then pure ((), rt) else pure ((), { rt with $f:ident := v, dirty := rt.dirty ||| $bit })))
      elabCommand (← `(command| @[inline] def $(mkIdent (s.name ++ (Name.mkSimple "modify"))):ident (g : $ty → $ty) : $am Unit := fun rt =>
        $(mkIdent (s.name ++ (Name.mkSimple "set"))) (g rt.$f) rt))

    for m in memoRs do
      elabCommand (← `(command| @[inline] def $(mkIdent (m.name ++ (Name.mkSimple "get"))):ident : $am $(m.kind.typeSyntax) :=
        fun rt => pure (rt.$(mkIdent m.field), rt)))

    -- Refs: the element's handle
    for (x, off) in cv.refs do
      elabCommand (← `(command| @[inline] def $(mkIdent (x ++ (Name.mkSimple "get"))):ident : $am Shief.NodeRef :=
        fun rt => pure (⟨rt.base.raw + $(lit off)⟩, rt)))

    -- Vars: plain state, no dirty tracking (`modify` updates in place)
    for (v, ty, _) in vars do
      let f := mkIdent (fld "var_" v)
      elabCommand (← `(command| @[inline] def $(mkIdent (v ++ (Name.mkSimple "get"))):ident : $am $ty := fun rt => pure (rt.$f, rt)))
      elabCommand (← `(command| @[inline] def $(mkIdent (v ++ (Name.mkSimple "set"))):ident (x : $ty) : $am Unit := fun rt =>
        pure ((), { rt with $f:ident := x })))
      elabCommand (← `(command| @[inline] def $(mkIdent (v ++ (Name.mkSimple "modify"))):ident (g : $ty → $ty) : $am Unit := fun rt =>
        let x := rt.$f
        let rt := { rt with $f:ident := default }
        pure ((), { rt with $f:ident := g x })))

    -- Events: `ev.emit payload` queues a message for the parent's dispatch to deliver
    for e in events do
      let emitId := mkIdent (e.name ++ (Name.mkSimple "emit"))
      let ctor := mkIdent (outEvent e.name)
      match e.payload with
      | none => elabCommand (← `(command| @[inline] def $emitId:ident : $am Unit := $iBubble $ctor))
      | some ty => elabCommand (← `(command| @[inline] def $emitId:ident (v : $ty) : $am Unit := $iBubble ($ctor v)))

    -- Shared table helpers
    let genTableCommon (t : TableDecl) (getField : Term) (sizeT slotAtT liveT : Term) : CommandElabM Unit := do
      let tf := tblField t
      let ns (n : String) : Ident := mkIdent (t.name ++ Name.mkSimple n)
      elabCommand (← `(command| @[inline] def $(ns "size"):ident : $am UInt32 := fun rt => pure ($sizeT rt.$tf, rt)))
      elabCommand (← `(command| @[inline] def $(ns "slotAt"):ident (i : UInt32) : $am Shief.Runtime.SlotId :=
        fun rt => pure ($slotAtT rt.$tf i, rt)))
      elabCommand (← `(command| @[inline] def $(ns "isLive"):ident (slot : Shief.Runtime.SlotId) : $am Bool :=
        fun rt => pure ($liveT rt.$tf slot, rt)))
      for sf in t.schema.fields do
        let col := mkIdent sf.colName
        elabCommand (← `(command| @[inline] def $(ns s!"get_{sf.name}"):ident (slot : Shief.Runtime.SlotId) : $am $(sf.kind.typeSyntax) :=
          fun rt => pure ($getField (fun c => c.$col) rt.$tf slot, rt)))

    -- Template-row tables: row writers, field emitters and `KeyedList` wrappers
    for (t, fl) in rowTables do
      let tf := tblField t
      let row := rowTy t
      let ns (n : String) : Ident := mkIdent (t.name ++ Name.mkSimple n)
      let writeId := mkIdent (fld "shiefWrite_" t.name)
      let wterms ← rowWriteTerms (← `(row)) (← `(slot)) fl.batchFields
      elabCommand (← `(command| @[inline] def $writeId:ident (slot : UInt32) (row : $row) : BaseIO Unit :=
        $(← doSeq wterms)))
      let withId := ns "withList"
      elabCommand (← `(command|
        @[inline] def $withId:ident (f : Shief.Collection.KeyedList $(colsTy t) → BaseIO (Shief.Collection.KeyedList $(colsTy t))) : $am Unit :=
          fun rt => do
            let kl := rt.$tf
            let rt := { rt with $tf:ident := default }
            let kl ← f kl
            pure ((), { rt with $tf:ident := kl })))
      genTableCommon t (← `(Shief.Collection.KeyedList.getField)) (← `(Shief.Collection.KeyedList.len))
        (← `(Shief.Collection.KeyedList.slotAt)) (← `(Shief.Collection.KeyedList.isLive))
      elabCommand (← `(command| @[inline] def $(ns "clear"):ident : $am Unit := $withId Shief.Collection.KeyedList.clear))
      elabCommand (← `(command| @[inline] def $(ns "push"):ident (r : $row) : $am Unit :=
        $withId fun kl => Prod.snd <$> kl.append $writeId:ident (fun _ _ => ((), r)) 1 false ()))
      for (opName, repl) in [("replaceAll", true), ("appendBatch", false)] do
        let replT ← if repl then `(true) else `(false)
        elabCommand (← `(command| @[inline] def $(ns opName):ident (count : UInt32) (gen : UInt32 → $row) : $am Unit :=
          $withId fun kl => Prod.snd <$> kl.append $writeId:ident (fun _ i => ((), gen i)) count $replT ()))
        elabCommand (← `(command|
          @[inline] def $(ns (opName ++ "Seed")):ident {α : Type} [Inhabited α] (count : UInt32) (seed : α)
              (step : α → UInt32 → α × $row) : $am α := fun rt => do
            let kl := rt.$tf
            let rt := { rt with $tf:ident := default }
            let (a, kl) ← kl.append $writeId:ident step count $replT seed
            pure (a, { rt with $tf:ident := kl })))
      elabCommand (← `(command| @[inline] def $(ns "swapVisual"):ident (i j : UInt32) : $am Unit :=
        $withId (Shief.Collection.KeyedList.swapVisual i j)))
      elabCommand (← `(command| @[inline] def $(ns "removeSlot"):ident (slot : Shief.Runtime.SlotId) : $am Unit :=
        $withId (Shief.Collection.KeyedList.removeSlot slot)))
      let selBit ← u64Lit (match selBits.find? (·.1 == t.name) with
        | some (_, b) => (1 : UInt64) <<< b.toUInt64
        | none => 0)
      elabCommand (← `(command| @[inline] def $(ns "selectSlot"):ident (slot : Shief.Runtime.SlotId) : $am Unit := fun rt =>
        if Shief.Collection.KeyedList.isLive rt.$tf slot then
          let kl := rt.$tf
          let rt := { rt with $tf:ident := default }
          pure ((), { rt with $tf:ident := kl.select slot, dirty := rt.dirty ||| $selBit })
        else pure ((), rt)))
      for sf in t.schema.fields do
        let ty := sf.kind.typeSyntax
        let colTy ← sf.kind.colTypeSyntax
        let col := mkIdent sf.colName
        let emitId := mkIdent (Name.mkSimple s!"shiefEmit_{t.name}_{sf.name}")
        let pats ← (fl.fieldBindings.filter (·.fieldName == sf.name)).mapM
          (rowFieldTerm (← `(sb)) (← `(rowBase)) (← `(v)))
        elabCommand (← `(command| @[inline] def $emitId:ident (sb rowBase : UInt32) (v : $ty) : BaseIO Unit :=
          $(← doSeq pats)))
        let modifyField ← `(Shief.Collection.KeyedList.modifyField (Col := $colTy) (α := $ty)
          (fun c => c.$col) (fun c x => { c with $col:ident := x }) $emitId)
        let updateEvery ← `(Shief.Collection.KeyedList.updateEvery (Col := $colTy) (α := $ty)
          (fun c => c.$col) (fun c x => { c with $col:ident := x }) $emitId)
        elabCommand (← `(command| @[inline] def $(ns s!"set_{sf.name}"):ident (slot : Shief.Runtime.SlotId) (v : $ty) : $am Unit :=
          $withId ($modifyField slot fun _ => v)))
        elabCommand (← `(command| @[inline] def $(ns s!"modify_{sf.name}"):ident (slot : Shief.Runtime.SlotId) (g : $ty → $ty) : $am Unit :=
          $withId ($modifyField slot g)))
        elabCommand (← `(command| @[inline] def $(ns s!"updateEvery_{sf.name}"):ident (step : UInt32) (g : $ty → $ty) : $am Unit :=
          $withId ($updateEvery step g)))
        if sf.kind == .bool then
          elabCommand (← `(command| @[inline] def $(ns s!"toggle_{sf.name}"):ident (slot : Shief.Runtime.SlotId) : $am Unit :=
            $withId ($modifyField slot (!·))))

    -- Component-list tables: one instance per row
    for (t, cl) in compTables, li in [:compTables.size] do
      let tf := tblField t
      let row := rowTy t
      let cs := cl.sig
      let ns (n : String) : Ident := mkIdent (t.name ++ Name.mkSimple n)
      let kcTy ← `(Shief.Collection.KeyedComps $(colsTy t) $(childState cs))
      let withId := ns "withList"
      elabCommand (← `(command|
        @[inline] def $withId:ident (f : $kcTy → BaseIO $kcTy) : $am Unit :=
          fun rt => do
            let kc := rt.$tf
            let rt := { rt with $tf:ident := default }
            let kc ← f kc
            pure ((), { rt with $tf:ident := kc, dirty := rt.dirty ||| $sub })))
      genTableCommon t (← `(Shief.Collection.KeyedComps.getField)) (← `(Shief.Collection.KeyedComps.size))
        (← `(Shief.Collection.KeyedComps.slotAt)) (← `(Shief.Collection.KeyedComps.isLive))
      -- Mount: each prop's expression, with the row, the slot and this component's reactives
      let lps := listProps[li]!
      let rT ← `(r)
      let sT ← `(s)
      let colsT ← `(cols)
      let fromRow (f : Name) : CommandElabM Term := `(($rT).$(mkIdent f))
      let fromCols := colRead t.schema colsT sT
      let bindRowSlot (lp : ListProp) (rowField : Name → CommandElabM Term) :=
        listPropAt cl.rowVar cl.slotVar lp rowField sT
      let mut preLets ← hoist (← `(rt)) (lps.filterMap fun lp => if lp.sel?.isNone then some lp.expr else none)
      let mut mountArgs : Array Term := #[]
      for lp in lps, i in [:lps.size] do
        match lp.sel? with
        | some (_, k) =>
          let x := mkIdent (Name.mkSimple s!"shiefSelPrev{k}")
          preLets := preLets.push (← `(Lean.Parser.Term.doSeqItem|
            let $x:ident := rt.$(mkIdent (Name.mkSimple s!"selPrev_{k}")):ident))
          mountArgs := mountArgs.push (← `(($sT == $x)))
        | none =>
          if lp.fields.isEmpty && !lp.usesSlot then
            let x := mkIdent (Name.mkSimple s!"shiefPv{i}")
            preLets := preLets.push (← `(Lean.Parser.Term.doSeqItem| let $x:ident := $(lp.expr)))
            mountArgs := mountArgs.push x
          else
            mountArgs := mountArgs.push (← bindRowSlot lp fromRow)
      let appendFn := ns "appendBatch"
      let clearFn := ns "clear"
      elabCommand (← `(command|
        @[inline] def $(ns "appendBatchSeed"):ident {α : Type} [Inhabited α] (count : UInt32) (seed : α)
            (step : α → UInt32 → α × $row) : $am (α × Shief.Runtime.SlotId) := fun rt => do
          let hb := rt.hBase + $(lit listOffsets[li]!)
          let link ← ST.Ref.get $(childFn cs `shiefLink)
          $[$preLets]*
          let kc := rt.$tf
          let rt := { rt with $tf:ident := default }
          let (a, s, kc) ← kc.append ($(childFn cs `shiefMountInfo) link)
            (fun $sT base $rT => $(childFn cs `shiefInit) base hb link $mountArgs*)
            $(childFn cs `shiefRecord) $(childFn cs `shiefRest) step count seed
          pure ((a, s), { rt with $tf:ident := kc })))
      elabCommand (← `(command|
        @[inline] def $(ns "appendBatch"):ident (count : UInt32) (gen : UInt32 → $row) : $am Shief.Runtime.SlotId := fun rt => do
          let ((_, s), rt) ← $(ns "appendBatchSeed"):ident count () (fun u i => (u, gen i)) rt
          pure (s, rt)))
      elabCommand (← `(command| @[inline] def $(ns "add"):ident (r : $row) : $am Shief.Runtime.SlotId :=
        $(ns "appendBatch") 1 (fun _ => r)))
      elabCommand (← `(command| @[inline] def $(ns "push"):ident (r : $row) : $am Unit := fun rt => do
        let (_, rt) ← $appendFn:ident 1 (fun _ => r) rt
        pure ((), rt)))
      let unmountT ← `($(childFn cs `shiefUnmount))
      elabCommand (← `(command| def $(ns "removeSlot"):ident (slot : Shief.Runtime.SlotId) : $am Unit :=
        $withId (Shief.Collection.KeyedComps.removeSlot (fun c => $unmountT c true) slot)))
      if selTables.contains t.name then
        let selSet := mkIdent (selSignal t.name ++ (Name.mkSimple "set"))
        let selF := mkIdent (fld "sig_" (selSignal t.name))
        elabCommand (← `(command| def $(ns "clear"):ident : $am Unit := fun rt => do
          let ((), rt) ← ($withId:ident (Shief.Collection.KeyedComps.clear (fun c => $unmountT c false))) rt
          ($selSet:ident Shief.Runtime.INVALID_ID) rt))
        elabCommand (← `(command| @[inline] def $(ns "selectSlot"):ident (slot : Shief.Runtime.SlotId) : $am Unit := fun rt =>
          if Shief.Collection.KeyedComps.isLive rt.$tf slot then $selSet slot.raw rt else pure ((), rt)))
        elabCommand (← `(command| @[inline] def $(ns "isSelected"):ident (slot : Shief.Runtime.SlotId) : $am Bool := fun rt =>
          pure (slot.raw == rt.$selF, rt)))
        elabCommand (← `(command| @[inline] def $(ns "selected"):ident : $am Shief.Runtime.SlotId := fun rt =>
          pure (⟨rt.$selF⟩, rt)))
      else
        elabCommand (← `(command| def $(ns "clear"):ident : $am Unit :=
          $withId (Shief.Collection.KeyedComps.clear (fun c => $unmountT c false))))
      elabCommand (← `(command| @[inline] def $(ns "replaceAll"):ident (count : UInt32) (gen : UInt32 → $row) : $am Unit := fun rt => do
        let ((), rt) ← $clearFn:ident rt
        let (_, rt) ← $appendFn:ident count gen rt
        pure ((), rt)))
      elabCommand (← `(command| def $(ns "moveToEnd"):ident (slot : Shief.Runtime.SlotId) : $am Unit :=
        $withId (Shief.Collection.KeyedComps.moveToEnd (fun c => c.base) slot)))
      -- Writing a field recomputes the props that read it, from the updated columns
      for sf in t.schema.fields do
        let ty := sf.kind.typeSyntax
        let colTy ← sf.kind.colTypeSyntax
        let col := mkIdent sf.colName
        let bound := lps.filter fun lp => lp.sel?.isNone && lp.fields.contains sf.name
        let mut pushBody ← `(c)
        for lp in bound do
          pushBody ← `($(childFn cs lp.setter) $pushBody $(← bindRowSlot lp fromCols))
        let lets ← hoist (← `(rt)) (bound.map (·.expr))
        let boundT ← if bound.isEmpty then `(false) else `(true)
        let modifyField ← `(Shief.Collection.KeyedComps.modifyField (Col := $colTy) (α := $ty)
          (fun c => c.$col) (fun c x => { c with $col:ident := x }) $boundT (fun cols $sT c => $pushBody))
        elabCommand (← `(command| def $(ns s!"set_{sf.name}"):ident (slot : Shief.Runtime.SlotId) (v : $ty) : $am Unit := fun rt => do
          $[$lets]*
          ($withId:ident ($modifyField slot fun _ => v)) rt))
        elabCommand (← `(command| def $(ns s!"modify_{sf.name}"):ident (slot : Shief.Runtime.SlotId) (g : $ty → $ty) : $am Unit := fun rt => do
          $[$lets]*
          ($withId:ident ($modifyField slot g)) rt))
        if sf.kind == .bool then
          elabCommand (← `(command| def $(ns s!"toggle_{sf.name}"):ident (slot : Shief.Runtime.SlotId) : $am Unit := fun rt => do
            $[$lets]*
            ($withId:ident ($modifyField slot (!·))) rt))

    -- User actions (with `Shief` open), then the mount hook
    let fxNs := mkIdent `Shief
    for a in actionOrder do
      let mut ty ← `($am Unit)
      let mut body := a.body
      for (pn, pt, _) in a.params.reverse do
        ty ← `($pt → $ty)
        body ← `(fun ($(mkIdent pn) : $pt) => $body)
      elabCommand (← `(command| open $fxNs:ident in def $(mkIdent a.name):ident : $ty := $body))
    if let some b := mount? then
      elabCommand (← `(command| open $fxNs:ident in def $(mkIdent `shiefOnMount):ident : $am Unit := $b))

    let sbT ← `(sb)
    let baseT ← `(base)

    -- First render: the mount record
    elabCommand (← `(command| def $(mkIdent `shiefRecord):ident (st : $st) : BaseIO Unit :=
      $(← doSeq recWrites)))


    -- Unmount: release every handle of the instance and its subtree (`detach` also removes its DOM)
    let mut unmountItems : Array Term := #[]
    for c in cv.children, i in [:cv.children.size] do
      unmountItems := unmountItems.push (← `($(childFn c.sig `shiefUnmount) st.$(childField i) false))
    for (t, cl) in compTables do
      unmountItems := unmountItems.push (← `(st.$(tblField t).forEach (fun c => $(childFn cl.sig `shiefUnmount) c false)))
    for (t, _) in rowTables do
      unmountItems := unmountItems.push (← `(st.$(tblField t).freeRows))
    unmountItems := unmountItems.push (← `(Shief.Runtime.OpBuf.releaseNodes st.base $(lit cv.shellTmpl.stride)))
    let unmountBody ← doSeq unmountItems
    elabCommand (← `(command|
      def $iUnmount:ident (st : $st) (detach : Bool) : BaseIO Unit := do
        if detach then Shief.Runtime.OpBuf.removeNode st.base
        $unmountBody:term))

    -- Flush: memos (early cutoff) → bindings → selections → children (props, contexts) → lists
    let cur := mkIdent `cur
    let mask := mkIdent `mask
    let curT : Term := cur
    let mut flushItems : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
    for m in memoOrder do
      let dm := depMask rs m.memo?.get!
      if dm == 0 then continue
      let f := mkIdent m.field
      let body ← withReactives curT rs m.memo?.get!
      let mBit ← u64Lit (bitOf m)
      flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
        if ($mask &&& $(← u64Lit dm)) != 0 then
          let v : $(m.kind.typeSyntax) := $body
          if v != ($cur).$f then
            $cur:ident := { $cur with $f:ident := v }
            $mask:ident := $mask ||| $mBit))
    for op in shellOps do
      if op.mask == 0 then continue
      let t ← shellOpTerm curT sbT baseT rs op
      flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
        if ($mask &&& $(← u64Lit op.mask)) != 0 then $t:term))
    for fl in cv.forLoops do
      let some sel := fl.selection? | continue
      let some (_, b) := selBits.find? (·.1 == fl.tableName) | continue
      let tf := mkIdent (fld "tbl_" fl.tableName)
      let toggleT ← if sel.useToggle then `(true) else `(false)
      flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
        if ($mask &&& $(← u64Lit ((1 : UInt64) <<< b.toUInt64))) != 0 then
          let kl := ($cur).$tf
          $cur:ident := { $cur with $tf:ident := default }
          let kl ← kl.flushSelection $(lit sel.slotOffset) $toggleT $(lit sel.activeStrId) $(lit sel.inactiveStrId)
          $cur:ident := { $cur with $tf:ident := kl }))
    for c in cv.children, i in [:cv.children.size] do
      let cf := childField i
      let feeds : Array (Name × Term) := c.props.map (fun (p, e) => (fld "shiefSetProp_" p, e)) ++
        c.sig.ctxNeeds.map fun x => (ctxSetter x, ctxValue x)
      for (setter, e) in feeds do
        let dm := depMask rs e
        if dm == 0 then continue
        let v ← withReactives curT rs e
        flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
          if ($mask &&& $(← u64Lit dm)) != 0 then
            let c := ($cur).$cf
            $cur:ident := { $cur with $cf:ident := default }
            $cur:ident := { $cur with $cf:ident := $(childFn c.sig setter) c $v }))
      flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
        if (($cur).$cf).dirty != 0 then
          let c := ($cur).$cf
          $cur:ident := { $cur with $cf:ident := default }
          let c ← ($(childFn c.sig (Name.mkSimple "shiefFlush")) c)
          $cur:ident := { $cur with $cf:ident := c }))
    -- List props that read this component's reactives: a selector pushes to the old and
    -- new key's instance; any other prop is recomputed for every live instance
    for (t, cl) in compTables, li in [:compTables.size] do
      let tf := tblField t
      let sT ← `(s)
      for lp in listProps[li]! do
        let setter := childFn cl.sig lp.setter
        match lp.sel? with
        | some (key, k) =>
          let dm := depMask rs key
          if dm == 0 then continue
          let lets ← hoist curT #[key]
          let selF := mkIdent (Name.mkSimple s!"selPrev_{k}")
          flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
            if ($mask &&& $(← u64Lit dm)) != 0 then
              $[$lets]*
              let v : UInt32 := $key
              let p := ($cur).$selF
              if v != p then
                let kc := ($cur).$tf
                $cur:ident := { $cur with $tf:ident := default }
                $cur:ident := { $cur with
                  $tf:ident := (kc.modifyAt (fun c => $setter c false) p).modifyAt (fun c => $setter c true) v,
                  $selF:ident := v }))
        | none =>
          let dm := depMask rs lp.expr
          if dm == 0 then continue
          let lets ← hoist curT #[lp.expr]
          let f ← if lp.fields.isEmpty && !lp.usesSlot then
              `(let v := $(lp.expr); fun _ _ c => $setter c v)
            else
              `(fun cols $sT c => $setter c $(← listPropAt cl.rowVar cl.slotVar lp
                  (colRead t.schema (← `(cols)) sT) sT))
          flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
            if ($mask &&& $(← u64Lit dm)) != 0 then
              $[$lets]*
              let kc := ($cur).$tf
              $cur:ident := { $cur with $tf:ident := default }
              $cur:ident := { $cur with $tf:ident := kc.mapLive ($f) }))
    for (t, cl) in compTables do
      let tf := tblField t
      flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
        if (($cur).$tf).hasDirty then
          let kc := ($cur).$tf
          $cur:ident := { $cur with $tf:ident := default }
          let kc ← kc.flushDirty $(childFn cl.sig (Name.mkSimple "shiefFlush"))
          $cur:ident := { $cur with $tf:ident := kc }))
    elabCommand (← `(command|
      def $iFlush:ident (rt : $st) : BaseIO $st := do
        let sb := rt.strBase
        let base := rt.base.raw
        let mut $cur:ident := rt
        let mut $mask:ident := rt.dirty
        $[$flushItems]*
        return { $cur with dirty := 0 }))

    -- Mount: props, then contexts
    let propBinders ← (props ++ ctxRs.map fun r => (rs.find? (·.field == r.field)).get!).mapM fun p =>
      `(bracketedBinder| ($(mkIdent p.name) : $(p.kind.typeSyntax)))
    let mut mountItems : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
    for s in signals do
      mountItems := mountItems.push (← `(Lean.Parser.Term.doSeqItem|
        let $(mkIdent s.name) : $(s.kind.typeSyntax) := $(s.init?.get!)))
    for m in memoOrder do
      mountItems := mountItems.push (← `(Lean.Parser.Term.doSeqItem|
        let $(mkIdent m.name) : $(m.kind.typeSyntax) := $(m.memo?.get!)))
    -- Children are mounted after the record (`shiefRest`), with the values at that point
    let mut restItems : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
    for c in cv.children, i in [:cv.children.size] do
      let args ← (c.props.map (·.2) ++ c.sig.ctxNeeds.map ctxValue).mapM (withReactives (← `(st)) rs)
      restItems := restItems.push (← `(Lean.Parser.Term.doSeqItem|
        let st := { st with $(childField i):ident := ← ($(childFn c.sig (Name.mkSimple "shiefMount")) Shief.Runtime.NodeId.none
          (Shief.Runtime.NodeId.mk (st.base.raw + $(lit c.slotOffset))) (st.hBase + $(lit childOffsets[i]!)) $args*) }))
    let mut stateVals : Array Term := #[← `(Shief.Runtime.NodeId.mk baseRaw), ← `(hBase), ← `(link.strBase), ← `(0), ← `(#[])]
    for r in rs do stateVals := stateVals.push (mkIdent r.name)
    for (_, ty, e) in vars do stateVals := stateVals.push (← `(($e : $ty)))
    for (_, fl) in rowTables do
      let wpr := 1 + fl.batchFields.foldl (· + ·.kind.u32Words) 0
      stateVals := stateVals.push (← `(Shief.Collection.KeyedList.empty
        (Shief.Runtime.NodeId.mk (baseRaw + $(lit fl.parentSlotOffset)))
        (Shief.Runtime.TemplateId.mk (link.tmplBase + $(lit fl.tmpl.id)).toUInt16)
        $(lit fl.tmpl.stride) $(lit wpr) hBase link.strBase))
    for (_, cl) in compTables, li in [:compTables.size] do
      stateVals := stateVals.push (← `(Shief.Collection.KeyedComps.empty
        (Shief.Runtime.NodeId.mk (baseRaw + $(lit cl.parentSlotOffset))) (hBase + $(lit listOffsets[li]!))))
    for _ in cv.children do
      stateVals := stateVals.push (← `(default))
    -- Each selector's key, as first rendered
    for lps in listProps do
      for lp in lps do
        if let some (key, _) := lp.sel? then stateVals := stateVals.push (← `(($key : UInt32)))
    -- The mount hook runs after the first render; what it changes is flushed right away
    let mountTail ← if mount?.isSome then
        `(Lean.Parser.Term.doSeqItem| let st ← (do
            let ((), st) ← $(mkIdent `shiefOnMount):ident st
            let st := { st with outbox := #[] }
            if st.dirty != 0 then $iFlush:ident st else pure st))
      else `(Lean.Parser.Term.doSeqItem| let st := st)
    let argIds : Array Term := (props ++ ctxRs).map fun p => mkIdent p.name
    -- State of a new instance (no DOM work)
    elabCommand (← `(command|
      @[inline] def $(mkIdent `shiefInit):ident (baseRaw hBase : UInt32) (link : Shief.Runtime.Link)
          $[$propBinders]* : $st := Id.run do
        $[$mountItems]*
        return ⟨$[$stateVals],*⟩))
    -- After the record: children, then the mount hook
    elabCommand (← `(command|
      def $(mkIdent `shiefRest):ident (st : $st) : BaseIO $st := do
        $[$restItems]*
        $mountTail:doSeqItem
        return st))
    let leafT ← if isLeaf then `(true) else `(false)
    elabCommand (← `(command|
      @[inline] def $(mkIdent `shiefMountInfo):ident (link : Shief.Runtime.Link) : Shief.Collection.MountInfo :=
        { tmpl := ⟨link.tmplBase.toUInt16⟩, stride := $(lit cv.shellTmpl.stride),
          recU32 := $(lit recU32), recF64 := $(lit recF64), leaf := $leafT }))
    -- One instance: a one-record `OP_MOUNT`
    elabCommand (← `(command|
      def $iMount:ident (parent anchor : Shief.Runtime.NodeId) (hBase : UInt32) $[$propBinders]* : BaseIO $st := do
        let link ← ST.Ref.get $iLink
        let baseRaw ← Shief.Runtime.OpBuf.allocNodesReuse $(lit cv.shellTmpl.stride)
        Shief.Runtime.OpBuf.mountHead ⟨link.tmplBase.toUInt16⟩ parent anchor 1 $(lit cv.shellTmpl.stride)
          ⟨baseRaw⟩ hBase $(lit recU32) $(lit recF64)
        let st := $(mkIdent `shiefInit):ident baseRaw hBase link $argIds*
        $(mkIdent `shiefRecord):ident st
        Shief.Runtime.OpBuf.mountEnd
        $(mkIdent `shiefRest):ident st))

    -- Dispatch: own handler tags, then child ranges and list ranges (with message delivery)
    let mT : Term := mkIdent `shiefMsg
    -- Delivery of one child message `m`: a bound event handler, a write to a context
    -- provided here, or (for other contexts) a bubble to our own parent
    -- `none` when the child type sends nothing (its `Out` is empty)
    let deliverChain (cs : CompSig) (evs : Array (Nat × Term)) : CommandElabM (Option Term) := do
      let ctor (n : Name) : Ident := mkCIdent (cs.fullName ++ n)
      let vT : Term := mkIdent `shiefV
      let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
      for (en, hasPayload) in cs.events, idx in [:cs.events.size] do
        let call ← match evs.find? (·.1 == idx) with
          | some (_, h) => if hasPayload then do pure (← completeCall actions h vT).1 else pure h
          | none => `(pure ())
        alts := alts.push (← if hasPayload
          then `(Lean.Parser.Term.matchAltExpr| | $(ctor (outEvent en)) $(mkIdent `shiefV) => ($call : $am Unit))
          else `(Lean.Parser.Term.matchAltExpr| | $(ctor (outEvent en)) => ($call : $am Unit)))
      for c in cs.ctxNeeds do
        let arm ← match provides.find? (·.1.ref.id == c.id) with
          | some (_, e) =>
            match (if e.raw.isIdent then signals.find? (·.name == e.raw.getId) else none) with
            | some s => `($(mkIdent (s.name ++ (Name.mkSimple "set"))) $vT)
            | none => `(pure ())
          | none => `($iBubble ($(mkIdent (outCtx c)) $vT))
        alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $(ctor (outCtx c)) $(mkIdent `shiefV) => ($arm : $am Unit)))
      if alts.isEmpty then return none
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $(ctor (`Out ++ `shiefNone)) => (pure () : $am Unit)))
      return some (← `(match $mT:term with $alts:matchAlt*))
    let mut chain ← `(pure ((), rt))
    for (t, cl) in compTables.reverse, li in (List.range compTables.size).reverse do
      let off := listOffsets[li]!
      let tf := tblField t
      let cs := cl.sig
      let deliver ← deliverChain cs cl.events
      let sv := mkIdent cl.slotVar
      let tail ← match deliver with
        | none => `(let _ := r; pure ((), rt))
        | some d => `(match r with
          | none => pure ((), rt)
          | some msgs =>
            if msgs.isEmpty then pure ((), rt) else
            let $sv:ident : Shief.Runtime.SlotId := Shief.Runtime.SlotId.mk s
            (do for $(mkIdent `shiefMsg):ident in msgs do $d:term : $am Unit) rt)
      chain ← `(if tag > $(lit off) && tag <= $(lit (off + cs.handlerCount)) then do
          let s ← Shief.Runtime.In.routeNext
          let kc := rt.$tf
          let rt := { rt with $tf:ident := default }
          let (r, kc) ← kc.dispatch (fun c => do
              let ((), c) ← ($(childFn cs (Name.mkSimple "shiefDispatch")) (tag - $(lit off)) slot c)
              let ob := c.outbox
              pure (ob, { c with outbox := #[] }))
            (fun c => c.dirty != 0) (Shief.Runtime.SlotId.mk s)
          let rt := { rt with $tf:ident := kc, dirty := if kc.hasDirty then rt.dirty ||| $sub else rt.dirty }
          $tail:term
        else $chain)
    for c in cv.children.reverse, i in (List.range cv.children.size).reverse do
      let off := childOffsets[i]!
      let cf := childField i
      let deliver ← deliverChain c.sig c.events
      let tail ← match deliver with
        | none => `(let _ := msgs; pure ((), rt))
        | some d => `(if msgs.isEmpty then pure ((), rt) else
            (do for $(mkIdent `shiefMsg):ident in msgs do $d:term : $am Unit) rt)
      chain ← `(if tag > $(lit off) && tag <= $(lit (off + c.sig.handlerCount)) then do
          let c := rt.$cf
          let rt := { rt with $cf:ident := default }
          let ((), c) ← ($(childFn c.sig (Name.mkSimple "shiefDispatch")) (tag - $(lit off)) slot c)
          let msgs := c.outbox
          let c := { c with outbox := #[] }
          let rt := { rt with $cf:ident := c, dirty := if c.dirty != 0 then rt.dirty ||| $sub else rt.dirty }
          $tail:term
        else $chain)
    let payloadT ← `(shiefPayload)
    for hb in cv.handlers.reverse do
      let (call, usesPayload) ← completeCall actions hb.expr payloadT
      let call ← match hb.slotVar? with
        | some sv => `(let $(mkIdent sv) : Shief.Runtime.SlotId := ⟨slot⟩; $call)
        | none => pure call
      let arm ← if usesPayload then
          `(do let shiefPayload ← Shief.Event.read $(mkCIdent hb.event); ($call : $am Unit) rt)
        else `(($call : $am Unit) rt)
      chain ← `(if tag == $(lit hb.tag) then $arm else $chain)
    for (a, tag, ty) in cbs do
      let arm ← if (actions.find? (·.name == a)).any (·.params.size == 1) then
          `(do let shiefPayload : $ty ← Shief.HostRepr.read; ($(mkIdent a) shiefPayload : $am Unit) rt)
        else `(($(mkIdent a) : $am Unit) rt)
      chain ← `(if tag == $(lit tag) then $arm else $chain)
    elabCommand (← `(command|
      def $iDispatch:ident (tag slot : UInt32) : $am Unit := fun rt => $chain))

    -- App root: link the manifest and export the WASM entry points
    if let some mstr := manifest? then
      let linked ← match link (← getEnv) desc with
        | .ok l => pure l
        | .error e => throwErrorAt stx e
      let host ← match linkHost (← getEnv) linked with
        | .ok h => pure h
        | .error e => throwErrorAt stx e
      try writeManifestFile mstr.getString linked host
      catch e => throwErrorAt mstr m!"Shief: failed to write manifest: {e.toMessageData}"
      let mut initItems : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
      for l in linked do
        let ref := mkCIdent (l.desc.sig.fullName ++ (Name.mkSimple "shiefLink"))
        initItems := initItems.push (← `(Lean.Parser.Term.doSeqItem|
          ST.Ref.set $ref ⟨$(lit l.strBase), $(lit l.tmplBase)⟩))
      let defaults : Array Term ← ctxNeeds.mapM fun c => do
        let some d := (shiefCtxExt.getState (← getEnv)).find? (·.ref.id == c.id)
          | throwErrorAt stx s!"Shief: unknown context {c.fullName}"
        pure (mkCIdent d.default)
      elabCommand (← `(command| initialize $iRef:ident : IO.Ref $st:ident ← IO.mkRef default))
      elabCommand (← `(command|
        @[export $(mkIdent `shief_lean_init):ident]
        def $iInit:ident (rootNodeId : UInt32) : BaseIO Unit := do
          $[$initItems]*
          let st ← ($iMount ⟨rootNodeId⟩ Shief.Runtime.NodeId.none 0 $defaults*)
          ST.Ref.set $iRef st
          Shief.Runtime.OpBuf.flush))
      elabCommand (← `(command|
        @[export $(mkIdent `shief_lean_dispatch_event):ident]
        def $iDisp:ident (tag slot : UInt32) : BaseIO Unit := do
          let rt ← ST.Ref.swap $iRef default
          let ((), rt) ← ($iDispatch tag slot rt)
          let rt := { rt with outbox := #[] }
          let rt ← ($iFlush rt)
          ST.Ref.set $iRef rt
          Shief.Runtime.OpBuf.flush))
  finally
    elabCommand (← `(command| end $nameId:ident))

@[command_elab shiefComponentCmd]
def elabShiefComponent : CommandElab := fun stx => do
  let `(command| shief_component $n:ident where $cls:shiefClause*) := stx | throwUnsupportedSyntax
  elabComponent stx n cls none

@[command_elab shiefAppCmd]
def elabShiefApp : CommandElab := fun stx => do
  let `(command| shief_app $n:ident $[manifest := $m?:str]? where $cls:shiefClause*) := stx
    | throwUnsupportedSyntax
  -- Default: `dist/<module>-manifest.js`
  let m := m?.getD (Syntax.mkStrLit s!"dist/{← getMainModule}-manifest.js")
  elabComponent stx n cls (some m)

end Shief.Compiler
