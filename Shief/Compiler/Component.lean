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

/-- Rewrites `t.isSelected slot` (for the list's own `slot`) to `repl` (`slot.raw == t✝sel`). -/
private partial def rewriteIsSelected (t slotVar : Name) (repl : Syntax) (stx : Syntax) : Syntax :=
  if matchIsSelected? t slotVar ⟨stx⟩ then repl
  else match stx with
    | .node info kind args => .node info kind (args.map (rewriteIsSelected t slotVar repl))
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

/-! ### Component specs

A parsed `shief_component`: what `elabSpec` turns into declarations. Inline `<For>` bodies
are turned into generated row components (more specs) first. -/

structure CompSpec where
  stx       : Syntax
  nameId    : Ident
  manifest? : Option (TSyntax `str) := none
  props     : Array Reactive := #[]
  signals   : Array Reactive := #[]
  memos     : Array Reactive := #[]
  tables    : Array TableDecl := #[]
  actions   : Array ActionDecl := #[]
  events    : Array EventDecl := #[]
  ctxUses   : Array (Name × CtxDecl) := #[]
  provides  : Array (CtxDecl × Term) := #[]
  vars      : Array (Name × Term × Term) := #[]
  view      : ViewNode
  mount?    : Option Term := none
  /-- Parse the view's root as SVG (a row rendered inside `<svg>`). -/
  svgRoot   : Bool := false

/-! ### Inline `<For>` bodies

`<For each={t} as=(row, slot)><li>…</li></For>` is rendered by a generated row component,
`<For each={t} as=(row, slot)><For✝P✝t … /></For>`, whose props are:
- the row fields the body reads (`row✝f`, passed `row.f`),
- the slot (`slot✝ : UInt32`, passed `slot.raw`) if the body reads it,
- the parent's props, signals and memos the body reads (same names),
- one `sel✝i : Bool` per keyed selector (`t.isSelected slot`, `slot.raw == key`), passed
  the selector itself, so that the parent pushes a selection change to two rows only.
Contexts the body reads are contexts of the row component. Each handler `on:x={h}` becomes
an event `h✝k` of the row component (with the DOM event's payload when `h` takes it),
handled by `h` in the parent, where `slot` is bound to the row's slot. -/

private structure RowGen where
  parent    : CompSpec
  tbl       : Name
  schema    : StoreSchema
  rowVar    : Name
  slotVar   : Name
  /-- `(Shief.Runtime.SlotId.mk slot✝)`, what `slot` becomes in the row component. -/
  slotT     : Syntax
  fields    : Array Name := #[]
  usesSlot  : Bool := false
  reactives : Array Name := #[]
  ctxs      : Array (Name × CtxDecl) := #[]
  sels      : Array Term := #[]
  events    : Array EventDecl := #[]
  actions   : Array ActionDecl := #[]
  /-- Parent side: the row component's event and its handler. -/
  handlers  : Array (String × Term) := #[]

private abbrev RowM := StateT RowGen CommandElabM

/-- The row component's prop holding the slot's raw id. -/
private def slotLocal (slotVar : Name) : Name := Name.mkSimple s!"{slotVar}✝"

/-- Replaces keyed selectors (`t.isSelected slot`, `slot.raw == key` with a `key` that reads
    neither the row nor the slot) by `sel✝i`, collecting them. -/
private partial def extractSels (tbl rowVar slotVar : Name) (stx : Syntax) : StateM (Array Term) Syntax := do
  let t : Term := ⟨stx⟩
  let isSel := matchIsSelected? tbl slotVar t || (matchSelector? slotVar t).any fun k =>
    let (kf, ks, kb) := rowSlotRefs rowVar slotVar k
    kf.isEmpty && !ks && kb.isNone
  if isSel then
    let sels ← get
    set (sels.push t)
    return mkIdentFrom stx (Name.mkSimple s!"sel✝{sels.size}")
  match stx with
  | .node info kind args => return .node info kind (← args.mapM (extractSels tbl rowVar slotVar))
  | s => return s

/-- `slot` → `(SlotId.mk slot✝)` and `slot.raw.rest` → `slot✝.rest`. -/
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

/-- Whether handler `h` takes the event's payload (see `completeCall`). -/
private def consumesPayload (actions : Array ActionDecl) (h : Term) : Bool :=
  let fnArgs? : Option (Name × Nat) :=
    if h.raw.isIdent then some (h.raw.getId, 0)
    else if h.raw.getKind == ``Lean.Parser.Term.app && h.raw[0].isIdent then
      some (h.raw[0].getId, h.raw[1].getArgs.size)
    else none
  match fnArgs? with
  | some (fn, n) => actions.any fun a => a.name == fn && a.params.size == n + 1
  | none => false

/-- A row expression as the row component sees it, recording what it reads. -/
private def rowExpr (e0 : Term) : RowM Term := do
  let g ← get
  let (e1, sels) := (extractSels g.tbl g.rowVar g.slotVar e0.raw).run g.sels
  let (fields, usesSlot, bare?) := rowSlotRefs g.rowVar g.slotVar ⟨e1⟩
  if let some b := bare? then
    throwErrorAt b s!"Shief: read the row's fields ('{g.rowVar}.field'), not '{g.rowVar}' itself"
  for f in fields do
    unless g.schema.fields.any (·.name == f) do
      throwErrorAt e0 s!"Shief: unknown field '{f}' on store '{g.schema.shortName}'"
  let ids := collectSyntaxIdents e1
  let rs := g.parent.props ++ g.parent.signals ++ g.parent.memos
  let reactives := (rs.map (·.name)).filter fun n => ids.contains n && !g.reactives.contains n
  let ctxs := g.parent.ctxUses.filter fun (n, _) => ids.contains n && !g.ctxs.any (·.1 == n)
  set { g with sels, usesSlot := g.usesSlot || usesSlot
               fields := fields.foldl (fun a f => if a.contains f then a else a.push f) g.fields
               reactives := g.reactives ++ reactives, ctxs := g.ctxs ++ ctxs }
  return ⟨renameSlot g.slotVar g.slotT (renameRowFields g.rowVar e1)⟩

/-- A row handler: an event of the row component, forwarded by a generated action.
    `payload` gives the event's payload type (only asked when `h` takes the payload). -/
private def rowHandler (h : Term) (payload : CommandElabM (Option Name)) : RowM Term := do
  let g ← get
  let (fs, _, bare?) := rowSlotRefs g.rowVar g.slotVar h
  if !fs.isEmpty || bare?.isSome then
    throwErrorAt h s!"Shief: a <For> row's handler can use '{g.slotVar}', not the row ('{g.rowVar}')"
  let k := g.handlers.size
  let en := Name.mkSimple s!"h✝{k}"
  let fwd := Name.mkSimple s!"fwd✝{k}"
  let ty? ← if consumesPayload g.parent.actions h then payload else pure none
  let emit := mkIdent (en ++ `emit)
  let vId := mkIdent `v
  let (params, body) ← match ty? with
    | some ty => pure (#[(`v, mkCIdent ty, ty)], ← `($emit:ident $vId:ident))
    | none => pure (#[], ← `($emit:ident))
  set { g with events := g.events.push { name := en, payload := ty?.map mkCIdent }
               actions := g.actions.push { name := fwd, params, body }
               handlers := g.handlers.push (s!"h✝{k}", h) }
  return mkIdent fwd

/-- The payload type of `shief_event` `ev` (`Shief.Event α`), if it is a type constant. -/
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
  | .forNode _ _ _ _ s =>
    throwErrorAt s "Shief: a <For> row cannot contain another <For> (make the row a component with its own table)"
  | .elem tag attrs chs s => do
    let attrs ← attrs.mapM fun a => match a with
      | .staticAttr .. => pure a
      | .dynAttr "ref" _ astx => throwErrorAt astx "Shief: ref is not supported in a <For> row"
      | .dynAttr k e astx => return .dynAttr k (← rowExpr e) astx
      | .dynClass e astx => return .dynClass (← rowExpr e) astx
      | .toggleClass c e astx => return .toggleClass c (← rowExpr e) astx
      | .dynProp p e astx => return .dynProp p (← rowExpr e) astx
      | .styleProp p e astx => return .styleProp p (← rowExpr e) astx
      | .event ev h astx => do
        let payload : CommandElabM (Option Name) :=
          if tag.front.isUpper then do
            let some d := findComp? (← getEnv) (← getCurrNamespace) (tagName tag)
              | throwErrorAt s s!"Shief: unknown component <{tag}>"
            let some (_, p) := d.sig.events.find? (·.1 == Name.mkSimple ev)
              | throwErrorAt astx s!"Shief: <{tag}> has no event '{ev}'"
            pure p
          else domEventPayload ev astx
        return .event ev (← rowHandler h payload) astx
    return .elem tag attrs (← chs.mapM rowNode) s

/-- The row component for an inline `<For>` body, and the `<For>`'s new body. -/
private def rowComponent (spec : CompSpec) (inSvg : Bool) (tbl rowVar slotVar : Name)
    (body : ViewNode) (fstx : Syntax) : CommandElabM (CompSpec × ViewNode) := do
  let some t := spec.tables.find? (·.name == tbl)
    | throwErrorAt fstx s!"Shief: <For> references undeclared table '{tbl}'"
  let slotT ← `((Shief.Runtime.SlotId.mk $(mkIdent (slotLocal slotVar))))
  let (view, g) ← (rowNode body).run { parent := spec, tbl, schema := t.schema, rowVar, slotVar, slotT }
  let str (n : Name) : String := n.toString (escape := false)
  let prop (n : Name) (kind : ValKind) : Reactive :=
    { name := n, kind, field := fld "sig_" n, bit := 0, isProp := true, stx := fstx }
  let mut props : Array Reactive := #[]
  let mut attrs : Array ViewAttr := #[]
  for f in g.fields do
    let some sf := t.schema.findField? f | throwErrorAt fstx s!"Shief: unknown field '{f}'"
    let n := rowFieldLocal rowVar f
    props := props.push (prop n sf.kind)
    attrs := attrs.push (.dynAttr (str n) (mkIdent (rowVar ++ f)) fstx)
  if g.usesSlot then
    props := props.push (prop (slotLocal slotVar) .u32)
    attrs := attrs.push (.dynAttr (str (slotLocal slotVar)) (mkIdent (slotVar ++ `raw)) fstx)
  let rs := spec.props ++ spec.signals ++ spec.memos
  for n in g.reactives do
    let some r := rs.find? (·.name == n) | continue
    props := props.push (prop n r.kind)
    attrs := attrs.push (.dynAttr (str n) (mkIdent n) fstx)
  for e in g.sels, i in [:g.sels.size] do
    let n := Name.mkSimple s!"sel✝{i}"
    props := props.push (prop n .bool)
    attrs := attrs.push (.dynAttr (str n) e fstx)
  for (en, h) in g.handlers do
    attrs := attrs.push (.event en h fstx)
  let genName := s!"For✝{(str spec.nameId.getId).replace "." "✝"}✝{str tbl}"
  let row : CompSpec := {
    stx := fstx, nameId := mkIdent (Name.mkSimple genName), props, events := g.events
    actions := g.actions, ctxUses := g.ctxs, view, svgRoot := inSvg }
  return (row, .elem genName attrs #[] body.stx)

/-- Replaces each inline `<For>` body by a generated row component. -/
private partial def desugarFors (spec : CompSpec) : CommandElabM (Array CompSpec × CompSpec) := do
  let rootSvg := spec.svgRoot || match spec.view with
    | .elem t .. => isSvgOnlyTag t
    | _ => false
  let (view, rows) ← (go spec rootSvg spec.view).run #[]
  return (rows, { spec with view })
where
  go (spec : CompSpec) (inSvg : Bool) : ViewNode → StateT (Array CompSpec) CommandElabM ViewNode
    | .elem tag attrs chs s => do
      let inner := inSvg || tag == "svg"
      return .elem tag attrs (← chs.mapM (go spec inner)) s
    | .showNode c chs s => return .showNode c (← chs.mapM (go spec inSvg)) s
    | n@(.forNode tbl rv sv body fs) => do
      match body with
      | #[b@(.elem tag ..)] =>
        if tag.front.isUpper then return n
        let (row, b') ← rowComponent spec inSvg tbl rv sv b fs
        modify (·.push row)
        return .forNode tbl rv sv #[b'] fs
      | _ => return n
    | n => pure n

private def parseSpec (stx : Syntax) (nameId : Ident) (clauses : Array (TSyntax `shiefClause))
    (manifest? : Option (TSyntax `str)) : CommandElabM CompSpec := do
  let isApp := manifest?.isSome
  let short := nameId.getId
  let currNs ← getCurrNamespace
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
  let some view := view? | throwErrorAt stx s!"Shief: '{short}' is missing a view"
  return { stx, nameId, manifest?, props, signals, memos, tables, actions, events, ctxUses,
           provides, vars, view, mount? }

set_option maxHeartbeats 2000000 in
private def elabSpec (spec : CompSpec) : CommandElabM Unit := do
  let stx := spec.stx
  let nameId := spec.nameId
  let manifest? := spec.manifest?
  let short := nameId.getId
  let currNs ← getCurrNamespace
  let fullName := currNs ++ short
  let env ← getEnv
  let props := spec.props
  let mut signals := spec.signals
  let memos := spec.memos
  let tables := spec.tables
  let mut actions := spec.actions
  let events := spec.events
  let ctxUses := spec.ctxUses
  let provides := spec.provides
  let vars := spec.vars
  let viewNode := spec.view
  let mut mount? := spec.mount?

  -- 2. Lower the view
  let resolve : Resolvers := {
    comp := fun n => pure ((findComp? env currNs n).map (·.sig))
    event := fun n => pure ((findEvent? env currNs n.toName).map (·.fullName)) }
  let cv ← lowerView resolve (tables.map fun t => (t.name, t.schema)) viewNode spec.svgRoot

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

  if rs.size > 63 then
    throwErrorAt stx s!"Shief: '{short}' needs {rs.size} dirty bits; a component supports 63 (split it into child components)"

  -- 7. Each table is rendered by one `<For>`: one component instance per row
  let mut compTables : Array (TableDecl × CompListBinding) := #[]
  for t in tables do
    let compsFor := cv.compLists.filter (·.tableName == t.name)
    let some cl := compsFor[0]? | throwErrorAt t.stx s!"Shief: table '{t.name}' must be rendered by a <For>"
    if compsFor.size > 1 then
      throwErrorAt t.stx s!"Shief: table '{t.name}' must be rendered by exactly one <For>"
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
      let e : Term ← if selTables.contains t.name then do
          let repl ← `(($(mkIdent (cl.slotVar ++ `raw)) == $(mkIdent (selSignal t.name))))
          pure ⟨rewriteIsSelected t.name cl.slotVar repl e0.raw⟩
        else pure e0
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
  let isLeaf := cv.children.isEmpty && tables.isEmpty && mount?.isNone
  let stateless := isLeaf && signals.isEmpty && memos.isEmpty && vars.isEmpty && provides.isEmpty &&
    rs.size ≤ 32
  let sig : CompSig := {
    fullName, handlerCount := nextTag
    props := props.map fun p => (p.name, p.kind)
    events := ← events.mapM fun e => do pure (e.name, ← e.payload.mapM resolveGlobalConstNoOverload)
    ctxNeeds, stateless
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
  let desc : CompDesc := {
    sig, children := childTypes
    js := { strings, events := cv.events, shell := cv.shellTmpl, record := recFields }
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
    -- What a list keeps per instance: nothing for a stateless type
    let instTy (s : CompSig) : CommandElabM Term :=
      if s.stateless then `(Unit) else `($(childState s))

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
    for (t, cl) in compTables do
      fields := fields.push (← `(Parser.Command.structSimpleBinder|
        $(tblField t):ident : Shief.Collection.KeyedComps $(colsTy t) $(← instTy cl.sig) := default))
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

    -- Component-list tables: one instance per row
    -- An instance's prop values: each prop's expression with the row (`rowField`), the slot
    -- (`sT`) and this component's reactives (read from `rtT` in `lets`, outside of closures)
    let propArgs (li : Nat) (rtT sT : Term) (rowField : Name → CommandElabM Term)
        : CommandElabM (Array (TSyntax `Lean.Parser.Term.doSeqItem) × Array Term) := do
      let cl := compTables[li]!.2
      let lps := listProps[li]!
      let mut lets ← hoist rtT (lps.filterMap fun lp => if lp.sel?.isNone then some lp.expr else none)
      let mut args : Array Term := #[]
      for lp in lps, i in [:lps.size] do
        match lp.sel? with
        | some (_, k) =>
          let x := mkIdent (Name.mkSimple s!"shiefSelPrev{k}")
          lets := lets.push (← `(Lean.Parser.Term.doSeqItem|
            let $x:ident := ($rtT).$(mkIdent (Name.mkSimple s!"selPrev_{k}")):ident))
          args := args.push (← `(($sT == $x)))
        | none =>
          if lp.fields.isEmpty && !lp.usesSlot then
            let x := mkIdent (Name.mkSimple s!"shiefPv{i}")
            lets := lets.push (← `(Lean.Parser.Term.doSeqItem| let $x:ident := $(lp.expr)))
            args := args.push x
          else
            args := args.push (← listPropAt cl.rowVar cl.slotVar lp rowField sT)
      return (lets, args)
    -- A stateless instance's dirty bits: bit `i` for its `i`-th prop (contexts follow props)
    let bitsOf (idxs : Array Nat) : CommandElabM Term :=
      `(($(lit (idxs.foldl (fun m i => m ||| (1 <<< i)) 0)) : UInt32))
    for (t, cl) in compTables, li in [:compTables.size] do
      let tf := tblField t
      let row := rowTy t
      let cs := cl.sig
      let ns (n : String) : Ident := mkIdent (t.name ++ Name.mkSimple n)
      let kcTy ← `(Shief.Collection.KeyedComps $(colsTy t) $(← instTy cs))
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
      let lps := listProps[li]!
      let rT ← `(r)
      let sT ← `(s)
      let colsT ← `(cols)
      let fromRow (f : Name) : CommandElabM Term := `(($rT).$(mkIdent f))
      let fromCols := colRead t.schema colsT sT
      let bindRowSlot (lp : ListProp) (rowField : Name → CommandElabM Term) :=
        listPropAt cl.rowVar cl.slotVar lp rowField sT
      -- Mount: each instance's record (and state), from its row
      let (preLets, mountArgs) ← propArgs li (← `(rt)) sT fromRow
      let mountFn ← if cs.stateless then
          `(fun $sT base $rT => $(childFn cs `shiefRecordP) $mountArgs*)
        else do
          let recFn := childFn cs `shiefRecord
          `(fun $sT base $rT => do
            let c := $(childFn cs `shiefInit) base hb link $mountArgs*
            ($recFn:ident c)
            pure c)
      let restFn ← if cs.stateless then `(fun c => pure c) else `($(childFn cs `shiefRest))
      let seedFn := ns "appendBatchSeed"
      let clearFn := ns "clear"
      -- The one append: `count` rows from `step` (threading `seed`), mounted in one batch
      elabCommand (← `(command|
        @[inline] def $seedFn:ident {α : Type} [Inhabited α] (count : UInt32) (seed : α)
            (step : α → UInt32 → α × $row) : $am α := fun rt => do
          let hb := rt.hBase + $(lit listOffsets[li]!)
          let link ← ST.Ref.get $(childFn cs `shiefLink)
          $[$preLets]*
          let kc := rt.$tf
          let rt := { rt with $tf:ident := default }
          let (a, kc) ← kc.append ($(childFn cs `shiefMountInfo) link) $mountFn $restFn step count seed
          pure (a, { rt with $tf:ident := kc })))
      elabCommand (← `(command|
        @[inline] def $(ns "appendBatch"):ident (count : UInt32) (gen : UInt32 → $row) : $am Unit :=
          $seedFn count () (fun u i => (u, gen i))))
      -- A new row's slot is the next unused one
      elabCommand (← `(command| @[inline] def $(ns "add"):ident (r : $row) : $am Shief.Runtime.SlotId := fun rt => do
        let kc := rt.$tf:ident
        let s : Shief.Runtime.SlotId := ⟨kc.states.size.toUInt32⟩
        let ((), rt) ← $seedFn:ident 1 () (fun u _ => (u, r)) rt
        pure (s, rt)))
      elabCommand (← `(command| @[inline] def $(ns "push"):ident (r : $row) : $am Unit :=
        $seedFn 1 () (fun u _ => (u, r))))
      let unmountT (detach : Bool) : CommandElabM Term := do
        let dT ← if detach then `(true) else `(false)
        if cs.stateless then `(fun b _ => $(childFn cs `shiefUnmountBase) b $dT)
        else `(fun _ c => $(childFn cs `shiefUnmount) c $dT)
      let leafT ← `($(childFn cs `shiefLeaf))
      let release ← unmountT false
      elabCommand (← `(command| def $(ns "removeSlot"):ident (slot : Shief.Runtime.SlotId) : $am Unit :=
        $withId (Shief.Collection.KeyedComps.removeSlot $(← unmountT true) slot)))
      if selTables.contains t.name then
        let selSet := mkIdent (selSignal t.name ++ (Name.mkSimple "set"))
        let selF := mkIdent (fld "sig_" (selSignal t.name))
        elabCommand (← `(command| def $(ns "clear"):ident : $am Unit := fun rt => do
          let ((), rt) ← ($withId:ident (Shief.Collection.KeyedComps.clear $leafT $release)) rt
          ($selSet:ident Shief.Runtime.INVALID_ID) rt))
        elabCommand (← `(command| @[inline] def $(ns "selectSlot"):ident (slot : Shief.Runtime.SlotId) : $am Unit := fun rt =>
          if Shief.Collection.KeyedComps.isLive rt.$tf slot then $selSet slot.raw rt else pure ((), rt)))
        elabCommand (← `(command| @[inline] def $(ns "isSelected"):ident (slot : Shief.Runtime.SlotId) : $am Bool := fun rt =>
          pure (slot.raw == rt.$selF, rt)))
        elabCommand (← `(command| @[inline] def $(ns "selected"):ident : $am Shief.Runtime.SlotId := fun rt =>
          pure (⟨rt.$selF⟩, rt)))
      else
        elabCommand (← `(command| def $(ns "clear"):ident : $am Unit :=
          $withId (Shief.Collection.KeyedComps.clear $leafT $release)))
      elabCommand (← `(command|
        @[inline] def $(ns "replaceAllSeed"):ident {α : Type} [Inhabited α] (count : UInt32) (seed : α)
            (step : α → UInt32 → α × $row) : $am α := fun rt => do
          let ((), rt) ← $clearFn:ident rt
          $seedFn:ident count seed step rt))
      elabCommand (← `(command| @[inline] def $(ns "replaceAll"):ident (count : UInt32) (gen : UInt32 → $row) : $am Unit :=
        $(ns "replaceAllSeed") count () (fun u i => (u, gen i))))
      elabCommand (← `(command| def $(ns "moveToEnd"):ident (slot : Shief.Runtime.SlotId) : $am Unit :=
        $withId (Shief.Collection.KeyedComps.moveToEnd slot)))
      elabCommand (← `(command| def $(ns "swapVisual"):ident (i j : UInt32) : $am Unit :=
        $withId (Shief.Collection.KeyedComps.swapVisual i j)))
      -- Writing a field marks the props that read it: a stateful instance gets them
      -- recomputed from the updated columns, a stateless one only the dirty bits
      for sf in t.schema.fields do
        let ty := sf.kind.typeSyntax
        let colTy ← sf.kind.colTypeSyntax
        let col := mkIdent sf.colName
        let boundIdx := (List.range lps.size).toArray.filter fun i =>
          lps[i]!.sel?.isNone && lps[i]!.fields.contains sf.name
        let bound := boundIdx.map (lps[·]!)
        let (lets, bitsT, pushT) ← if cs.stateless then do
            pure (#[], ← bitsOf boundIdx, ← `(fun _ _ c => c))
          else do
            let mut pushBody ← `(c)
            for lp in bound do
              pushBody ← `($(childFn cs lp.setter) $pushBody $(← bindRowSlot lp fromCols))
            let bitsT ← if bound.isEmpty then `((0 : UInt32)) else `((1 : UInt32))
            pure (← hoist (← `(rt)) (bound.map (·.expr)), bitsT, ← `(fun cols $sT c => $pushBody))
        let modifyField ← `(Shief.Collection.KeyedComps.modifyField (Col := $colTy) (α := $ty)
          (fun c => c.$col) (fun c x => { c with $col:ident := x }) $bitsT $pushT)
        elabCommand (← `(command| def $(ns s!"set_{sf.name}"):ident (slot : Shief.Runtime.SlotId) (v : $ty) : $am Unit := fun rt => do
          $[$lets]*
          ($withId:ident ($modifyField slot fun _ => v)) rt))
        elabCommand (← `(command| def $(ns s!"modify_{sf.name}"):ident (slot : Shief.Runtime.SlotId) (g : $ty → $ty) : $am Unit := fun rt => do
          $[$lets]*
          ($withId:ident ($modifyField slot g)) rt))
        elabCommand (← `(command| def $(ns s!"updateEvery_{sf.name}"):ident (step : UInt32) (g : $ty → $ty) : $am Unit := fun rt => do
          $[$lets]*
          ($withId:ident (Shief.Collection.KeyedComps.updateEvery (Col := $colTy) (α := $ty)
            (fun c => c.$col) (fun c x => { c with $col:ident := x }) $bitsT $pushT step g)) rt))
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
    -- A stateless type in a list has no `State`: its record and its patches take the prop
    -- values, and unmounting takes its first handle
    if stateless then
      let pBinders ← rs.mapM fun r => `(bracketedBinder| ($(mkIdent r.name) : $(r.kind.typeSyntax)))
      let mut writes : Array Term := #[]
      for op in shellOps do
        writes := writes ++ (← recordOf (← `(st)) #[] op).2
      elabCommand (← `(command| @[inline] def $(mkIdent `shiefRecordP):ident $[$pBinders]* : BaseIO Unit :=
        $(← doSeq writes)))
      let maskT ← `(mask)
      let mut patches : Array Term := #[]
      for op in shellOps do
        if op.mask == 0 then continue
        let t ← shellOpTerm (← `(st)) sbT baseT #[] op
        patches := patches.push (← `(if ($maskT &&& $(← u64Lit op.mask)) != 0 then $t else pure ()))
      elabCommand (← `(command|
        def $(mkIdent `shiefPatch):ident (base sb : UInt32) (mask : UInt64) $[$pBinders]* : BaseIO Unit :=
          $(← doSeq patches)))
      elabCommand (← `(command|
        def $(mkIdent `shiefUnmountBase):ident (base : UInt32) (detach : Bool) : BaseIO Unit := do
          if detach then Shief.Runtime.OpBuf.removeNode ⟨base⟩
          Shief.Runtime.OpBuf.releaseNodes ⟨base⟩ $(lit cv.shellTmpl.stride)))


    -- Unmount: release every handle of the instance and its subtree (`detach` also removes its DOM)
    let mut unmountItems : Array Term := #[]
    for c in cv.children, i in [:cv.children.size] do
      unmountItems := unmountItems.push (← `($(childFn c.sig `shiefUnmount) st.$(childField i) false))
    for (t, cl) in compTables do
      let f ← if cl.sig.stateless then `(fun b _ => $(childFn cl.sig `shiefUnmountBase) b false)
        else `(fun _ c => $(childFn cl.sig `shiefUnmount) c false)
      unmountItems := unmountItems.push (← `(st.$(tblField t).forEach $f))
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
    -- new key's instance; any other prop is recomputed for every live instance (a
    -- stateless instance only gets the prop's dirty bit)
    for (t, cl) in compTables, li in [:compTables.size] do
      let tf := tblField t
      let sT ← `(s)
      for lp in listProps[li]!, i in [:listProps[li]!.size] do
        let setter := childFn cl.sig lp.setter
        let bitT ← if cl.sig.stateless then bitsOf #[i] else `((1 : UInt32))
        match lp.sel? with
        | some (key, k) =>
          let dm := depMask rs key
          if dm == 0 then continue
          let lets ← hoist curT #[key]
          let selF := mkIdent (Name.mkSimple s!"selPrev_{k}")
          let (offF, onF) ← if cl.sig.stateless then pure (← `(fun c => c), ← `(fun c => c))
            else pure (← `(fun c => $setter c false), ← `(fun c => $setter c true))
          flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
            if ($mask &&& $(← u64Lit dm)) != 0 then
              $[$lets]*
              let v : UInt32 := $key
              let p := ($cur).$selF
              if v != p then
                let kc := ($cur).$tf
                $cur:ident := { $cur with $tf:ident := default }
                $cur:ident := { $cur with
                  $tf:ident := (kc.modifyAt $offF $bitT p).modifyAt $onF $bitT v,
                  $selF:ident := v }))
        | none =>
          let dm := depMask rs lp.expr
          if dm == 0 then continue
          let (lets, f) ← if cl.sig.stateless then pure (#[], ← `(fun _ _ c => c))
            else if lp.fields.isEmpty && !lp.usesSlot then
              pure (← hoist curT #[lp.expr], ← `(let v := $(lp.expr); fun _ _ c => $setter c v))
            else
              pure (← hoist curT #[lp.expr], ← `(fun cols $sT c => $setter c $(← listPropAt cl.rowVar cl.slotVar lp
                  (colRead t.schema (← `(cols)) sT) sT)))
          flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
            if ($mask &&& $(← u64Lit dm)) != 0 then
              $[$lets]*
              let kc := ($cur).$tf
              $cur:ident := { $cur with $tf:ident := default }
              $cur:ident := { $cur with $tf:ident := kc.mapLive $f $bitT }))
    for (t, cl) in compTables, li in [:compTables.size] do
      let tf := tblField t
      let cs := cl.sig
      -- A stateless instance is patched with its props computed from the columns. The
      -- patch reads this component's state and the row type's link from `env`, so that it
      -- closes over nothing and `flushDirty` is specialized to it.
      let flushFn ← if cs.stateless then do
          let sT ← `(s)
          let rtT ← `(rt)
          let (lets, args) ← propArgs li rtT sT (colRead t.schema (← `(cols)) sT)
          let patch := childFn cs `shiefPatch
          `(fun kc => do
              let link ← ST.Ref.get $(childFn cs `shiefLink)
              kc.flushDirty ($cur, link) (fun env cols $sT base bits _ => do
                let rt := env.1
                $[$lets]*
                ($patch:ident base env.2.strBase bits.toUInt64 $args*)))
        else `(fun kc => kc.flushDirty () (fun _ _ _ _ _ c => $(childFn cs (Name.mkSimple "shiefFlush")) c))
      flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
        if (($cur).$tf).hasDirty then
          let kc := ($cur).$tf
          $cur:ident := { $cur with $tf:ident := default }
          let kc ← (($flushFn) kc)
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
    elabCommand (← `(command| @[inline] def $(mkIdent `shiefLeaf):ident : Bool := $leafT))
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
      for (en, payload?) in cs.events, idx in [:cs.events.size] do
        let hasPayload := payload?.isSome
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
      let childDispatch := childFn cs (Name.mkSimple "shiefDispatch")
      -- A stateless instance gets a `State` for the event, built from its row
      let (lets, stepT, isDirtyT) ← if cs.stateless then do
          let sT ← `(sl)
          let (lets, args) ← propArgs li (← `(rt)) sT (colRead t.schema (← `(cols)) sT)
          let lets := lets ++ #[← `(Lean.Parser.Term.doSeqItem| let link ← ST.Ref.get $(childFn cs `shiefLink)),
            ← `(Lean.Parser.Term.doSeqItem| let hb := rt.hBase + $(lit off))]
          pure (lets, ← `(fun cols $sT base _ => do
              let c := $(childFn cs `shiefInit) base hb link $args*
              let ((), c) ← ($childDispatch (tag - $(lit off)) c)
              pure (c.outbox, ())), ← `(fun _ => false))
        else pure (#[], ← `(fun _ _ _ c => do
              let ((), c) ← ($childDispatch (tag - $(lit off)) c)
              let ob := c.outbox
              pure (ob, { c with outbox := #[] })), ← `(fun c => c.dirty != 0))
      chain ← `(if tag > $(lit off) && tag <= $(lit (off + cs.handlerCount)) then do
          let s ← Shief.Runtime.In.routeNext
          $[$lets]*
          let kc := rt.$tf
          let rt := { rt with $tf:ident := default }
          let (r, kc) ← kc.dispatch $stepT $isDirtyT (Shief.Runtime.SlotId.mk s)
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
          let ((), c) ← ($(childFn c.sig (Name.mkSimple "shiefDispatch")) (tag - $(lit off)) c)
          let msgs := c.outbox
          let c := { c with outbox := #[] }
          let rt := { rt with $cf:ident := c, dirty := if c.dirty != 0 then rt.dirty ||| $sub else rt.dirty }
          $tail:term
        else $chain)
    let payloadT ← `(shiefPayload)
    for hb in cv.handlers.reverse do
      let (call, usesPayload) ← completeCall actions hb.expr payloadT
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
      def $iDispatch:ident (tag : UInt32) : $am Unit := fun rt => $chain))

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
        def $iDisp:ident (tag : UInt32) : BaseIO Unit := do
          let rt ← ST.Ref.swap $iRef default
          let ((), rt) ← ($iDispatch tag rt)
          let rt := { rt with outbox := #[] }
          let rt ← ($iFlush rt)
          ST.Ref.set $iRef rt
          Shief.Runtime.OpBuf.flush))
  finally
    elabCommand (← `(command| end $nameId:ident))

/-- Parses a component, generates its inline `<For>` rows, then elaborates them and it. -/
private def elabComponent (stx : Syntax) (nameId : Ident) (clauses : Array (TSyntax `shiefClause))
    (manifest? : Option (TSyntax `str)) : CommandElabM Unit := do
  let (rows, spec) ← desugarFors (← parseSpec stx nameId clauses manifest?)
  for r in rows do elabSpec r
  elabSpec spec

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
