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
  - `hBase`: offset of its handler tags (parents give each static child a tag range; a
    list's instances start at 0, and events reach them by (list tag, slot) pairs),
  - `pBase`: offset of its binding functions (`PATCH`) in the linked manifest (from `shiefLink`).

  Each component has its own dirty bits (props, signals, memos, row selections): one
  `UInt64`, or more for more than 63 of them. `shiefFlush` updates memos in topological
  order, patches bindings, pushes changed props into children and then flushes the children.

  A component may render itself (in a `<For>` or `<Show>`), and components in a `mutual`
  block may render each other, through erased interfaces; a component with type
  parameters or `slot` clauses is a template, made into a component for each use. See
  "Recursion", "Templates" and "Groups" below.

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

/-- A type parameter of a template: `(α : Type)`. -/
declare_syntax_cat shiefTypeParam
syntax "(" ident " : " &"Type" ")" : shiefTypeParam

/-- A value a scoped slot's content reads: `(x : α)`. -/
declare_syntax_cat shiefSlotParam
syntax "(" ident " : " term ")" : shiefSlotParam

declare_syntax_cat shiefClause (behavior := both)
syntax &"prop" ident " : " term:max : shiefClause
syntax &"event" ident (" : " ident)? : shiefClause
syntax "signal " ident " : " term " := " term : shiefClause
syntax "memo "   ident " : " term " := " term : shiefClause
syntax "table "  ident " : " ident : shiefClause
syntax "action " ident shiefParam* " := " term : shiefClause
syntax "view " "{" shiefViewNode "}" : shiefClause
syntax &"context" ident : shiefClause
syntax &"var" ident " : " term " := " term : shiefClause
syntax &"provide" ident " := " term : shiefClause
syntax &"mount" " := " term : shiefClause
syntax &"slot" ident shiefSlotParam* : shiefClause

syntax (name := shiefComponentCmd)
  "shief_component " ident (ppSpace shiefTypeParam)* " where" ppLine withPosition((colGe shiefClause)+) : command

syntax (name := shiefAppCmd)
  "shief_app " ident (&"manifest" ":=" str)? " where" ppLine withPosition((colGe shiefClause)+) : command

/-! ### Parsed declarations -/

/-- A prop, context, signal or memo: one dirty bit and one `State` field each. Its type is
    any type with `BEq` and `Inhabited`. -/
structure Reactive where
  name   : Name
  ty     : Term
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
  /-- A `<Show>`'s region: the memo that says whether its one row is there. -/
  show?  : Option Name := none
  /-- An array `<For>`'s table: the reactive holding its rows, and the key function
      (`fun row => k`; `none`: by position). -/
  each?  : Option (Name × Option Term) := none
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
/-! ### Dirty bits

An instance's dirty bits are one `UInt64` (`dirty`) when it has at most 63 reactives: bit
`i` for reactive `i`, bit 63 for "something below needs a flush". With more, word 0 keeps
62 reactives, bit 62 says "an extra word is dirty", and the rest go in `dirty1`, `dirty2`,
…, 64 each. So `dirty != 0` always says whether the instance needs a flush. -/

/-- A set of dirty bits, one `UInt64` per word. -/
private abbrev Mask := Array UInt64

/-- Number of dirty words for `n` reactives. -/
private def wordCount (n : Nat) : Nat := if n ≤ 63 then 1 else 1 + (n - 62 + 63) / 64

/-- Reactive `i` of `n`: its word and bit. -/
private def bitPos (n i : Nat) : Nat × Nat :=
  if n ≤ 63 || i < 62 then (0, i) else (1 + (i - 62) / 64, (i - 62) % 64)

/-- Bit 62 of word 0 when there are extra words: one of them is dirty. -/
private def extBit : UInt64 := (1 : UInt64) <<< 62

private def Mask.zero (n : Nat) : Mask := Array.replicate (wordCount n) 0
private def Mask.isZero (m : Mask) : Bool := m.all (· == 0)
private def Mask.or (a b : Mask) : Mask := a.zipWith (· ||| ·) b
private def Mask.add (n : Nat) (m : Mask) (i : Nat) : Mask :=
  let (w, b) := bitPos n i
  m.modify w (· ||| ((1 : UInt64) <<< b.toUInt64))

/-- The bit of reactive `r` among `n`. -/
private def bitOf (n : Nat) (r : Reactive) : Mask := (Mask.zero n).add n r.bit

/-- Bits of the reactives an expression mentions (syntactically). -/
private def depMask (rs : Array Reactive) (e : Term) : Mask :=
  let ids := collectSyntaxIdents e.raw
  rs.foldl (fun m r => if ids.contains r.name then m.add rs.size r.bit else m) (Mask.zero rs.size)

/-- The `State` field holding dirty word `k`. -/
private def dirtyField (k : Nat) : Name := if k == 0 then `dirty else Name.mkSimple s!"dirty{k}"

/-- The flush's local copy of dirty word `k`. -/
private def maskVar (k : Nat) : Ident := mkIdent (if k == 0 then `mask else Name.mkSimple s!"mask{k}")

/-- `(mask &&& c₀) != 0 || (mask1 &&& c₁) != 0 …` over the non-zero words of `m`. -/
private def maskTest (m : Mask) : CommandElabM Term := do
  let mut t? : Option Term := none
  for w in m, k in [:m.size] do
    if w == 0 then continue
    let c ← `(($(maskVar k) &&& $(← u64Lit w)) != 0)
    t? ← match t? with
      | none => pure (some c)
      | some t => some <$> `($t || $c)
  return t?.getD (← `(false))

/-- `{ rt with f := v }` with reactive `r`'s dirty bit set (one update). -/
private def setMarked (n : Nat) (r : Reactive) (rt v : Term) : CommandElabM Term := do
  let (w, b) := bitPos n r.bit
  let f := mkIdent r.field
  let bit ← u64Lit ((1 : UInt64) <<< b.toUInt64)
  if w == 0 then `({ $rt with $f:ident := $v, dirty := ($rt).dirty ||| $bit })
  else
    let d := mkIdent (dirtyField w)
    `({ $rt with $f:ident := $v, $d:ident := ($rt).$d ||| $bit, dirty := ($rt).dirty ||| $(← u64Lit extBit) })

/-- The memo flush's `mask… := mask… ||| bit` for reactive `r`. -/
private def markMask (n : Nat) (r : Reactive) : CommandElabM (TSyntax `Lean.Parser.Term.doSeqItem) := do
  let (w, b) := bitPos n r.bit
  let v := maskVar w
  `(Lean.Parser.Term.doSeqItem| $v:ident := $v ||| $(← u64Lit ((1 : UInt64) <<< b.toUInt64)))

/-- `let x := rt.sig_x; ...; e` for the reactives `e` mentions. -/
private def withReactives (rt : Term) (rs : Array Reactive) (e : Term) : CommandElabM Term := do
  let ids := collectSyntaxIdents e.raw
  rs.foldrM (init := e) fun r acc =>
    if ids.contains r.name then `(let $(mkIdent r.name) := ($rt).$(mkIdent r.field); $acc)
    else pure acc

/-- Elaborates `k` with the reactives as locals of their types. -/
private def withReactiveLocals {α : Type} [Inhabited α] (rs : Array Reactive) (k : TermElabM α) : CommandElabM α :=
  liftTermElabM do
    let decls := rs.map fun r => (r.name, fun (_ : Array Expr) => elabType r.ty)
    withLocalDeclsD decls fun _ => k

/-- The wire shape of a binding value of type `ty`: a scalar, or an `Option` of one. -/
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

/-- A value of a binding as it goes on the wire: scalars (and `Option`s of them) as they are,
    anything else through `toString`. -/
private def wireValue (rs : Array Reactive) (e : Term) : CommandElabM (Term × Shape) := do
  let shape? ← withReactiveLocals rs do
    let x ← elabTerm e none
    synthesizeSyntheticMVarsNoPostponing
    valueShape? (← inferType x)
  match shape? with
  | some sh => return (e, sh)
  | none => return (← `(toString $e), .str)

/-! ### DOM binding statements -/

/-- A shell binding with its values ready for the wire. -/
structure ShellOp where
  binding : ShellBinding
  /-- The values written for the binding (`toString` added where needed), with their shapes. -/
  vals    : Array (Term × Shape)
  mask    : Mask
  deriving Inhabited

private def doSeq (ts : Array Term) : CommandElabM Term := do
  let items ← ts.mapM fun t => `(Lean.Parser.Term.doSeqItem| $t:term)
  `(do $[$items]* pure ())

/-- The writes of a binding's values (its part of a mount record, and of an `OP_PATCH`). -/
private def valueWrites (rt : Term) (rs : Array Reactive) (op : ShellOp) : CommandElabM (Array Term) :=
  op.vals.mapM fun (v, _) => do `(Shief.HostRepr.write default $(← withReactives rt rs v))

/-- An update of binding `k`: `OP_PATCH` and its values. -/
private def patchTerm (rt pb base : Term) (rs : Array Reactive) (k : Nat) (op : ShellOp) : CommandElabM Term := do
  let head ← `(Shief.Runtime.OpBuf.patchHead ($pb + $(lit k)) (Shief.Runtime.NodeId.mk ($base + $(lit op.binding.slotOffset))))
  doSeq (#[head] ++ (← valueWrites rt rs op))

/-! ### Event handler calls -/

/-- Whether handler `h` is `act a₁ … aₖ` for an action expecting one more argument: the
    event's payload. -/
private def consumesPayload (actions : Array ActionDecl) (h : Term) : Bool :=
  h.raw.getKind == ``Lean.Parser.Term.fun ||
  let fnArgs? : Option (Name × Nat) :=
    if h.raw.isIdent then some (h.raw.getId, 0)
    else if h.raw.getKind == ``Lean.Parser.Term.app && h.raw[0].isIdent then
      some (h.raw[0].getId, h.raw[1].getArgs.size)
    else none
  match fnArgs? with
  | some (fn, n) => actions.any fun a => a.name == fn && a.params.size == n + 1
  | none => false

/-- Applies `h` to `arg` (the payload) when it takes it, and says so. -/
private def completeCall (actions : Array ActionDecl) (h arg : Term) : CommandElabM (Term × Bool) := do
  if consumesPayload actions h then return (← `($h $arg), true)
  return (h, false)

/-- A binary search over disjoint tag ranges `lo‥hi` (sorted), each with its arm. -/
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
  /-- It reads the row itself (`row`), so it depends on every field. -/
  usesRow : Bool := false
  deriving Inhabited

/-- Whether a list prop depends on field `f`. -/
private def ListProp.reads (lp : ListProp) (f : Name) : Bool := lp.usesRow || lp.fields.contains f

/-- Whether a list prop is the same for every instance. -/
private def ListProp.isConst (lp : ListProp) : Bool := lp.fields.isEmpty && !lp.usesSlot && !lp.usesRow

/-- The local that holds row field `f` in a list prop's expression (`row.f` is renamed to it). -/
private def rowFieldLocal (rowVar f : Name) : Name := Name.mkSimple s!"{rowVar}✝{f}"

/-- The local that holds the whole row (`row` itself is renamed to it). -/
private def rowAllLocal (rowVar : Name) : Name := Name.mkSimple s!"{rowVar}✝"

/-- Renames `row.f.rest` to `row✝f.rest`, so that each field read is one local, and `row`
    itself to `row✝`. -/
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

/-- How a list prop reads the row: one field, or the whole row. -/
private structure RowRead where
  field : Name → CommandElabM Term
  whole : CommandElabM Term

/-- A list prop's value for one instance: its expression with each field it reads bound
    to `rd.field f` (and the row to `rd.whole`), and `slot := ⟨slotT⟩` when it reads the slot. -/
private def listPropAt (rowVar slotVar : Name) (lp : ListProp) (rd : RowRead)
    (slotT : Term) : CommandElabM Term := do
  let mut e := lp.expr
  if lp.usesSlot then e ← `(let $(mkIdent slotVar) : Shief.Runtime.SlotId := ⟨$slotT⟩; $e)
  for f in lp.fields do
    e ← `(let $(mkIdent (rowFieldLocal rowVar f)) := $(← rd.field f); $e)
  if lp.usesRow then e ← `(let $(mkIdent (rowAllLocal rowVar)) := $(← rd.whole); $e)
  pure e

/-- Field `f` of the row at `slotT`, read from the list's columns. -/
private def colRead (schema : StoreSchema) (colsT slotT : Term) (f : Name) : CommandElabM Term := do
  let some sf := schema.findField? f | throwError s!"Shief: unknown field '{f}'"
  `(Shief.Collection.Columnar.get (α := $(mkCIdent sf.ty)) ($colsT).$(mkIdent sf.colName) $slotT)

/-- The row at index `iT`, read from the list's columns. -/
private def colsRead (schema : StoreSchema) (colsT iT : Term) : RowRead :=
  { field := colRead schema colsT iT
    whole := `((Shief.Collection.RowStore.getRow $colsT $iT : $(mkCIdent schema.fullName))) }

/-- Row fields read by `e` (`row.f`), whether it reads `slot`, and the first use of `row`
    itself. -/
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

/-- A keyed selector: `slot == key` / `key == slot` (`key : SlotId`) or `slot.raw == key`
    (`key : UInt32`), possibly parenthesized → the key's raw id. -/
private partial def matchSelector? (slotVar : Name) (e : Term) : Option Term :=
  let isId (t : Term) (n : Name) : Bool := t.raw.isIdent && t.raw.getId == n
  let key (a b : Term) : Option Term :=
    if isId a slotVar then some ⟨Unhygienic.run `(Shief.Runtime.SlotId.raw $b)⟩
    else if isId a (slotVar ++ `raw) then some b else none
  match e with
  | `(($x)) => matchSelector? slotVar x
  | `($a == $b) => key a b <|> key b a
  | _ => none

/-! ### Components being defined

While a `shief_component` is elaborated, its own name resolves to a provisional signature,
so that it can render itself (in a `<For>` or `<Show>`): see recursion, below. -/

initialize shiefPendingRef : IO.Ref (Array CompSig) ← IO.mkRef #[]

/-- The component a view tag names: one being defined, or a registered one. -/
def findCompSig? (currNs query : Name) : CommandElabM (Option CompSig) := do
  let pending ← shiefPendingRef.get
  if let some s := resolveIn pending (·.fullName) (·.fullName.componentsRev.head!) currNs query then
    return some s
  return (findComp? (← getEnv) currNs query).map (·.sig)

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
  /-- Structures for the payloads of generated events (`H✝k`): short name and fields
      (name, type). Declared in the component's namespace. -/
  payloads  : Array (Name × Array (Name × Name)) := #[]
  /-- Its `Out` type and `shiefLink` are already declared, and its contexts are these, in
      this order (a recursive component: see recursion, below). -/
  predeclared? : Option (Array CtxRef) := none
  /-- Slots declared with `slot n (x : T) …`: name and the values its content reads. -/
  scopedSlots : Array (String × Array (Name × Term)) := #[]

instance : Inhabited CompSpec := ⟨{ stx := .missing, nameId := mkIdent .anonymous, view := default }⟩

/-- The reactives a component's expressions can read, with their types (contexts by the
    name the component uses). -/
private def CompSpec.locals (spec : CompSpec) : Array (Name × Term) :=
  (spec.props ++ spec.signals ++ spec.memos).map (fun r => (r.name, r.ty)) ++
    spec.ctxUses.map fun (n, d) => (n, (mkCIdent d.ref.ty : Term))

/-- One element around several nodes (or a component, or text): `<g>` in SVG, otherwise a
    `<span style="display:contents">`. -/
private def wrapNodes (inSvg : Bool) (nodes : Array ViewNode) (stx : Syntax) : ViewNode :=
  if inSvg then .elem "g" #[] nodes stx
  else .elem "span" #[.staticAttr "style" "display:contents" stx] nodes stx

/-- The `shief_store` whose rows `e : Array Row` holds, elaborating `e` with `locals`
    (name, type) in scope. -/
private def arrayRowSchema (locals : Array (Name × Term)) (e : Term) : CommandElabM StoreSchema := do
  let row? ← liftTermElabM do
    let decls := locals.map fun (n, ty) => (n, fun (_ : Array Expr) => elabType ty)
    withLocalDeclsD decls fun _ => do
      let x ← elabTerm e none
      synthesizeSyntheticMVarsNoPostponing
      let ty ← whnfR (← instantiateMVars (← inferType x))
      match ty.getAppFn.constName?, ty.getAppArgs with
      | some ``Array, #[a] => return (← whnfR (← instantiateMVars a)).getAppFn.constName?
      | _, _ => return none
  let some n := row?
    | throwErrorAt e "Shief: <For each=\{…}> takes a table of the component or an `Array` of `shief_store` rows"
  let some s := (shiefStoreExt.getState (← getEnv)).find? (·.fullName == n)
    | throwErrorAt e s!"Shief: <For each=\{…}> iterates values of '{n}', which is not a `shief_store`"
  return s

/-! ### Inline `<For>` bodies

`<For each={t} as=(row, slot)><li>…</li></For>` is rendered by a generated row component,
`<For each={t} as=(row, slot)><For✝P✝t … /></For>`, whose props are:
- the row fields the body reads (`row✝f`, passed `row.f`),
- the slot (`slot✝ : UInt32`, passed `slot.raw`) if the body reads it,
- the parent's props, signals and memos the body reads (same names), its slots' props if
  the body has a `<Slot>` (only in a `<Show>`'s body),
- one `sel✝i : Bool` per keyed selector (`slot == key`, `slot.raw == key`), passed the
  selector itself, so that the parent pushes a selection change to two rows only.
Contexts the body reads are contexts of the row component. Each handler `on:x={h}` becomes
an event `h✝k` of the row component, handled by `h` in the parent, where `slot` is bound to
the row's slot. What `h` reads that the parent does not have travels with the event: the
row's fields, the DOM event's payload when `h` takes it, and, for a handler inside a nested
`<For>`, that `<For>`'s row fields and slot (filled in by the nested row's own event).

A `<For>` in the body (over an array: a row field, say) stays in the row component's view,
which turns it into its own hidden table and row component in turn. -/

/-- A `<For>` around the node being visited, inside a row's body. -/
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
  /-- `(Shief.Runtime.SlotId.mk slot✝)`, what `slot` becomes in the row component. -/
  slotT     : Syntax
  /-- The row component's full name (payload structures go in its namespace). -/
  genFull   : Name
  /-- The table is a `<Show>`'s region (the only `<For>` a `<Slot>` may be in). -/
  isShow    : Bool := false
  /-- The nested `<For>`s around the node being visited, outermost first. -/
  scopes    : Array RowScope := #[]
  fields    : Array Name := #[]
  usesSlot  : Bool := false
  /-- The body reads the row itself (`row`): a prop `row✝` of the row type. -/
  usesRow   : Bool := false
  reactives : Array Name := #[]
  ctxs      : Array (Name × CtxDecl) := #[]
  sels      : Array Term := #[]
  events    : Array EventDecl := #[]
  actions   : Array ActionDecl := #[]
  /-- Parent side: the row component's event and its handler. -/
  handlers  : Array (String × Term) := #[]
  payloads  : Array (Name × Array (Name × Name)) := #[]

private abbrev RowM := StateT RowGen CommandElabM

/-- The row component's prop holding the slot's raw id. -/
private def slotLocal (slotVar : Name) : Name := Name.mkSimple s!"{slotVar}✝"

/-- The row and slot names of the nested `<For>`s. -/
private def RowGen.scopeVars (g : RowGen) : Array Name :=
  g.scopes.foldl (fun a sc => (a.push sc.rowVar).push sc.slotVar) #[]

/-- Replaces keyed selectors (`slot == key`, `slot.raw == key` with a `key` that reads
    neither the row, the slot nor a nested `<For>`'s row or slot) by `sel✝i`, collecting them. -/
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

/-- A row expression as the row component sees it, recording what it reads. -/
private def rowExpr (e0 : Term) : RowM Term := do
  let g ← get
  let (e1, sels) := (extractSels g.rowVar g.slotVar g.scopeVars e0.raw).run g.sels
  let (fields, usesSlot, bare?) := rowSlotRefs g.rowVar g.slotVar ⟨e1⟩
  for f in fields do
    unless g.schema.fields.any (·.name == f) do
      throwErrorAt e0 s!"Shief: unknown field '{f}' on store '{g.schema.shortName}'"
  let ids := collectSyntaxIdents e1
  let rs := g.parent.props ++ g.parent.signals ++ g.parent.memos
  let reactives := (rs.map (·.name)).filter fun n => ids.contains n && !g.reactives.contains n
  let ctxs := g.parent.ctxUses.filter fun (n, _) => ids.contains n && !g.ctxs.any (·.1 == n)
  set { g with sels, usesSlot := g.usesSlot || usesSlot, usesRow := g.usesRow || bare?.isSome
               fields := fields.foldl (fun a f => if a.contains f then a else a.push f) g.fields
               reactives := g.reactives ++ reactives, ctxs := g.ctxs ++ ctxs }
  return ⟨renameSlot g.slotVar g.slotT (renameRowFields g.rowVar e1)⟩

/-- A row handler: an event of the row component, sent by a generated action. `payload`
    gives the DOM event's payload type (only asked when `h` takes the payload). The event
    carries what `h` reads that the parent does not have (see above). -/
private def rowHandler (h : Term) (payload : CommandElabM (Option Name)) : RowM Term := do
  let g ← get
  let (fs, _, bare?) := rowSlotRefs g.rowVar g.slotVar h
  for f in fs do
    unless g.schema.fields.any (·.name == f) do
      throwErrorAt h s!"Shief: unknown field '{f}' on store '{g.schema.shortName}'"
  -- What it reads of the row becomes props of the row component, like the view's reads
  let g := { g with fields := fs.foldl (fun a f => if a.contains f then a else a.push f) g.fields
                    usesRow := g.usesRow || bare?.isSome }
  let k := g.handlers.size
  let en := Name.mkSimple s!"h✝{k}"
  let fwd := Name.mkSimple s!"fwd✝{k}"
  let emit := mkIdent (en ++ `emit)
  let dom? ← if consumesPayload g.parent.actions h then payload else pure none
  -- (local in the parent, type), the value the forwarding action sends, its parameters and
  -- the arguments it is called with in the row's view
  let mut comps : Array (Name × Name) := #[]
  let mut vals : Array Term := #[]
  let mut params : Array (Name × Ident × Name) := #[]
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
      params := params.push (x, mkCIdent sc.schema.fullName, sc.schema.fullName)
      args := args.push (mkIdent sc.rowVar)
    for f in sfs do
      let some sf := sc.schema.findField? f
        | throwErrorAt h s!"Shief: unknown field '{f}' on store '{sc.schema.shortName}'"
      let x := rowFieldLocal sc.rowVar f
      comps := comps.push (x, sf.ty)
      vals := vals.push (mkIdent x)
      params := params.push (x, mkCIdent sf.ty, sf.ty)
      args := args.push (mkIdent (sc.rowVar ++ f))
    if sl then
      comps := comps.push (sc.slotVar, ``Shief.Runtime.SlotId)
      vals := vals.push (mkIdent sc.slotVar)
      params := params.push (sc.slotVar, mkCIdent ``Shief.Runtime.SlotId, ``Shief.Runtime.SlotId)
      args := args.push (mkIdent sc.slotVar)
    h' := renameRowFields sc.rowVar h'
  let vName := Name.mkSimple "v✝"
  if let some ty := dom? then
    comps := comps.push (vName, ty)
    vals := vals.push (mkIdent vName)
    params := params.push (vName, mkCIdent ty, ty)
  let call : Term := if args.isEmpty then mkIdent fwd else ⟨Syntax.mkApp (mkIdent fwd) args⟩
  if comps.isEmpty then
    -- Nothing to carry: `slot` is bound by the parent's list
    set { g with events := g.events.push { name := en, payload := none }
                 actions := g.actions.push { name := fwd, params := #[], body := ← `($emit:ident) }
                 handlers := g.handlers.push (s!"h✝{k}", h) }
  else if fs.isEmpty && bare?.isNone && args.isEmpty then
    -- Only the DOM payload, as it is
    let ty := dom?.get!
    set { g with events := g.events.push { name := en, payload := some (mkCIdent ty) }
                 actions := g.actions.push { name := fwd, params, body := ← `($emit:ident $(mkIdent vName):ident) }
                 handlers := g.handlers.push (s!"h✝{k}", h) }
  else
    -- A structure of the values; the parent's handler takes it apart
    let sn := Name.mkSimple s!"H✝{k}"
    let full := g.genFull ++ sn
    let fieldsOf := comps.mapIdx fun i (_, ty) => (Name.mkSimple s!"p{i}", ty)
    let locals : Array Term := comps.map fun (x, _) => mkIdent x
    let body' : Term := ⟨h'⟩
    let use ← if dom?.isSome then `($body' $(mkIdent vName)) else pure body'
    let parentH ← `(fun (shiefP : $(mkCIdent full)) => let ⟨$[$locals],*⟩ := shiefP; $use)
    set { g with events := g.events.push { name := en, payload := some (mkCIdent full) }
                 actions := g.actions.push { name := fwd, params, body := ← `(do $emit:ident ⟨$[$vals],*⟩) }
                 handlers := g.handlers.push (s!"h✝{k}", parentH)
                 payloads := g.payloads.push (sn, fieldsOf) }
  return call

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
  | .forNode each key? rv sv body s => do
    let g ← get
    if each.raw.isIdent && g.parent.tables.any (·.name == each.raw.getId) then
      throwErrorAt each s!"Shief: a <For> inside a row iterates an array (a row field or a memo), not the table '{each.raw.getId}'"
    let rs := g.parent.props ++ g.parent.signals ++ g.parent.memos
    let taken := #[g.rowVar, g.slotVar] ++ g.scopeVars ++ rs.map (·.name)
    if taken.contains rv || taken.contains sv then
      throwErrorAt s s!"Shief: a nested <For> needs names of its own in as=(…), not '{rv}' or '{sv}'"
    -- Its rows' schema, from the array's type
    let mut locals : Array (Name × Term) :=
      #[(g.rowVar, (mkCIdent g.schema.fullName : Term)), (g.slotVar, (mkCIdent ``Shief.Runtime.SlotId : Term))]
    for sc in g.scopes do
      locals := locals ++ #[(sc.rowVar, (mkCIdent sc.schema.fullName : Term)),
        (sc.slotVar, (mkCIdent ``Shief.Runtime.SlotId : Term))]
    let schema ← arrayRowSchema (locals ++ g.parent.locals) each
    let each' ← rowExpr each
    let key' ← key?.mapM rowExpr
    modify fun g => { g with scopes := g.scopes.push { rowVar := rv, slotVar := sv, schema } }
    let body' ← body.mapM rowNode
    modify fun g => { g with scopes := g.scopes.pop }
    return .forNode each' key' rv sv body' s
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
          if isCompTag tag then do
            let some sig ← findCompSig? (← getCurrNamespace) (tagName tag)
              | throwErrorAt s s!"Shief: unknown component <{tag}>"
            let some (_, p) := sig.events.find? (·.1 == Name.mkSimple ev)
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
  let str (n : Name) : String := n.toString (escape := false)
  let genName := s!"For✝{(str spec.nameId.getId).replace "." "✝"}✝{str tbl}"
  let slotT ← `((Shief.Runtime.SlotId.mk $(mkIdent (slotLocal slotVar))))
  let (view, g) ← (rowNode body).run {
    parent := spec, tbl, schema := t.schema, rowVar, slotVar, slotT
    genFull := (← getCurrNamespace) ++ Name.mkSimple genName, isShow := t.show?.isSome }
  let prop (n : Name) (ty : Term) : Reactive :=
    { name := n, ty, field := fld "sig_" n, bit := 0, isProp := true, stx := fstx }
  let mut props : Array Reactive := #[]
  let mut attrs : Array ViewAttr := #[]
  for f in g.fields do
    let some sf := t.schema.findField? f | throwErrorAt fstx s!"Shief: unknown field '{f}'"
    let n := rowFieldLocal rowVar f
    props := props.push (prop n (mkCIdent sf.ty))
    attrs := attrs.push (.dynAttr (str n) (mkIdent (rowVar ++ f)) fstx)
  if g.usesRow then
    let n := rowAllLocal rowVar
    props := props.push (prop n (mkCIdent t.schema.fullName))
    attrs := attrs.push (.dynAttr (str n) (mkIdent rowVar) fstx)
  if g.usesSlot then
    props := props.push (prop (slotLocal slotVar) (← `(UInt32)))
    attrs := attrs.push (.dynAttr (str (slotLocal slotVar)) (mkIdent (slotVar ++ `raw)) fstx)
  let rs := spec.props ++ spec.signals ++ spec.memos
  for n in g.reactives do
    let some r := rs.find? (·.name == n) | continue
    props := props.push (prop n r.ty)
    attrs := attrs.push (.dynAttr (str n) (mkIdent n) fstx)
  for e in g.sels, i in [:g.sels.size] do
    let n := Name.mkSimple s!"sel✝{i}"
    props := props.push (prop n (← `(Bool)))
    attrs := attrs.push (.dynAttr (str n) e fstx)
  for (en, h) in g.handlers do
    attrs := attrs.push (.event en h fstx)
  let row : CompSpec := {
    stx := fstx, nameId := mkIdent (Name.mkSimple genName), props, events := g.events
    actions := g.actions, ctxUses := g.ctxs, view, svgRoot := inSvg, payloads := g.payloads }
  return (row, .elem genName attrs #[] body.stx)

/-- Replaces each inline `<For>` body by a generated row component. A body that is one
    component without content is the row itself; anything else is wrapped in one element
    if it is not one already. -/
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
    | .fill n chs s => return .fill n (← chs.mapM (go spec inSvg)) s
    | .showNode c chs s => return .showNode c (← chs.mapM (go spec inSvg)) s
    | n@(.forNode each key? rv sv body fs) => do
      if body.isEmpty then throwErrorAt fs "Shief: <For> needs a body"
      if let #[.elem tag _ #[] _] := body then
        if isCompTag tag then return n
      let b := match body with
        | #[b@(.elem tag ..)] => if isCompTag tag then wrapNodes inSvg body fs else b
        | _ => wrapNodes inSvg body fs
      let (row, b') ← rowComponent spec inSvg (forTable each) rv sv b fs
      modify (·.push row)
      return .forNode each key? rv sv #[b'] fs
    | n => pure n

/-! ### Array `<For>`s

`<For each={e} key={k} as=(row, slot)>`, where `e : Array Row` is not a table of the
component, is a hidden table `each✝i` of `Row` that is kept equal to `e` (a memo
`items✝i := e`, or `e` itself when it is a reactive): whenever that changes, the table is
reconciled with it, by `k` (`setAll`) or by position (`setAllIndexed`). In a row's body that
is how a nested `<For>` works: `each={group.items}` reads a field of the row. -/

private partial def desugarEach (spec : CompSpec) : CommandElabM CompSpec := do
  let (view, (memos, tables, _)) ← (go spec.view).run (spec.memos, spec.tables, 0)
  return { spec with view, memos, tables }
where
  go : ViewNode → StateT (Array Reactive × Array TableDecl × Nat) CommandElabM ViewNode
    | .elem tag attrs chs s => return .elem tag attrs (← chs.mapM go) s
    | .fill n chs s => return .fill n (← chs.mapM go) s
    | n@(.forNode each key? rv sv body s) => do
      if each.raw.isIdent && spec.tables.any (·.name == each.raw.getId) then
        if let some k := key? then
          throwErrorAt k "Shief: key= is for a <For> over an array (a table's rows keep their slots)"
        return n
      let (memos, tables, i) ← get
      let rs := spec.props ++ spec.signals ++ memos
      let schema ← arrayRowSchema ({ spec with memos }.locals) each
      let rowT := mkCIdent schema.fullName
      let (src, memos) ← if each.raw.isIdent && rs.any (·.name == each.raw.getId) then
          pure (each.raw.getId, memos)
        else do
          let m := Name.mkSimple s!"items✝{i}"
          pure (m, memos.push { name := m, ty := ← `(Array $rowT), field := fld "memo_" m, bit := 0,
                                memo? := each, stx := s })
      let keyFn ← key?.mapM fun k => `(fun ($(mkIdent rv) : $rowT) => $k)
      let t := Name.mkSimple s!"each✝{i}"
      set (memos, tables.push { name := t, rowTy := schema.fullName, schema, stx := s, each? := some (src, keyFn) }, i + 1)
      return .forNode (mkIdent t) none rv sv body s
    | n => pure n

/-! ### `<Show>`

`<Show when={c}>…</Show>` is a list of 0 or 1 instances: a table `show✝k` of `ShowRow`s
rendered by `<For each={show✝k}>…</For>` at the `<Show>`'s place, and a memo `shown✝k := c`.
When the memo changes, the row is added (mounting the body) or the table cleared
(unmounting it). Several children are wrapped (`<g>` in SVG, `<span style="display:contents">`
in HTML). A `<Show>` inside the body is the body's own (its row component's). -/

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
    memos := memos.push { name := m, ty := ← `(Bool), field := fld "memo_" m, bit := 0, memo? := c, stx := s }
    tables := tables.push { name := Name.mkSimple s!"show✝{k}", rowTy := showRowSchema.fullName,
                            schema := showRowSchema, stx := s, show? := some m }
  return { spec with view, memos, tables }
where
  go (inSvg : Bool) : ViewNode → StateT (Array (Term × Syntax)) CommandElabM ViewNode
    | .elem tag attrs chs s => do
      let inner := inSvg || tag == "svg"
      return .elem tag attrs (← chs.mapM (go inner)) s
    | .fill n chs s => return .fill n (← chs.mapM (go inSvg)) s
    | .showNode c chs s => do
      let k := (← get).size
      modify (·.push (c, s))
      let body := match chs with
        | #[b@(.elem ..)] => b
        | _ => wrapNodes inSvg chs s
      return .forNode (mkIdent (Name.mkSimple s!"show✝{k}")) none (Name.mkSimple "row✝") (Name.mkSimple "slot✝") #[body] s
    | n => pure n

/-- The slots a view has (`<Slot name=…/>` anywhere in it). -/
private partial def viewSlots (n : ViewNode) (acc : Array String := #[]) : Array String :=
  match n with
  | .slot s _ => if acc.contains s then acc else acc.push s
  | .elem _ _ chs _ | .showNode _ chs _ | .forNode _ _ _ _ chs _ | .fill _ chs _ =>
    chs.foldl (fun a c => viewSlots c a) acc
  | _ => acc

/-- The `<Slot>`s with values. -/
private partial def viewScopedSlots (n : ViewNode) (acc : Array (String × Syntax) := #[]) : Array (String × Syntax) :=
  match n with
  | .scopedSlot s _ stx => acc.push (s, stx)
  | .elem _ _ chs _ | .showNode _ chs _ | .forNode _ _ _ _ chs _ | .fill _ chs _ =>
    chs.foldl (fun a c => viewScopedSlots c a) acc
  | _ => acc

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
  let mut scopedSlots : Array (String × Array (Name × Term)) := #[]
  let mut names : Array Name := #[]
  for cl in clauses do
    let fresh (x : Ident) (names : Array Name) : CommandElabM (Array Name) := do
      if names.contains x.getId then throwErrorAt x s!"Shief: duplicate '{x.getId}'"
      return names.push x.getId
    match cl with
    | `(shiefClause| prop $x:ident : $ty) =>
      if isApp then throwErrorAt cl "Shief: shief_app cannot declare props"
      names ← fresh x names
      props := props.push { name := x.getId, ty, field := fld "sig_" x.getId, bit := 0, isProp := true, stx := cl }
    | `(shiefClause| signal $x:ident : $ty := $e) =>
      names ← fresh x names
      signals := signals.push { name := x.getId, ty, field := fld "sig_" x.getId, bit := 0, init? := e, stx := cl }
    | `(shiefClause| memo $x:ident : $ty := $e) =>
      names ← fresh x names
      memos := memos.push { name := x.getId, ty, field := fld "memo_" x.getId, bit := 0, memo? := e, stx := cl }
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
    | `(shiefClause| slot $x:ident $ps:shiefSlotParam*) =>
      if isApp then throwErrorAt cl "Shief: shief_app cannot have a <Slot>"
      let n := if x.getId == `default then defaultSlot else x.getId.toString
      if scopedSlots.any (·.1 == n) then throwErrorAt x s!"Shief: duplicate slot '{n}'"
      let args ← ps.mapM fun p => do
        let `(shiefSlotParam| ($pn:ident : $pt)) := p | throwErrorAt p "Shief: invalid slot value"
        pure (pn.getId, pt)
      scopedSlots := scopedSlots.push (n, args)
    | `(shiefClause| mount := $body) =>
      if mount?.isSome then throwErrorAt cl "Shief: duplicate mount"
      mount? := some body
    | `(shiefClause| view { $v:shiefViewNode }) =>
      if view?.isSome then throwErrorAt cl "Shief: duplicate view"
      view? := some (← parseViewNode v)
    | _ => throwErrorAt cl "Shief: invalid clause"
  let some view := view? | throwErrorAt stx s!"Shief: '{short}' is missing a view"
  for (n, sstx) in viewScopedSlots view do
    unless scopedSlots.any (·.1 == n) do
      throwErrorAt sstx s!"Shief: <Slot name=\"{n}\"> passes values; declare them with `slot {n} (x : T) …`"
  -- Each `<Slot>` is a hidden prop: the handle of the content's root (a slot declared with
  -- `slot` is shown by a generated component instead: see templates)
  for n in (viewSlots view).filter (fun n => !scopedSlots.any (·.1 == n)) do
    if isApp then throwErrorAt stx "Shief: shief_app cannot have a <Slot>"
    props := props.push { name := slotProp n, ty := ← `(UInt32), field := fld "sig_" (slotProp n), bit := 0,
                          isProp := true, stx }
  return { stx, nameId, manifest?, props, signals, memos, tables, actions, events, ctxUses,
           provides, vars, view, mount?, scopedSlots }

set_option maxHeartbeats 2000000 in
private def elabSpec (spec : CompSpec) : CommandElabM CompSig := do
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
  -- Payloads of generated events
  for (pn, fs) in spec.payloads do
    let binders ← fs.mapM fun (f, ty) =>
      `(Parser.Command.structSimpleBinder| $(mkIdent f):ident : $(mkCIdent ty))
    elabCommand (← `(command| structure $(mkIdent (short ++ pn)):ident where $[$binders]*))

  -- 2. Lower the view
  let resolve : Resolvers := {
    comp := fun n => findCompSig? currNs n
    event := fun n => pure ((findEvent? env currNs n.toName).map (·.fullName)) }
  let cv ← lowerView resolve (tables.map fun t => (t.name, t.schema)) viewNode spec.svgRoot
  for c in cv.children do
    if c.sig.fullName == fullName then
      throwErrorAt c.stx s!"Shief: <{short}> renders itself outside a <For> or <Show>, which never ends"

  -- 3. Contexts: the ones read here, plus the ones the subtree reads and this does not provide
  let mut ctxNeeds : Array CtxRef := ctxUses.map (·.2.ref)
  for c in (cv.children.map (·.sig.ctxNeeds) ++ cv.compLists.map (·.sig.ctxNeeds)).flatten do
    unless provides.any (·.1.ref.id == c.id) || ctxNeeds.any (·.id == c.id) do
      ctxNeeds := ctxNeeds.push c
  -- A recursive component's contexts were worked out (and its `Out` declared) beforehand
  if let some pre := spec.predeclared? then
    unless ctxNeeds.all (fun c => pre.any (·.id == c.id)) do
      throwErrorAt stx s!"Shief: internal error: '{short}' needs contexts {ctxNeeds.map (·.id)}, planned {pre.map (·.id)}"
    ctxNeeds := pre
  -- Context writes: our own (`c.set` / `c.modify` in actions) plus the subtree's. One we
  -- provide must be provided by a bare signal, which the write then sets.
  let bodyIds := (actions.map (·.body.raw) ++ mount?.toArray.map (·.raw)).foldl
    (fun acc b => collectSyntaxIdents b acc) #[]
  let mut ctxWrites : Array CtxRef := #[]
  for (n, d) in ctxUses do
    if bodyIds.contains (n ++ `set) || bodyIds.contains (n ++ `modify) then
      ctxWrites := ctxWrites.push d.ref
  for c in (cv.children.map (·.sig.ctxWrites) ++ cv.compLists.map (·.sig.ctxWrites)).flatten do
    unless ctxWrites.any (·.id == c.id) do
      match provides.find? (·.1.ref.id == c.id) with
      | some (d, e) =>
        unless e.raw.isIdent && signals.any (·.name == e.raw.getId) do
          throwErrorAt e s!"Shief: a descendant writes context '{d.shortName}', so it must be provided by a signal (`provide {d.shortName} := someSignal`)"
      | none => ctxWrites := ctxWrites.push c
  let ctxRs : Array Reactive := ctxNeeds.map fun c =>
    let nm := match ctxUses.find? (·.2.ref.id == c.id) with
      | some (n, _) => n
      | none => ctxHidden c
    { name := nm, ty := mkCIdent c.ty, field := ctxField c, bit := 0, isProp := true, stx := stx }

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
    withReactiveLocals rs do
      discard <| elabTermEnsuringType e (mkConst d.ref.ty)
      synthesizeSyntheticMVarsNoPostponing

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

  -- 6. Shell bindings: each value's wire shape, and the reactives the binding reads
  let mut shellOps : Array ShellOp := #[]
  for b in cv.shellBindings do
    let vals ← b.exprs.mapM fun e => match b.plan with
      | .pick .. => pure (e, Shape.bool)
      | _ => wireValue rs e
    shellOps := shellOps.push { binding := b, vals, mask := b.exprs.foldl (fun m e => m.or (depMask rs e)) (Mask.zero rs.size) }
  let nWords := wordCount rs.size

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
      let e := e0
      let (fields, usesSlot, bare?) := rowSlotRefs cl.rowVar cl.slotVar e
      for f in fields do
        unless t.schema.fields.any (·.name == f) do
          throwErrorAt e0 s!"Shief: unknown field '{f}' on store '{t.schema.shortName}'"
      let sel? := (matchSelector? cl.slotVar e).filter fun k =>
        let (kf, ks, kb) := rowSlotRefs cl.rowVar cl.slotVar k
        kf.isEmpty && !ks && kb.isNone
      match sel? with
      | some k =>
        lps := lps.push { setter, expr := e, sel? := some (k, nSel) }
        nSel := nSel + 1
      | none => lps := lps.push { setter, expr := ⟨renameRowFields cl.rowVar e.raw⟩, fields, usesSlot,
                                  usesRow := bare?.isSome }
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
  -- A list takes one tag (`off + 1`), what its instances' route pairs carry: their own
  -- handler tags are relative to them
  let mut listOffsets : Array Nat := #[]
  for _ in compTables do
    listOffsets := listOffsets.push nextTag
    nextTag := nextTag + 1
  let isLeaf := cv.children.isEmpty && tables.isEmpty && mount?.isNone && cv.frags.isEmpty
  let stateless := isLeaf && signals.isEmpty && memos.isEmpty && vars.isEmpty && provides.isEmpty &&
    rs.size ≤ 32
  let sig : CompSig := {
    fullName, handlerCount := nextTag
    props := props.map (·.name)
    events := ← events.mapM fun e => do pure (e.name, ← e.payload.mapM resolveGlobalConstNoOverload)
    ctxNeeds, ctxWrites, stateless
  }
  let childTypes := (cv.children.map (·.sig.fullName) ++ compTables.map (·.2.sig.fullName)).foldl
    (fun acc n => if acc.contains n then acc else acc.push n) #[]
  -- Mount record: the first value of every shell binding, in order (a fragment's bindings
  -- are in its own record)
  let tmplOps (k : Nat) : Array ShellOp := shellOps.filter (·.binding.tmpl == k)
  let recWordsOf (ops : Array ShellOp) : Nat × Nat := ops.foldl (fun (a, b) op => op.vals.foldl (fun (a, b) (_, sh) =>
    let (x, y) := sh.words; (a + x, b + y)) (a, b)) (0, 0)
  let mut recWrites : Array Term := #[]
  for op in tmplOps 0 do
    recWrites := recWrites ++ (← valueWrites (← `(st)) rs op)
  let (recU32, recF64) := recWordsOf (tmplOps 0)
  let desc : CompDesc := {
    sig, children := childTypes
    js := { events := cv.events, shell := cv.shellTmpl, frags := cv.frags
            bindings := shellOps.map fun op => {
              tmpl := op.binding.tmpl
              slotOffset := op.binding.slotOffset, sink := op.binding.sink, plan := op.binding.plan
              shapes := op.vals.map (·.2) } }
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
    let childFn (s : CompSig) (f : Name) : Ident := mkCIdent (s.apiNs ++ f)
    let childState (s : CompSig) : Ident := childFn s (Name.mkSimple "State")
    let childField (i : Nat) : Ident := mkIdent (Name.mkSimple s!"child_{i}")
    let tblField (t : TableDecl) : Ident := mkIdent (fld "tbl_" t.name)
    let colsTy (t : TableDecl) : Ident := mkCIdent (t.rowTy ++ (Name.mkSimple "Columns"))
    let rowTy (t : TableDecl) : Ident := mkCIdent t.rowTy
    -- What a list keeps per instance: nothing for a stateless type
    let instTy (s : CompSig) : CommandElabM Term :=
      if s.stateless then `(Unit) else `($(childState s))

    if spec.predeclared?.isNone then
      elabCommand (← `(command|
        initialize $iLink:ident : IO.Ref Shief.Runtime.Link ← IO.mkRef {}))

    -- State
    let mut fields : Array (TSyntax ``Parser.Command.structSimpleBinder) := #[
      ← `(Parser.Command.structSimpleBinder| base : Shief.Runtime.NodeId := Shief.Runtime.NodeId.none),
      ← `(Parser.Command.structSimpleBinder| hBase : UInt32 := 0),
      ← `(Parser.Command.structSimpleBinder| pBase : UInt32 := 0),
      ← `(Parser.Command.structSimpleBinder| dirty : UInt64 := 0),
      ← `(Parser.Command.structSimpleBinder| outbox : Array $(mkIdent `Out) := #[])]
    for r in rs do
      fields := fields.push (← `(Parser.Command.structSimpleBinder| $(mkIdent r.field):ident : $(r.ty) := default))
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
    for k in [1:nWords] do
      fields := fields.push (← `(Parser.Command.structSimpleBinder| $(mkIdent (dirtyField k)):ident : UInt64 := 0))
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
        | $(mkIdent (Name.mkSimple s!"ctx_{c.id}")):ident (v : $(mkCIdent c.ty))))
    if spec.predeclared?.isNone then
      elabCommand (← `(command| inductive $(mkIdent `Out):ident where $[$outCtors]*))
    elabCommand (← `(command| structure $st:ident where $[$fields]* deriving Inhabited))
    elabCommand (← `(command| abbrev $am:ident (α : Type) := StateT $st BaseIO α))
    elabCommand (← `(command| instance : Shief.Instance $st := ⟨fun s => s.base, fun s => s.hBase⟩))
    -- What a parent reads of an instance (functions, so that an erased interface can stand in)
    elabCommand (← `(command| @[inline] def $(mkIdent `shiefIsDirty):ident (c : $st) : Bool := c.dirty != 0))
    elabCommand (← `(command| @[inline] def $(mkIdent `shiefTakeOutbox):ident (c : $st) : Array $(mkIdent `Out) × $st :=
      let ob := c.outbox
      (ob, { c with outbox := #[] })))

    -- Outbox: messages for the parent
    elabCommand (← `(command| @[inline] def $iBubble:ident (m : $(mkIdent `Out)) : $am Unit := fun rt =>
      let ob := rt.outbox
      let rt := { rt with outbox := #[] }
      pure ((), { rt with outbox := ob.push m })))

    -- Reactives: `x.get` for each; inputs (props and contexts) get the setter their parent
    -- calls, signals `set` / `modify`, and used contexts a `set` / `modify` that goes to the
    -- provider
    for r in rs do
      let f := mkIdent r.field
      let ty := r.ty
      let get := mkIdent (r.name ++ `get)
      let setId := mkIdent (r.name ++ `set)
      elabCommand (← `(command| @[inline] def $get:ident : $am $ty := fun rt => pure (rt.$f, rt)))
      let ctx? := ctxNeeds.find? (ctxField · == r.field)
      let setter? := if r.memo?.isSome then none
        else match ctx? with
          | some c => some (ctxSetter c)
          | none => if r.isProp then some (fld "shiefSetProp_" r.name) else none
      let marked ← setMarked rs.size r (← `(rt)) (← `(v))
      if let some setter := setter? then
        elabCommand (← `(command| @[inline] def $(mkIdent setter):ident (rt : $st) (v : $ty) : $st :=
          if rt.$f == v then rt else $marked))
      let set? : Option Term ← match ctx? with
        | some c => if ctxUses.any (·.2.ref.id == c.id) then
            some <$> `(fun (v : $ty) => ($iBubble ($(mkIdent (outCtx c)) v) : $am Unit)) else pure none
        | none => if r.isProp || r.memo?.isSome then pure none else
            some <$> `(fun (v : $ty) => (fun rt =>
              if rt.$f == v then pure ((), rt) else pure ((), $marked) : $am Unit))
      if let some setT := set? then
        elabCommand (← `(command| @[inline] def $setId:ident : $ty → $am Unit := $setT))
        elabCommand (← `(command| @[inline] def $(mkIdent (r.name ++ `modify)):ident (g : $ty → $ty) : $am Unit :=
          fun rt => $setId (g rt.$f) rt))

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

    -- Tables: `t : Table …` and one `Field` per row field; every operation is library code
    -- (`Shief.Collection.Table`)
    -- An instance's prop values: each prop's expression with the row (`rowField`), the slot
    -- (`sT`) and this component's reactives (read from `rtT` in `lets`, outside of closures)
    let propArgs (li : Nat) (rtT sT : Term) (rd : RowRead)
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
          if lp.isConst then
            let x := mkIdent (Name.mkSimple s!"shiefPv{i}")
            lets := lets.push (← `(Lean.Parser.Term.doSeqItem| let $x:ident := $(lp.expr)))
            args := args.push x
          else
            args := args.push (← listPropAt cl.rowVar cl.slotVar lp rd sT)
      return (lets, args)
    -- A stateless instance's dirty bits: bit `i` for its `i`-th prop (contexts follow props)
    let bitsOf (idxs : Array Nat) : CommandElabM Term :=
      `(($(lit (idxs.foldl (fun m i => m ||| (1 <<< i)) 0)) : UInt32))
    for (t, cl) in compTables, li in [:compTables.size] do
      let tf := tblField t
      let row := rowTy t
      let cs := cl.sig
      let inst ← instTy cs
      let lps := listProps[li]!
      let rT ← `(r)
      let sT ← `(s)
      let iT ← `(i)
      let fromRow : RowRead := { field := fun f => `(($rT).$(mkIdent f)), whole := pure rT }
      let fromCols := colsRead t.schema (← `(cols)) iT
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
      let unmountFn ← if cs.stateless then `(fun d b _ => $(childFn cs `shiefUnmountBase) b d)
        else `(fun d _ c => $(childFn cs `shiefUnmount) c d)
      -- Per field: the instance's dirty bits when it changes, and how its props are pushed
      let mut fieldInfo : Array (Term × Array (TSyntax `Lean.Parser.Term.doSeqItem) × Term) := #[]
      for sf in t.schema.fields do
        let boundIdx := (List.range lps.size).toArray.filter fun i =>
          lps[i]!.sel?.isNone && lps[i]!.reads sf.name
        let bound := boundIdx.map (lps[·]!)
        if cs.stateless then
          fieldInfo := fieldInfo.push (← bitsOf boundIdx, #[], ← `(fun _ _ _ c => c))
        else
          let mut pushBody ← `(c)
          for lp in bound do
            pushBody ← `($(childFn cs lp.setter) $pushBody $(← listPropAt cl.rowVar cl.slotVar lp fromCols sT))
          let bitsT ← if bound.isEmpty then `((0 : UInt32)) else `((1 : UInt32))
          fieldInfo := fieldInfo.push (bitsT, ← hoist (← `(rt)) (bound.map (·.expr)), ← `(fun cols $iT $sT c => $pushBody))
      -- refresh: the props that read the changed fields (`fb`, a bit per field)
      let mut refreshBody ← `((c, m))
      let mut refreshLets : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
      for (bitsT, lets, pushT) in fieldInfo.reverse, k in (List.range fieldInfo.size).reverse do
        refreshLets := refreshLets ++ lets
        refreshBody ← `(let (c, m) := if fb &&& $(lit (1 <<< k)) != 0 then (($pushT) cols $iT $sT c, m ||| $bitsT) else (c, m)
          $refreshBody)
      let tblTy ← `(Shief.Collection.Table $st $(colsTy t) $inst $row)
      elabCommand (← `(command|
        @[inline] def $(mkIdent t.name):ident : $tblTy := {
          list := fun rt => rt.$tf
          setList := fun rt kc => { rt with $tf:ident := kc, dirty := rt.dirty ||| $sub }
          link := ST.Ref.get $(childFn cs `shiefLink)
          info := $(childFn cs `shiefMountInfo)
          mount := fun rt link => Id.run do
            let hb : UInt32 := 0
            $[$preLets]*
            pure $mountFn
          rest := $restFn
          unmount := $unmountFn
          refresh := fun rt => Id.run do
            $[$refreshLets]*
            pure (fun cols $iT $sT c fb => let m : UInt32 := 0; $refreshBody) }))
      -- A `<Show>`'s region: mounts its row when the memo is true, else clears it
      if let some m := t.show? then
        let r := (rs.find? (·.name == m)).get!
        elabCommand (← `(command|
          def $(mkIdent (t.name ++ `toggle)):ident : $am Unit := fun rt =>
            if rt.$(mkIdent r.field) then Shief.Collection.Table.push $(mkIdent t.name) {} rt
            else Shief.Collection.Table.clear $(mkIdent t.name) rt))
      -- An array `<For>`'s table: reconciled with the array
      if let some (src, key?) := t.each? then
        let r := (rs.find? (·.name == src)).get!
        let f := mkIdent r.field
        let body ← match key? with
          | some kf => `(Shief.Collection.Table.setAll $(mkIdent t.name) rt.$f $kf rt)
          | none => `(Shief.Collection.Table.setAllIndexed $(mkIdent t.name) rt.$f rt)
        elabCommand (← `(command| def $(mkIdent (t.name ++ `sync)):ident : $am Unit := fun rt => $body))
      for sf in t.schema.fields, (bitsT, lets, pushT) in fieldInfo do
        let ty := mkCIdent sf.ty
        let col := mkIdent sf.colName
        let fid := mkIdent (t.name ++ Name.mkSimple s!"{sf.name}✝field")
        let ns (n : String) : Ident := mkIdent (t.name ++ Name.mkSimple s!"{n}_{sf.name}")
        elabCommand (← `(command|
          @[inline] def $fid:ident : Shief.Collection.Field $st $(colsTy t) $inst $ty := {
            col := fun c => c.$col
            setCol := fun c x => { c with $col:ident := x }
            bits := $bitsT
            push := fun rt => Id.run do
              $[$lets]*
              pure $pushT }))
        elabCommand (← `(command| @[inline] def $(ns "get"):ident (slot : Shief.Runtime.SlotId) : $am $ty :=
          Shief.Collection.Table.get $(mkIdent t.name) $fid slot))
        elabCommand (← `(command| @[inline] def $(ns "set"):ident (slot : Shief.Runtime.SlotId) (v : $ty) : $am Unit :=
          Shief.Collection.Table.set $(mkIdent t.name) $fid slot v))
        elabCommand (← `(command| @[inline] def $(ns "modify"):ident (slot : Shief.Runtime.SlotId) (g : $ty → $ty) : $am Unit :=
          Shief.Collection.Table.modify $(mkIdent t.name) $fid slot g))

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

    let pbT ← `(pb)
    let baseT ← `(base)

    -- First render: the mount record
    elabCommand (← `(command| def $(mkIdent `shiefRecord):ident (st : $st) : BaseIO Unit :=
      $(← doSeq recWrites)))
    -- A stateless type in a list has no `State`: its record and its patches take the prop
    -- values, and unmounting takes its first handle
    if stateless then
      let pBinders ← rs.mapM fun r => `(bracketedBinder| ($(mkIdent r.name) : $(r.ty)))
      let mut writes : Array Term := #[]
      for op in tmplOps 0 do
        writes := writes ++ (← valueWrites (← `(st)) #[] op)
      elabCommand (← `(command| @[inline] def $(mkIdent `shiefRecordP):ident $[$pBinders]* : BaseIO Unit :=
        $(← doSeq writes)))
      let maskT ← `(mask)
      let mut patches : Array Term := #[]
      for op in shellOps, k in [:shellOps.size] do
        if op.mask.isZero then continue
        let t ← patchTerm (← `(st)) pbT baseT #[] k op
        patches := patches.push (← `(if ($maskT &&& $(← u64Lit op.mask[0]!)) != 0 then $t else pure ()))
      elabCommand (← `(command|
        def $(mkIdent `shiefPatch):ident (base pb : UInt32) (mask : UInt64) $[$pBinders]* : BaseIO Unit :=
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
      let f ← if cl.sig.stateless then `(fun d b _ => $(childFn cl.sig `shiefUnmountBase) b d)
        else `(fun d _ c => $(childFn cl.sig `shiefUnmount) c d)
      unmountItems := unmountItems.push (← `(st.$(tblField t).forEach $f false))
    unmountItems := unmountItems.push (← `(Shief.Runtime.OpBuf.releaseNodes st.base $(lit cv.shellTmpl.stride)))
    let unmountBody ← doSeq unmountItems
    elabCommand (← `(command|
      def $iUnmount:ident (st : $st) (detach : Bool) : BaseIO Unit := do
        if detach then Shief.Runtime.OpBuf.removeNode st.base
        $unmountBody:term))

    -- Flush: memos (early cutoff) → bindings → selections → children (props, contexts) → lists
    let cur := mkIdent `cur
    let curT : Term := cur
    let mut flushItems : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
    for m in memoOrder do
      let dm := depMask rs m.memo?.get!
      if dm.isZero then continue
      let f := mkIdent m.field
      let body ← withReactives curT rs m.memo?.get!
      let markM ← markMask rs.size m
      flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
        if $(← maskTest dm) then
          let v : $(m.ty) := $body
          if v != ($cur).$f then
            $cur:ident := { $cur with $f:ident := v }
            $markM:doSeqItem))
    for op in shellOps, k in [:shellOps.size] do
      if op.mask.isZero then continue
      let t ← patchTerm curT pbT baseT rs k op
      flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
        if $(← maskTest op.mask) then $t:term))
    for c in cv.children, i in [:cv.children.size] do
      let cf := childField i
      let feeds : Array (Name × Term) := c.props.map (fun (p, e) => (fld "shiefSetProp_" p, e)) ++
        c.sig.ctxNeeds.map fun x => (ctxSetter x, ctxValue x)
      for (setter, e) in feeds do
        let dm := depMask rs e
        if dm.isZero then continue
        let v ← withReactives curT rs e
        flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
          if $(← maskTest dm) then
            let c := ($cur).$cf
            $cur:ident := { $cur with $cf:ident := default }
            $cur:ident := { $cur with $cf:ident := $(childFn c.sig setter) c $v }))
      flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
        if $(childFn c.sig `shiefIsDirty) ($cur).$cf then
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
          if dm.isZero then continue
          let lets ← hoist curT #[key]
          let selF := mkIdent (Name.mkSimple s!"selPrev_{k}")
          let (offF, onF) ← if cl.sig.stateless then pure (← `(fun c => c), ← `(fun c => c))
            else pure (← `(fun c => $setter c false), ← `(fun c => $setter c true))
          flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
            if $(← maskTest dm) then
              $[$lets]*
              let v : UInt32 := $key
              let p := ($cur).$selF
              if v != p then
                let kc := ($cur).$tf
                $cur:ident := { $cur with $tf:ident := default }
                $cur:ident := { $cur with
                  $tf:ident := (kc.modifyAt $offF $bitT ⟨p⟩).modifyAt $onF $bitT ⟨v⟩,
                  $selF:ident := v }))
        | none =>
          let dm := depMask rs lp.expr
          if dm.isZero then continue
          -- (a value the same for every row is set without a closure: `setLive`)
          let (lets, upd) ← if cl.sig.stateless then pure (#[], ← `(kc.mapLive (fun _ _ _ c => c) $bitT))
            else if lp.isConst then
              pure (← hoist curT #[lp.expr], ← `(kc.setLive $setter $(lp.expr) $bitT))
            else
              pure (← hoist curT #[lp.expr], ← `(kc.mapLive (fun cols i $sT c => $setter c $(← listPropAt cl.rowVar cl.slotVar lp
                  (colsRead t.schema (← `(cols)) (← `(i))) sT)) $bitT))
          flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
            if $(← maskTest dm) then
              $[$lets]*
              let kc := ($cur).$tf
              $cur:ident := { $cur with $tf:ident := default }
              $cur:ident := { $cur with $tf:ident := $upd }))
    -- `<Show>` regions: mount or unmount the body when the memo changes; array `<For>`s:
    -- reconcile with the array when it changes
    for t in tables do
      let (src, act) := match t.show?, t.each? with
        | some m, _ => (m, `toggle)
        | none, some (src, _) => (src, `sync)
        | none, none => (.anonymous, .anonymous)
      if src.isAnonymous then continue
      let r := (rs.find? (·.name == src)).get!
      flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
        if $(← maskTest (bitOf rs.size r)) then
          let ((), c) ← $(mkIdent (t.name ++ act)):ident $cur
          $cur:ident := c))
    for (t, cl) in compTables, li in [:compTables.size] do
      let tf := tblField t
      let cs := cl.sig
      -- A stateless instance is patched with its props computed from the columns. The
      -- patch reads this component's state and the row type's link from `env`, so that it
      -- closes over nothing and `flushDirty` is specialized to it.
      let flushFn ← if cs.stateless then do
          let sT ← `(s)
          let rtT ← `(rt)
          let (lets, args) ← propArgs li rtT sT (colsRead t.schema (← `(cols)) (← `(i)))
          let patch := childFn cs `shiefPatch
          `(fun kc => do
              let link ← ST.Ref.get $(childFn cs `shiefLink)
              kc.flushDirty ($cur, link) (fun env cols i $sT base bits _ => do
                let rt := env.1
                $[$lets]*
                ($patch:ident base env.2.patchBase bits.toUInt64 $args*)))
        else `(fun kc => kc.flushDirty () (fun _ _ _ _ _ _ c => $(childFn cs (Name.mkSimple "shiefFlush")) c))
      flushItems := flushItems.push (← `(Lean.Parser.Term.doSeqItem|
        if (($cur).$tf).hasDirty then
          let kc := ($cur).$tf
          $cur:ident := { $cur with $tf:ident := default }
          let kc ← (($flushFn) kc)
          $cur:ident := { $cur with $tf:ident := kc }))
    let mut maskInits : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
    let mut clearT ← `({ $cur with dirty := 0 })
    for k in [:nWords] do
      maskInits := maskInits.push (← `(Lean.Parser.Term.doSeqItem| let mut $(maskVar k):ident := rt.$(mkIdent (dirtyField k))))
      if k > 0 then clearT ← `({ $clearT with $(mkIdent (dirtyField k)):ident := 0 })
    elabCommand (← `(command|
      def $iFlush:ident (rt : $st) : BaseIO $st := do
        let pb := rt.pBase
        let base := rt.base.raw
        let mut $cur:ident := rt
        $[$maskInits]*
        $[$flushItems]*
        return $clearT))

    -- Mount: props, then contexts
    let propBinders ← (props ++ ctxRs.map fun r => (rs.find? (·.field == r.field)).get!).mapM fun p =>
      `(bracketedBinder| ($(mkIdent p.name) : $(p.ty)))
    let mut mountItems : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
    for s in signals do
      mountItems := mountItems.push (← `(Lean.Parser.Term.doSeqItem|
        let $(mkIdent s.name) : $(s.ty) := $(s.init?.get!)))
    for m in memoOrder do
      mountItems := mountItems.push (← `(Lean.Parser.Term.doSeqItem|
        let $(mkIdent m.name) : $(m.ty) := $(m.memo?.get!)))
    -- After the record (`shiefRest`): content for children's slots (each fragment mounted
    -- detached), then the children, with the values at that point
    let mut restItems : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
    unless cv.frags.isEmpty do
      restItems := restItems.push (← `(Lean.Parser.Term.doSeqItem| let link ← ST.Ref.get $iLink))
    for _ in cv.frags, k in [:cv.frags.size] do
      let ops := tmplOps (k + 1)
      let (u, f) := recWordsOf ops
      let mut items : Array Term := #[← `(Shief.Runtime.OpBuf.mountHead ⟨(link.tmplBase + $(lit (k + 1))).toUInt16⟩
          Shief.Runtime.NodeId.none Shief.Runtime.NodeId.none 1 0 st.base st.hBase $(lit u) $(lit f))]
      for op in ops do items := items ++ (← valueWrites (← `(st)) rs op)
      items := items.push (← `(Shief.Runtime.OpBuf.mountEnd))
      restItems := restItems.push (← `(Lean.Parser.Term.doSeqItem| $(← doSeq items):term))
    -- A slot filled by a fragment gets the fragment's root
    let fragArg (a : Term) : CommandElabM Term := do
      match (List.range cv.frags.size).find? (fun k => a.raw.isIdent && a.raw.getId == fragLocal k) with
      | some k => `((st.base.raw + $(lit cv.fragRoots[k]!)))
      | none => pure a
    for c in cv.children, i in [:cv.children.size] do
      let args ← (c.props.map (·.2) ++ c.sig.ctxNeeds.map ctxValue).mapM fragArg
      let args ← args.mapM (withReactives (← `(st)) rs)
      restItems := restItems.push (← `(Lean.Parser.Term.doSeqItem|
        let st := { st with $(childField i):ident := ← ($(childFn c.sig (Name.mkSimple "shiefMount")) Shief.Runtime.NodeId.none
          (Shief.Runtime.NodeId.mk (st.base.raw + $(lit c.slotOffset))) (st.hBase + $(lit childOffsets[i]!)) $args*) }))
    for t in tables do
      if let some m := t.show? then
        let r := (rs.find? (·.name == m)).get!
        restItems := restItems.push (← `(Lean.Parser.Term.doSeqItem|
          let st ← if st.$(mkIdent r.field) then
              (do let ((), st) ← $(mkIdent (t.name ++ `toggle)):ident st; pure st)
            else pure st))
      if t.each?.isSome then
        restItems := restItems.push (← `(Lean.Parser.Term.doSeqItem|
          let st ← (do let ((), st) ← $(mkIdent (t.name ++ `sync)):ident st; pure st)))
    let mut stateVals : Array Term := #[← `(Shief.Runtime.NodeId.mk baseRaw), ← `(hBase), ← `(link.patchBase), ← `(0), ← `(#[])]
    for r in rs do stateVals := stateVals.push (mkIdent r.name)
    for (_, ty, e) in vars do stateVals := stateVals.push (← `(($e : $ty)))
    for (t, cl) in compTables, li in [:compTables.size] do
      let anchor ← match cl.anchorSlotOffset with
        | some a => `(Shief.Runtime.NodeId.mk (baseRaw + $(lit a)))
        | none => `(Shief.Runtime.NodeId.none)
      stateVals := stateVals.push (← `(Shief.Collection.KeyedComps.empty (Row := $(rowTy t))
        (Shief.Runtime.NodeId.mk (baseRaw + $(lit cl.parentSlotOffset))) $anchor
        (hBase + $(lit (listOffsets[li]! + 1)))))
    for _ in cv.children do
      stateVals := stateVals.push (← `(default))
    -- Each selector's key, as first rendered
    for lps in listProps do
      for lp in lps do
        if let some (key, _) := lp.sel? then stateVals := stateVals.push (← `(($key : UInt32)))
    for _ in [1:nWords] do
      stateVals := stateVals.push (← `(0))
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
            -- a bare signal (checked above when the subtree writes `c`)
            match (if e.raw.isIdent then signals.find? (·.name == e.raw.getId) else none) with
            | some s => `($(mkIdent (s.name ++ (Name.mkSimple "set"))) $vT)
            | none => `(pure ())
          | none => `($iBubble ($(mkIdent (outCtx c)) $vT))
        alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $(ctor (outCtx c)) $(mkIdent `shiefV) => ($arm : $am Unit)))
      if alts.isEmpty then return none
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $(ctor (`Out ++ `shiefNone)) => (pure () : $am Unit)))
      return some (← `(match $mT:term with $alts:matchAlt*))
    -- Each arm handles the tags `lo‥hi`; dispatch binary-searches them
    let mut arms : Array (Nat × Nat × Term) := #[]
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
          let (lets, args) ← propArgs li (← `(rt)) sT (colsRead t.schema (← `(cols)) (← `(i)))
          let lets := lets ++ #[← `(Lean.Parser.Term.doSeqItem| let link ← ST.Ref.get $(childFn cs `shiefLink)),
            ← `(Lean.Parser.Term.doSeqItem| let hb : UInt32 := 0)]
          pure (lets, ← `(fun cols i $sT base _ => do
              let c := $(childFn cs `shiefInit) base hb link $args*
              let ((), c) ← ($childDispatch (← Shief.Runtime.In.levelTag) c)
              pure (c.outbox, ())), ← `(fun _ => false))
        else pure (#[], ← `(fun _ _ _ _ c => do
              let ((), c) ← ($childDispatch (← Shief.Runtime.In.levelTag) c)
              pure ($(childFn cs `shiefTakeOutbox) c)), ← `($(childFn cs `shiefIsDirty)))
      arms := arms.push (off + 1, off + 1, ← `(do
          let s ← Shief.Runtime.In.routeNext
          $[$lets]*
          let kc := rt.$tf
          let rt := { rt with $tf:ident := default }
          let (r, kc) ← kc.dispatch $stepT $isDirtyT (Shief.Runtime.SlotId.mk s)
          let rt := { rt with $tf:ident := kc, dirty := if kc.hasDirty then rt.dirty ||| $sub else rt.dirty }
          $tail:term))
    for c in cv.children.reverse, i in (List.range cv.children.size).reverse do
      let off := childOffsets[i]!
      let cf := childField i
      let deliver ← deliverChain c.sig c.events
      let tail ← match deliver with
        | none => `(let _ := msgs; pure ((), rt))
        | some d => `(if msgs.isEmpty then pure ((), rt) else
            (do for $(mkIdent `shiefMsg):ident in msgs do $d:term : $am Unit) rt)
      arms := arms.push (off + 1, off + c.sig.handlerCount, ← `(do
          let c := rt.$cf
          let rt := { rt with $cf:ident := default }
          let ((), c) ← ($(childFn c.sig (Name.mkSimple "shiefDispatch")) (tag - $(lit off)) c)
          let (msgs, c) := $(childFn c.sig `shiefTakeOutbox) c
          let d := $(childFn c.sig `shiefIsDirty) c
          let rt := { rt with $cf:ident := c, dirty := if d then rt.dirty ||| $sub else rt.dirty }
          $tail:term))
    let payloadT ← `(shiefPayload)
    for hb in cv.handlers.reverse do
      let (call, usesPayload) ← completeCall actions hb.expr payloadT
      let arm ← if usesPayload then
          `(do let shiefPayload ← Shief.Event.read $(mkCIdent hb.event); ($call : $am Unit) rt)
        else `(($call : $am Unit) rt)
      arms := arms.push (hb.tag, hb.tag, arm)
    for (a, tag, ty) in cbs do
      let arm ← if (actions.find? (·.name == a)).any (·.params.size == 1) then
          `(do let shiefPayload : $ty ← Shief.HostRepr.read; ($(mkIdent a) shiefPayload : $am Unit) rt)
        else `(($(mkIdent a) : $am Unit) rt)
      arms := arms.push (tag, tag, arm)
    let sorted := arms.qsort (·.1 < ·.1)
    let none ← `(pure ((), rt))
    let body ← tagSearch sorted none 0 sorted.size
    elabCommand (← `(command|
      def $iDispatch:ident (tag : UInt32) : $am Unit := fun rt => $body))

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
          ST.Ref.set $ref ⟨$(lit l.patchBase), $(lit l.tmplBase)⟩))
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
        def $iDisp:ident (_tag : UInt32) : BaseIO Unit := do
          let rt ← ST.Ref.swap $iRef default
          let ((), rt) ← ($iDispatch (← Shief.Runtime.In.levelTag) rt)
          let rt := { rt with outbox := #[] }
          let rt ← ($iFlush rt)
          ST.Ref.set $iRef rt
          Shief.Runtime.OpBuf.flush))
  finally
    elabCommand (← `(command| end $nameId:ident))
  return sig

/-! ### Recursion

A component `C` that renders itself (in a `<For>` or `<Show>`, directly or through a
generated row) is used while it is being defined. Those uses go through an erased interface,
`C.shiefRec`: its `State` is `AnyState`, and its functions are `@[extern]` constants that
`@[export]` definitions implement once `C` exists. `C.Out` and `C.shiefLink` are declared
first, so that rows can deliver `C`'s messages. Components that render each other (a
`mutual` block) each get one; what the interfaces need ahead of the components (their
contexts and handler tags) is worked out by the group driver, below. -/

/-- The symbol of function `f` of a recursive component's erased interface. -/
private def recSym (fullName : Name) (f : String) : TSyntax `str :=
  Syntax.mkStrLit s!"shief_rec_{fullName.hash}_{f}"

/-- The value types an instance is made with: its props, then its contexts. -/
private def instanceArgTys (spec : CompSpec) (needs : Array CtxRef) : Array Term :=
  spec.props.map (·.ty) ++ needs.map fun c => (mkCIdent c.ty : Term)

/-- `C.Out`, `C.shiefLink`, and the erased interface `C.shiefRec` (see above). -/
private def declareErased (spec : CompSpec) (sig : CompSig) : CommandElabM Unit := do
  let short := spec.nameId.getId
  let fullName := sig.fullName
  let ns := mkIdent short
  elabCommand (← `(command| namespace $ns:ident))
  try
    let mut ctors : Array (TSyntax ``Lean.Parser.Command.ctor) := #[← `(Lean.Parser.Command.ctor| | $(mkIdent `shiefNone):ident)]
    for e in spec.events do
      ctors := ctors.push (← match e.payload with
        | some ty => `(Lean.Parser.Command.ctor| | $(mkIdent e.name):ident (v : $ty))
        | none => `(Lean.Parser.Command.ctor| | $(mkIdent e.name):ident))
    for c in sig.ctxNeeds do
      ctors := ctors.push (← `(Lean.Parser.Command.ctor| | $(mkIdent (Name.mkSimple s!"ctx_{c.id}")):ident (v : $(mkCIdent c.ty))))
    elabCommand (← `(command| inductive $(mkIdent `Out):ident where $[$ctors]*))
    elabCommand (← `(command| initialize $(mkIdent `shiefLink):ident : IO.Ref Shief.Runtime.Link ← IO.mkRef {}))
  finally
    elabCommand (← `(command| end $ns:ident))
  let rec arrows (tys : List Term) (r : Term) : CommandElabM Term := match tys with
    | [] => pure r
    | t :: ts => do `($t → $(← arrows ts r))
  let api := mkIdent (short ++ `shiefRec)
  elabCommand (← `(command| namespace $api:ident))
  try
    let st := mkIdent `State
    let link ← `(Shief.Runtime.Link)
    let out := mkCIdent (fullName ++ `Out)
    elabCommand (← `(command| abbrev $st:ident : Type := Shief.Collection.AnyState))
    elabCommand (← `(command| @[reducible] def $(mkIdent `shiefLink):ident : IO.Ref Shief.Runtime.Link :=
      $(mkCIdent (fullName ++ `shiefLink))))
    let args := (instanceArgTys spec sig.ctxNeeds).toList
    -- An explicit inhabitant: instance search gives up on long arrows
    let decl (f : String) (n : Name) (tys : List Term) (r dflt : Term) : CommandElabM Unit := do
      let holes ← tys.toArray.mapM fun _ => `(_)
      let body ← if holes.isEmpty then pure dflt else `(fun $holes* => $dflt)
      elabCommand (← `(command| @[extern $(recSym fullName f):str] opaque $(mkIdent n):ident : $(← arrows tys r) := $body))
    let none0 ← `((⟨0⟩ : $st))
    decl "init" `shiefInit ([← `(UInt32), ← `(UInt32), link] ++ args) st none0
    decl "mount" `shiefMount ([← `(Shief.Runtime.NodeId), ← `(Shief.Runtime.NodeId), ← `(UInt32)] ++ args) (← `(BaseIO $st)) (← `(pure $none0))
    decl "record" `shiefRecord [st] (← `(BaseIO Unit)) (← `(pure ()))
    decl "rest" `shiefRest [st] (← `(BaseIO $st)) (← `(pure $none0))
    decl "unmount" `shiefUnmount [st, ← `(Bool)] (← `(BaseIO Unit)) (← `(pure ()))
    decl "flush" `shiefFlush [st] (← `(BaseIO $st)) (← `(pure $none0))
    decl "dispatch" `shiefDispatch [← `(UInt32), st] (← `(BaseIO (Unit × $st))) (← `(pure ((), $none0)))
    decl "info" `shiefMountInfo [link] (← `(Shief.Collection.MountInfo)) (← `(default))
    decl "take" `shiefTakeOutbox [st] (← `(Array $out × $st)) (← `((#[], $none0)))
    decl "dirty" `shiefIsDirty [st] (← `(Bool)) (← `(false))
    for p in spec.props, i in [:spec.props.size] do
      decl s!"setp{i}" (fld "shiefSetProp_" p.name) [st, p.ty] st none0
    for c in sig.ctxNeeds, i in [:sig.ctxNeeds.size] do
      decl s!"setc{i}" (ctxSetter c) [st, mkCIdent c.ty] st none0
  finally
    elabCommand (← `(command| end $api:ident))

/-- The `@[export]` definitions behind `C.shiefRec`, once `C` is defined. -/
private def defineErased (spec : CompSpec) (sig : CompSig) : CommandElabM Unit := do
  let fullName := sig.fullName
  let real (n : Name) : Ident := mkCIdent (fullName ++ n)
  let api := mkIdent (spec.nameId.getId ++ `shiefRec)
  let any ← `(Shief.Collection.AnyState)
  let st := real `State
  let argTys := instanceArgTys spec sig.ctxNeeds
  let xs : Array Ident := argTys.mapIdx fun i _ => mkIdent (Name.mkSimple s!"x{i}")
  let binders ← (xs.zip argTys).mapM fun (x, t) => `(bracketedBinder| ($x : $t))
  let impl (f : String) (bs : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) (ty body : Term) : CommandElabM Unit := do
    elabCommand (← `(command|
      @[export $(mkIdent (Name.mkSimple (recSym fullName f).getString)):ident]
      unsafe def $(mkIdent (Name.mkSimple s!"impl✝{f}")):ident $[$bs]* : $ty := $body))
  elabCommand (← `(command| namespace $api:ident))
  try
    impl "init" (#[← `(bracketedBinder| (b : UInt32)), ← `(bracketedBinder| (h : UInt32)),
        ← `(bracketedBinder| (l : Shief.Runtime.Link))] ++ binders) any
      (← `(unsafeCast ($(real `shiefInit) b h l $xs*)))
    impl "mount" (#[← `(bracketedBinder| (p : Shief.Runtime.NodeId)), ← `(bracketedBinder| (a : Shief.Runtime.NodeId)),
        ← `(bracketedBinder| (h : UInt32))] ++ binders) (← `(BaseIO $any))
      (← `(do let c ← ($(real `shiefMount) p a h $xs*); pure (unsafeCast c)))
    impl "record" #[← `(bracketedBinder| (s : $any))] (← `(BaseIO Unit))
      (← `($(real `shiefRecord) (unsafeCast s : $st)))
    impl "rest" #[← `(bracketedBinder| (s : $any))] (← `(BaseIO $any))
      (← `(do let c ← ($(real `shiefRest) (unsafeCast s : $st)); pure (unsafeCast c)))
    impl "unmount" #[← `(bracketedBinder| (s : $any)), ← `(bracketedBinder| (d : Bool))] (← `(BaseIO Unit))
      (← `($(real `shiefUnmount) (unsafeCast s : $st) d))
    impl "flush" #[← `(bracketedBinder| (s : $any))] (← `(BaseIO $any))
      (← `(do let c ← ($(real `shiefFlush) (unsafeCast s : $st)); pure (unsafeCast c)))
    impl "dispatch" #[← `(bracketedBinder| (t : UInt32)), ← `(bracketedBinder| (s : $any))] (← `(BaseIO (Unit × $any)))
      (← `(do let ((), c) ← ($(real `shiefDispatch) t (unsafeCast s : $st)); pure ((), unsafeCast c)))
    impl "info" #[← `(bracketedBinder| (l : Shief.Runtime.Link))] (← `(Shief.Collection.MountInfo))
      (← `($(real `shiefMountInfo) l))
    impl "take" #[← `(bracketedBinder| (s : $any))] (← `(Array $(real `Out) × $any))
      (← `(let (ob, c) := $(real `shiefTakeOutbox) (unsafeCast s : $st); (ob, unsafeCast c)))
    impl "dirty" #[← `(bracketedBinder| (s : $any))] (← `(Bool))
      (← `($(real `shiefIsDirty) (unsafeCast s : $st)))
    for p in spec.props, i in [:spec.props.size] do
      impl s!"setp{i}" #[← `(bracketedBinder| (s : $any)), ← `(bracketedBinder| (v : $(p.ty)))] any
        (← `(unsafeCast ($(real (fld "shiefSetProp_" p.name)) (unsafeCast s : $st) v)))
    for c in sig.ctxNeeds, i in [:sig.ctxNeeds.size] do
      impl s!"setc{i}" #[← `(bracketedBinder| (s : $any)), ← `(bracketedBinder| (v : $(mkCIdent c.ty)))] any
        (← `(unsafeCast ($(real (ctxSetter c)) (unsafeCast s : $st) v)))
  finally
    elabCommand (← `(command| end $api:ident))

/-! ### Templates

A component with type parameters (`shief_component List (α : Type) where …`) or with slots
declared by `slot n (x : T) …` is a template: it is stored, and each use makes a component
from it, in the template's scope, in namespace `<template>.inst✝h`:
- its type parameters are abbreviations for the types the use's props imply (unifying each
  prop's declared type with the type of the value given),
- each `<Slot name="n" x={e}/>` of a slot declared with `slot` shows a component made from the
  content the use gives for `n` (`<Fill name="n">`, or the children for `default`), which reads
  the slot's values by their declared names. That content component is made like an inline
  `<For>` body's row (see above), in the user's scope: what the content reads of the user
  travels as props (`pass✝n✝r` of the made component, passed on), and each handler is an
  event, passed on by the made component as its `out✝n✝k`.
A use with no such content shares the component made for the same types. -/

structure TemplateDecl where
  fullName : Name
  /-- The `shief_component` command. -/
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

/-- The components being made from templates (a template can't render itself). -/
initialize shiefInstantiatingRef : IO.Ref (Array Name) ← IO.mkRef #[]

def findTemplate? (env : Environment) (currNs query : Name) : Option TemplateDecl :=
  resolveIn (shiefTemplateExt.getState env) (·.fullName) (·.fullName.componentsRev.head!) currNs query

/-- A template's name and clauses. -/
private def templateParts (t : TemplateDecl) : CommandElabM (Ident × Array (TSyntax `shiefClause)) := do
  let `(command| shief_component $n:ident $_ps:shiefTypeParam* where $cls:shiefClause*) := t.stx
    | throwErrorAt t.stx "Shief: internal error: not a template"
  return (n, cls)

/-- `abbrev n : Type := v`. -/
private def addTypeAbbrev (n : Name) (v : Expr) : CommandElabM Unit := liftCoreM do
  addAndCompile <| .defnDecl (mkDefinitionValEx n [] (mkSort Level.one) v (.abbrev) .safe [n])
  setReducibilityStatus n .reducible

/-- Types written in the template, elaborated in its scope over its parameters (as loose
    bound variables). -/
private def templateTypes (t : TemplateDecl) (tys : Array Term) : CommandElabM (Array Expr) :=
  withScope (fun sc => { sc with currNamespace := t.ns, openDecls := t.opens }) <| liftTermElabM do
    let decls := t.params.map fun p => (p, fun (_ : Array Expr) => pure (mkSort Level.one))
    withLocalDeclsD decls fun xs => tys.mapM fun ty => do
      let e ← elabType ty
      synthesizeSyntheticMVarsNoPostponing
      return (← instantiateMVars e).abstract xs

/-- The template's parameters, from the types of the props a use gives. -/
private def inferParams (t : TemplateDecl) (propTys : Array (Name × Expr)) (givenVals : Array (Name × Term))
    (locals : Array (Name × Term)) (ref : Syntax) : CommandElabM (Array Expr) := liftTermElabM do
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

/-- Applies `f` to every term in a view (handlers too, if `handlers`). -/
private partial def mapViewTerms (f : Syntax → Syntax) (handlers : Bool := true) : ViewNode → ViewNode
  | .text v s => .text v s
  | .splice e s => .splice ⟨f e⟩ s
  | .showNode c chs s => .showNode ⟨f c⟩ (chs.map (mapViewTerms f handlers)) s
  | .forNode e k? rv sv chs s => .forNode ⟨f e⟩ (k?.map (⟨f ·⟩)) rv sv (chs.map (mapViewTerms f handlers)) s
  | .slot n s => .slot n s
  | .scopedSlot n args s => .scopedSlot n (args.map fun (k, e) => (k, ⟨f e⟩)) s
  | .fill n chs s => .fill n (chs.map (mapViewTerms f handlers)) s
  | .elem tag attrs chs s =>
    let attrs := attrs.map fun
      | .staticAttr k v a => .staticAttr k v a
      | .dynAttr k e a => .dynAttr k ⟨f e⟩ a
      | .dynClass e a => .dynClass ⟨f e⟩ a
      | .toggleClass c e a => .toggleClass c ⟨f e⟩ a
      | .dynProp p e a => .dynProp p ⟨f e⟩ a
      | .styleProp p e a => .styleProp p ⟨f e⟩ a
      | .event ev e a => .event ev (if handlers then ⟨f e⟩ else e) a
    .elem tag attrs (chs.map (mapViewTerms f handlers)) s

/-- `x.rest` → `v.x.rest` for each slot value `x`: the content reads them as fields of `v`. -/
private partial def renameArgs (args : Array Name) (v : Name) (stx : Syntax) : Syntax :=
  match stx with
  | .ident _ _ val _ => if args.contains val.getRoot then mkIdentFrom stx (v ++ val) else stx
  | .node info kind args' => .node info kind (args'.map (renameArgs args v))
  | s => s

/-- The local the content's slot values are fields of. -/
private def argVar : Name := Name.mkSimple "arg✝"

/-- One scoped slot's content, as a component. -/
private structure ScopedUse where
  slot    : String
  /-- The content component. -/
  comp    : Name
  /-- The slot values it reads. -/
  args    : Array Name
  /-- What it reads of the user: its prop, the prop's type (an abbreviation), and the value
      the user passes. -/
  passes  : Array (Name × Name × Term)
  events  : Array EventDecl
  /-- The user's handler of each event. -/
  handlers : Array Term

/-- A scoped slot's content as a component (see above), and how to use it. -/
private def contentComponent (parent : CompSpec) (scopes : Array (Name × Name × TableDecl)) (genName : Name) (slot : String)
    (args : Array (Name × Expr)) (body : Array ViewNode) (ref : Syntax) : CommandElabM (CompSpec × ScopedUse) := do
  let genFull := (← getCurrNamespace) ++ genName
  let mut fields : Array StoreField := #[]
  for (x, ty) in args, i in [:args.size] do
    let n := genFull ++ Name.mkSimple s!"arg✝{i}"
    addTypeAbbrev n ty
    fields := fields.push { name := x, ty := n }
  let schema : StoreSchema := { fullName := genFull, shortName := genName, fields }
  let body := body.map (mapViewTerms (renameArgs (args.map (·.1)) argVar))
  let prop (n : Name) (ty : Term) : Reactive :=
    { name := n, ty, field := fld "sig_" n, bit := 0, isProp := true, stx := ref }
  -- The rows of the `<For>`s around the use are read like the user's props: `row.f` as
  -- `row✝f`, `row` as `row✝`, `slot` as itself (handlers keep them: the user runs them)
  let mut scopeProps : Array (Reactive × Term) := #[]
  let ident (n : Name) : Term := mkIdent n
  for (rv, sv, tbl) in scopes do
    for f in tbl.schema.fields do
      scopeProps := scopeProps.push (prop (rowFieldLocal rv f.name) (mkCIdent f.ty), ident (rv ++ f.name))
    scopeProps := scopeProps.push (prop (rowAllLocal rv) (mkCIdent tbl.rowTy), ident rv)
    scopeProps := scopeProps.push (prop sv (mkCIdent ``Shief.Runtime.SlotId), ident sv)
  let body := body.map (mapViewTerms (handlers := false) fun stx =>
    scopes.foldl (fun s (rv, _, _) => renameRowFields rv s) stx)
  let parent := { parent with props := parent.props ++ scopeProps.map (·.1) }
  let b := match body with
    | #[b@(.elem tag ..)] => if isCompTag tag then wrapNodes parent.svgRoot body ref else b
    | _ => wrapNodes parent.svgRoot body ref
  let slotT ← `((Shief.Runtime.SlotId.mk 0))
  let (view, g) ← (rowNode b).run {
    parent, tbl := .anonymous, schema, rowVar := argVar, slotVar := Name.mkSimple "argSlot✝", slotT, genFull }
  let mut props : Array Reactive := #[]
  for f in g.fields do
    let some sf := schema.findField? f | throwErrorAt ref s!"Shief: unknown slot value '{f}'"
    props := props.push (prop (rowFieldLocal argVar f) (mkCIdent sf.ty))
  let rs := parent.props ++ parent.signals ++ parent.memos
  let mut passes : Array (Name × Name × Term) := #[]
  for n in g.reactives, i in [:g.reactives.size] do
    let some r := rs.find? (·.name == n) | continue
    let tyN := genFull ++ Name.mkSimple s!"pass✝{i}"
    let ty ← liftTermElabM do
      let e ← elabType r.ty
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    addTypeAbbrev tyN ty
    props := props.push (prop n (mkCIdent tyN))
    let v : Term := ((scopeProps.find? (·.1.name == n)).map (·.2)).getD (mkIdent n)
    passes := passes.push (n, tyN, v)
  let spec : CompSpec := {
    stx := ref, nameId := mkIdent genName, props, events := g.events
    actions := g.actions, ctxUses := g.ctxs, view, svgRoot := parent.svgRoot, payloads := g.payloads }
  return (spec, { slot, comp := genFull, args := g.fields, passes, events := g.events
                  handlers := g.handlers.map (·.2) })

private def passProp (slot : String) (r : Name) : Name := Name.mkSimple s!"pass✝{slot}✝{r}"
private def outEventOf (slot : String) (k : Nat) : Name := Name.mkSimple s!"out✝{slot}✝{k}"
private def fwdActionOf (slot : String) (k : Nat) : Name := Name.mkSimple s!"fwd✝{slot}✝{k}"

/-- A component made from a template gets the content components' plumbing: props passed
    on, events passed up, and its scoped `<Slot>`s replaced by the content components. -/
private partial def plumbInstance (spec : CompSpec) (uses : Array ScopedUse) : CommandElabM CompSpec := do
  let str (n : Name) : String := n.toString (escape := false)
  let mut props := spec.props
  let mut events := spec.events
  let mut actions := spec.actions
  for u in uses do
    for (r, tyN, _) in u.passes do
      props := props.push { name := passProp u.slot r, ty := mkCIdent tyN, field := fld "sig_" (passProp u.slot r)
                            bit := 0, isProp := true, stx := spec.stx }
    for e in u.events, k in [:u.events.size] do
      let out := outEventOf u.slot k
      events := events.push { name := out, payload := e.payload }
      let emit := mkIdent (out ++ `emit)
      let v := Name.mkSimple "v✝"
      actions := actions.push <| ← match e.payload with
        | some p => do pure { name := fwdActionOf u.slot k, params := #[(v, p, p.getId)], body := ← `($emit:ident $(mkIdent v):ident) }
        | none => do pure { name := fwdActionOf u.slot k, params := #[], body := ← `($emit:ident) }
  let isScoped (n : String) : Bool := spec.scopedSlots.any (·.1 == n)
  let useSlot (n : String) (args : Array (String × Term)) (s : Syntax) : CommandElabM (Array ViewNode) := do
    let some u := uses.find? (·.slot == n) | return #[]
    let mut attrs : Array ViewAttr := #[]
    for x in u.args do
      let some (_, e) := args.find? (·.1 == str x)
        | throwErrorAt s s!"Shief: <Slot name=\"{n}\"> needs {x}=\{…}"
      attrs := attrs.push (.dynAttr (str (rowFieldLocal argVar x)) e s)
    for (r, _, _) in u.passes do
      attrs := attrs.push (.dynAttr (str r) (mkIdent (passProp n r)) s)
    for e in u.events, k in [:u.events.size] do
      attrs := attrs.push (.event (str e.name) (mkIdent (fwdActionOf n k)) s)
    return #[.elem (str u.comp) attrs #[] s]
  let rec go : ViewNode → CommandElabM (Array ViewNode)
    | .slot n s => if isScoped n then useSlot n #[] s else pure #[.slot n s]
    | .scopedSlot n args s => useSlot n args s
    | .elem tag attrs chs s => do return #[.elem tag attrs (← chs.flatMapM go) s]
    | .showNode c chs s => do return #[.showNode c (← chs.flatMapM go) s]
    | .forNode e k rv sv chs s => do return #[.forNode e k rv sv (← chs.flatMapM go) s]
    | .fill n chs s => do return #[.fill n (← chs.flatMapM go) s]
    | n => pure #[n]
  let view ← match ← go spec.view with
    | #[v] => pure v
    | _ => throwErrorAt spec.stx "Shief: a component's view can't be only a <Slot>"
  return { spec with props, events, actions, view }

mutual

/-- The component's `<Show>`s and inline `<For>` rows as generated components, recursively
    (children first), with its templates' uses made into components. -/
partial def expandSpec (spec : CompSpec) : CommandElabM (Array CompSpec) := do
  let (rows, spec) ← desugarFors (← instantiateTemplates (← desugarShows (← desugarEach spec)))
  let mut out := #[]
  for r in rows do out := out ++ (← expandSpec r)
  return out.push spec

/-- Elaborates a spec that does not render itself. -/
partial def elabPlain (spec : CompSpec) : CommandElabM Unit := do
  for s in ← expandSpec spec do discard <| elabSpec s

/-- Replaces each use of a template by a component made from it. -/
partial def instantiateTemplates (spec : CompSpec) : CommandElabM CompSpec := do
  let env ← getEnv
  if (shiefTemplateExt.getState env).isEmpty then return spec
  let ns ← getCurrNamespace
  let rec go (scopes : Array (Name × Name × TableDecl)) : ViewNode → StateT Nat CommandElabM ViewNode
    | .elem tag attrs chs s => do
      if isCompTag tag then
        if let some t := findTemplate? env ns (tagName tag) then
          let i ← get
          set (i + 1)
          return ← instantiate spec scopes t attrs chs s i
      return .elem tag attrs (← chs.mapM (go scopes)) s
    | .showNode c chs s => do return .showNode c (← chs.mapM (go scopes)) s
    | .fill n chs s => do return .fill n (← chs.mapM (go scopes)) s
    | .forNode e k rv sv chs s => do
      let some tbl := spec.tables.find? (·.name == forTable e)
        | return .forNode e k rv sv chs s
      let scopes := scopes.push (rv, sv, tbl)
      return .forNode e k rv sv (← chs.mapM (go scopes)) s
    | n => pure n
  let (view, _) ← (go #[] spec.view).run 0
  return { spec with view }

/-- A component made from template `t` for one use, and the use of it. -/
partial def instantiate (spec : CompSpec) (scopes : Array (Name × Name × TableDecl)) (t : TemplateDecl)
    (attrs : Array ViewAttr) (chs : Array ViewNode) (stx : Syntax) (idx : Nat) : CommandElabM ViewNode := do
  let str (n : Name) : String := n.toString (escape := false)
  let (tName, clauses) ← templateParts t
  let short := tName.getId
  let props : Array (Name × Term) := clauses.filterMap fun cl => match cl with
    | `(shiefClause| prop $x:ident : $ty) => some (x.getId, ty)
    | _ => none
  let slots : Array (String × Array (Name × Term)) := clauses.filterMap fun cl => match cl with
    | `(shiefClause| slot $x:ident $ps:shiefSlotParam*) =>
      some (if x.getId == `default then defaultSlot else x.getId.toString,
            ps.filterMap fun p => match p with
              | `(shiefSlotParam| ($pn:ident : $pt)) => some (pn.getId, pt)
              | _ => none)
    | _ => none
  -- Its type parameters, from the props given
  let vals ← if t.params.isEmpty then pure #[] else do
    let propTys ← templateTypes t (props.map (·.2))
    let given := attrs.filterMap fun | .dynAttr k e _ => some (Name.mkSimple k, e) | _ => none
    let locals := scopes.foldl (fun acc (rv, sv, tbl) =>
      acc ++ #[(rv, (mkCIdent tbl.rowTy : Term)), (sv, (mkCIdent ``Shief.Runtime.SlotId : Term))]) spec.locals
    inferParams t ((props.map (·.1)).zip propTys) given locals stx
  -- Content for its scoped slots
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
  -- The component: one per use with content, else one per types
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
      withScope (fun sc => { sc with currNamespace := instNs, openDecls := t.opens }) do
        let spec0 ← parseSpec t.stx tName clauses none
        elabPlain (← plumbInstance spec0 uses)
    finally
      shiefInstantiatingRef.set making
  -- The use
  let mut attrs := attrs
  for u in uses do
    for (r, _, v) in u.passes do
      attrs := attrs.push (.dynAttr (str (passProp u.slot r)) v stx)
    for h in u.handlers, k in [:u.handlers.size] do
      attrs := attrs.push (.event (str (outEventOf u.slot k)) h stx)
  return .elem (str instFull) attrs rest stx

end

/-! ### Groups of components that render each other

The components of one `shief_component` command, or of a `mutual` block of them, are
elaborated as a group. Before anything is generated, the views as written (`<Fill>` content
and the views of templates they use included) say which members render which. Members that
don't render each other are elaborated one by one, each after the ones it uses. Otherwise
every member goes through its erased interface (see recursion), which is declared first:
- its contexts are planned from the views: what each member and template declares, plus
  its children's, less what it provides (possibly more than it needs, which costs a field),
- its handler tags are learnt by elaborating the group once and throwing the result away
  (a parent can render a member, as a static child, before the member is elaborated),
- members are elaborated after the members they render outside any `<For>` / `<Show>`. -/

/-- A component a view renders, as the planner sees it. -/
private inductive Kid where
  | member (i : Nat)
  | tmpl (t : TemplateDecl)
  | known (s : CompSig)
  deriving Inhabited

/-- A component's subtree as written. -/
private structure GroupShape where
  uses     : Array CtxRef := #[]
  writes   : Array CtxRef := #[]
  provides : Array CtxRef := #[]
  /-- The components it renders, and whether each is outside any `<For>` / `<Show>`. -/
  kids     : Array (Kid × Bool) := #[]
  deriving Inhabited

/-- Contexts written (`c.set` / `c.modify`) in action and mount bodies. -/
private def ctxWritesOf (uses : Array (Name × CtxDecl)) (bodies : Array Syntax) : Array CtxRef :=
  let ids := bodies.foldl (fun acc b => collectSyntaxIdents b acc) #[]
  uses.filterMap fun (n, d) =>
    if ids.contains (n ++ `set) || ids.contains (n ++ `modify) then some d.ref else none

/-- A template's view and its scoped slots' names. -/
private def templateView (t : TemplateDecl) : CommandElabM (Option ViewNode × Array String) := do
  let (_, cls) ← templateParts t
  let mut view? := none
  let mut scopedNames := #[]
  for cl in cls do
    match cl with
    | `(shiefClause| view { $v:shiefViewNode }) => view? := some (← parseViewNode v)
    | `(shiefClause| slot $x:ident $_:shiefSlotParam*) =>
      scopedNames := scopedNames.push (if x.getId == `default then defaultSlot else x.getId.toString)
    | _ => pure ()
  return (view?, scopedNames)

/-- Whether a view has `<Slot name="n">` outside any `<For>` / `<Show>`. -/
private partial def slotOutside (n : String) : ViewNode → Bool
  | .slot m _ | .scopedSlot m _ _ => m == n
  | .elem _ _ chs _ | .fill _ chs _ => chs.any (slotOutside n)
  | _ => false

/-- The components a view renders (see `GroupShape.kids`), resolved in namespace `ns`. -/
private partial def viewKids (members : Array Name) (ns : Name) (v : ViewNode) : CommandElabM (Array (Kid × Bool)) := do
  let env ← getEnv
  let rec go (static : Bool) : ViewNode → StateT (Array (Kid × Bool)) CommandElabM Unit
    | .elem tag _ chs _ => do
      -- Where content for slot `n` ends up: the user's (static where the tag is), or for a
      -- scoped slot of a template, in a component where the template puts that slot
      let mut contentStatic : String → Bool := fun _ => static
      if isCompTag tag then
        let q := tagName tag
        if let some n := resolveIn members id (·.componentsRev.head!) ns q then
          modify (·.push (.member ((members.findIdx? (· == n)).getD 0), static))
        else if let some t := findTemplate? env ns q then
          modify (·.push (.tmpl t, static))
          let (tv?, scopedNames) ← templateView t
          contentStatic := fun n => static && (!scopedNames.contains n || tv?.any (slotOutside n))
        else if let some d := findComp? env ns q then
          modify (·.push (.known d.sig, static))
      for c in chs do
        match c with
        | .fill n cs _ => for c' in cs do go (contentStatic n) c'
        | c => go (contentStatic defaultSlot) c
    | .showNode _ chs _ | .forNode _ _ _ _ chs _ => do for c in chs do go false c
    | .fill _ chs _ => do for c in chs do go static c
    | _ => pure ()
  let ((), kids) ← (go true v).run #[]
  return kids

private def memberShape (members : Array Name) (ns : Name) (spec : CompSpec) : CommandElabM GroupShape := do
  return { uses := spec.ctxUses.map (·.2.ref), provides := spec.provides.map (·.1.ref)
           writes := ctxWritesOf spec.ctxUses (spec.actions.map (·.body.raw) ++ spec.mount?.toArray.map (·.raw))
           kids := ← viewKids members ns spec.view }

private def templateShape (members : Array Name) (t : TemplateDecl) : CommandElabM GroupShape :=
  withScope (fun sc => { sc with currNamespace := t.ns, openDecls := t.opens }) do
    let (_, cls) ← templateParts t
    let env ← getEnv
    let mut uses : Array (Name × CtxDecl) := #[]
    let mut provides : Array CtxRef := #[]
    let mut bodies : Array Syntax := #[]
    for cl in cls do
      match cl with
      | `(shiefClause| context $x:ident) =>
        if let some d := findCtx? env t.ns x.getId then uses := uses.push (x.getId, d)
      | `(shiefClause| provide $x:ident := $_) =>
        if let some d := findCtx? env t.ns x.getId then provides := provides.push d.ref
      | `(shiefClause| action $_:ident $_:shiefParam* := $b) => bodies := bodies.push b
      | `(shiefClause| mount := $b) => bodies := bodies.push b
      | _ => pure ()
    let (view?, _) ← templateView t
    let kids ← match view? with
      | some v => viewKids members t.ns v
      | none => pure #[]
    return { uses := uses.map (·.2.ref), provides, writes := ctxWritesOf uses bodies, kids }

/-- The members' shapes and the shapes of the templates they reach, by name. -/
private partial def groupShapes (members : Array Name) (ns : Name) (specs : Array CompSpec)
    : CommandElabM (Array GroupShape × Array (Name × GroupShape)) := do
  let shapes ← specs.mapM (memberShape members ns)
  let mut tshapes : Array (Name × GroupShape) := #[]
  let mut todo : Array TemplateDecl := shapes.flatMap fun s => s.kids.filterMap fun | (.tmpl t, _) => some t | _ => none
  while h : todo.size > 0 do
    let t := todo[todo.size - 1]
    todo := todo.pop
    if tshapes.any (·.1 == t.fullName) then continue
    let s ← templateShape members t
    tshapes := tshapes.push (t.fullName, s)
    todo := todo ++ s.kids.filterMap fun | (.tmpl t, _) => some t | _ => none
  return (shapes, tshapes)

/-- The members each member renders: through templates, and `staticOnly` outside any
    `<For>` / `<Show>`. -/
private partial def memberRefs (shapes : Array GroupShape) (tshapes : Array (Name × GroupShape)) (staticOnly : Bool)
    : Array (Array Nat) :=
  let tshape (n : Name) : GroupShape := ((tshapes.find? (·.1 == n)).map (·.2)).getD {}
  let rec reach (fuel : Nat) (kids : Array (Kid × Bool)) (acc : Array Nat) : Array Nat :=
    match fuel with
    | 0 => acc
    | fuel + 1 => kids.foldl (fun acc (k, st) =>
        if staticOnly && !st then acc else
        match k with
        | .member i => if acc.contains i then acc else acc.push i
        | .tmpl t => reach fuel (tshape t.fullName).kids acc
        | .known _ => acc) acc
  shapes.map fun s => reach (tshapes.size + 1) s.kids #[]

/-- The members in an order where each comes after the ones it uses, or a cycle. -/
private partial def orderGroup (refs : Array (Array Nat)) : Except (Array Nat) (Array Nat) := do
  let mut order : Array Nat := #[]
  let mut state := Array.replicate refs.size 0   -- 0: new, 1: on the path, 2: done
  for i in [:refs.size] do
    (order, state) ← visit i #[] order state
  return order
where
  visit (i : Nat) (path order : Array Nat) (state : Array Nat) : Except (Array Nat) (Array Nat × Array Nat) := do
    if state[i]! == 2 then return (order, state)
    if state[i]! == 1 then throw ((path.extract ((path.findIdx? (· == i)).getD 0) path.size).push i)
    let mut st := state.set! i 1
    let mut order := order
    for j in refs[i]! do
      (order, st) ← visit j (path.push i) order st
    return (order.push i, st.set! i 2)

/-- Each member's contexts (read, written), from the shapes (see above). -/
private def planGroupContexts (shapes : Array GroupShape) (tshapes : Array (Name × GroupShape))
    : Array (Array CtxRef × Array CtxRef) := Id.run do
  let all := shapes ++ tshapes.map (·.2)
  let tIdx (n : Name) : Nat := shapes.size + ((tshapes.findIdx? (·.1 == n)).getD 0)
  let mut needs := all.map (·.uses)
  let mut writes := all.map (·.writes)
  let mut changed := true
  while changed do
    changed := false
    for s in all, i in [:all.size] do
      let provided (c : CtxRef) : Bool := s.provides.any (·.id == c.id)
      let mut n := needs[i]!
      let mut w := writes[i]!
      for (k, _) in s.kids do
        let (kn, kw) := match k with
          | .member j => (needs[j]!, writes[j]!)
          | .tmpl t => (needs[tIdx t.fullName]!, writes[tIdx t.fullName]!)
          | .known sig => (sig.ctxNeeds, sig.ctxWrites)
        for c in kn do
          unless provided c || n.any (·.id == c.id) do
            n := n.push c
            changed := true
        for c in kw do
          unless provided c || w.any (·.id == c.id) do
            w := w.push c
            changed := true
      needs := needs.set! i n
      writes := writes.set! i w
  return (needs.zip writes).extract 0 shapes.size

/-- Elaborates a group of components (see above). -/
private def elabGroup (specs : Array CompSpec) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let names := specs.map (ns ++ ·.nameId.getId)
  let (shapes, tshapes) ← groupShapes names ns specs
  let refs := memberRefs shapes tshapes false
  let saved ← shiefPendingRef.get
  try
    -- Members that don't render each other: one by one
    if let .ok order := orderGroup refs then
      for i in order do elabPlain specs[i]!
      return
    for sp in specs do
      if sp.manifest?.isSome then throwErrorAt sp.stx "Shief: a shief_app can't render itself"
    let order ← match orderGroup (memberRefs shapes tshapes true) with
      | .ok o => pure o
      | .error cyc =>
        let tags := cyc.map fun i => s!"<{specs[i]!.nameId.getId}>"
        let what := if cyc.size ≤ 2 then s!"{tags[0]!} renders itself"
          else s!"{" → ".intercalate tags.toList} render each other"
        throwErrorAt specs[cyc[0]!]!.stx s!"Shief: {what} outside a <For> or <Show>, which never ends"
    let plan := planGroupContexts shapes tshapes
    let mut sigs : Array CompSig := #[]
    for sp in specs, n in names, (needs, writes) in plan do
      let events ← sp.events.mapM fun e => do pure (e.name, ← e.payload.mapM resolveGlobalConstNoOverload)
      sigs := sigs.push { fullName := n, api := n ++ `shiefRec, props := sp.props.map (·.name), events
                          handlerCount := 0, ctxNeeds := needs, ctxWrites := writes }
    -- Elaborates member `i` with the sigs given; its sig
    let elabMember (i : Nat) (sigs : Array CompSig) : CommandElabM CompSig := do
      let mut got := sigs[i]!
      for s in ← expandSpec { specs[i]! with predeclared? := some sigs[i]!.ctxNeeds } do
        got ← elabSpec s
      return got
    -- Pass 1, thrown away: handler tags
    let st ← get
    shiefPendingRef.set (saved ++ sigs)
    for sp in specs, s in sigs do declareErased sp s
    for i in order do
      let got ← elabMember i sigs
      sigs := sigs.set! i { sigs[i]! with handlerCount := got.handlerCount }
      shiefPendingRef.set (saved ++ sigs)
    set st
    -- Pass 2
    shiefPendingRef.set (saved ++ sigs)
    for sp in specs, s in sigs do declareErased sp s
    for i in order do
      let got ← elabMember i sigs
      let planned := sigs[i]!
      unless got.handlerCount == planned.handlerCount do
        throwErrorAt specs[i]!.stx s!"Shief: internal error: '{names[i]!}' has {got.handlerCount} handler tags, planned {planned.handlerCount}"
      unless got.ctxWrites.all fun c => planned.ctxWrites.any (·.id == c.id) do
        throwErrorAt specs[i]!.stx s!"Shief: internal error: '{names[i]!}' writes contexts {got.ctxWrites.map (·.id)}, planned {planned.ctxWrites.map (·.id)}"
    for sp in specs, s in sigs do defineErased sp s
  finally
    shiefPendingRef.set saved

/-- Parses a component and elaborates it (and its generated rows). -/
private def elabComponent (stx : Syntax) (nameId : Ident) (clauses : Array (TSyntax `shiefClause))
    (manifest? : Option (TSyntax `str)) : CommandElabM Unit := do
  elabGroup #[← parseSpec stx nameId clauses manifest?]

@[command_elab shiefComponentCmd]
def elabShiefComponent : CommandElab := fun stx => do
  let `(command| shief_component $n:ident $ps:shiefTypeParam* where $cls:shiefClause*) := stx
    | throwUnsupportedSyntax
  let isTemplate := !ps.isEmpty || cls.any fun cl => match cl with
    | `(shiefClause| slot $_:ident $_:shiefSlotParam*) => true
    | _ => false
  unless isTemplate do return ← elabComponent stx n cls none
  -- A template: stored, made into a component by each use (see templates)
  let params ← ps.mapM fun p => match p with
    | `(shiefTypeParam| ($x:ident : Type)) => pure x.getId
    | _ => throwErrorAt p "Shief: invalid type parameter"
  let ns ← getCurrNamespace
  let fullName := ns ++ n.getId
  if (findTemplate? (← getEnv) .anonymous fullName).isSome || (findComp? (← getEnv) .anonymous fullName).isSome then
    throwErrorAt n s!"Shief: '{fullName}' is already defined"
  modifyEnv (shiefTemplateExt.addEntry · { fullName, stx, ns, opens := (← getScope).openDecls, params })

/-- `mutual` around `shief_component`s: components that may render each other. -/
@[command_elab Lean.Parser.Command.mutual]
def elabShiefMutual : CommandElab := fun stx => do
  let cmds := stx[1].getArgs
  unless !cmds.isEmpty && cmds.all (·.getKind == ``shiefComponentCmd) do throwUnsupportedSyntax
  let specs ← cmds.mapM fun c => do
    let `(command| shief_component $n:ident $ps:shiefTypeParam* where $cls:shiefClause*) := c
      | throwUnsupportedSyntax
    let isTemplate := !ps.isEmpty || cls.any fun cl => match cl with
      | `(shiefClause| slot $_:ident $_:shiefSlotParam*) => true
      | _ => false
    if isTemplate then throwErrorAt c "Shief: a template can't be in a mutual block"
    parseSpec c n cls none
  elabGroup specs

@[command_elab shiefAppCmd]
def elabShiefApp : CommandElab := fun stx => do
  let `(command| shief_app $n:ident $[manifest := $m?:str]? where $cls:shiefClause*) := stx
    | throwUnsupportedSyntax
  -- Default: `dist/<module>-manifest.js`
  let m := m?.getD (Syntax.mkStrLit s!"dist/{← getMainModule}-manifest.js")
  elabComponent stx n cls (some m)

end Shief.Compiler
