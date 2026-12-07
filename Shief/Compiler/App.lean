/-
  Shief.Compiler.App — `shief_app` MetaM Zero-Runtime Reactive Compiler

  Parses purely declarative Shief applications:
    shief_app CounterTodoApp manifest:="dist/todo-manifest.js" where
      signal count : UInt32 := 0
      memo doubled : UInt32 := count * 2
      memo isEven : Bool := (count % 2) == 0
      table todos : TodoItem
      action inc := do count.modify (· + 1)
      view { ... }

  Compilation pipeline (100% compile-time in `CommandElabM` / `MetaM`):
  1. Parse `signal`, `memo`, `table`, `action`, and `view { ... }` clauses.
  2. Look up every `table`'s `StoreSchema` from `shiefStoreExt`.
  3. Lower `view { ... }` into `CompiledView` (`TEMPLATES`, `STRINGS`, `DELEGATED_EVENTS`,
     minimal `WalkNode` trees, shell bindings, `<For>` batch schemas & per-field bindings).
  4. Infer exact monomorphic types for every `{expr}` text splice via `MetaM`.
  5. Build static dependency DAG over signals + memos and run Kahn's topological sort
     (compile-time error on any cycle!); assign `dirtyMask` bits `0..63`.
  6. Emit `dist/<file>.js` via `ManifestEmit.writeManifestFile`.
  7. Generate pure, unboxed, FBIP-clean Lean 4 declarations referencing ONLY
     `Shief.Runtime.Types`, `Shief.Runtime.OpBuf`, and `Shief.Collection`
     (ZERO runtime `Lean.*` / `Shief.Compiler.*` references and ZERO `lean_box_uint32`
     in hot loops!).
-/
import Lean
import Shief.Runtime.Types
import Shief.Runtime.OpBuf
import Shief.Collection
import Shief.Compiler.Store
import Shief.Compiler.ViewAst
import Shief.Compiler.ManifestEmit

namespace Shief.Compiler

open Lean Elab Command Term Meta

/-! ### 1. Syntax for `shief_app` -/

declare_syntax_cat shiefActionParam
syntax "(" ")" : shiefActionParam
syntax "(" ident " : " ident ")" : shiefActionParam

declare_syntax_cat shiefAppClause
syntax "signal " ident " : " ident " := " term : shiefAppClause
syntax "memo "   ident " : " ident " := " term : shiefAppClause
syntax "table "  ident " : " ident : shiefAppClause
syntax "action " ident shiefActionParam* " := " term : shiefAppClause
syntax "view " "{" shiefViewNode "}" : shiefAppClause

syntax (name := shiefAppDeclCmd)
  "shief_app " ident &"manifest" ":=" str " where" ppLine withPosition((colGe shiefAppClause)+) : command

/-! ### 2. Signal / Memo Scalar Kinds -/

inductive SignalKind where
  | u32
  | i32
  | u64
  | bool
  | f64
  | str
  deriving BEq, Repr, Inhabited

def SignalKind.parse (stx : Syntax) (tyName : Name) : CommandElabM SignalKind := do
  match tyName.getString! with
  | "UInt32" => return .u32
  | "Int32"  => return .i32
  | "UInt64" => return .u64
  | "Bool"   => return .bool
  | "Float"  => return .f64
  | "String" => return .str
  | other    =>
    throwErrorAt stx s!"Shief: unsupported signal/memo type '{other}' (expected UInt32, Int32, UInt64, Bool, Float, or String)"

def SignalKind.fromExprType? (e : Expr) : Option SignalKind :=
  match e.getAppFn with
  | .const nm _ =>
    match nm with
    | ``UInt32 => some .u32
    | ``Int32  => some .i32
    | ``UInt64 => some .u64
    | ``Bool   => some .bool
    | ``Float  => some .f64
    | ``String => some .str
    | _        => none
  | _ => none

def SignalKind.typeSyntax : SignalKind → Term
  | .u32  => mkIdent `UInt32
  | .i32  => mkIdent `Int32
  | .u64  => mkIdent `UInt64
  | .bool => mkIdent `Bool
  | .f64  => mkIdent `Float
  | .str  => mkIdent `String

def SignalKind.typeExpr : SignalKind → Expr
  | .u32  => mkConst ``UInt32
  | .i32  => mkConst ``Int32
  | .u64  => mkConst ``UInt64
  | .bool => mkConst ``Bool
  | .f64  => mkConst ``Float
  | .str  => mkConst ``String

def SignalKind.defaultSyntax : SignalKind → CommandElabM Term
  | .u32  => `((0 : UInt32))
  | .i32  => `((0 : Int32))
  | .u64  => `((0 : UInt64))
  | .bool => `(false)
  | .f64  => `((0.0 : Float))
  | .str  => `("")

/-! ### 3. Parsed App Declarations & Static DAG Structures -/

structure SignalDecl where
  name     : Name
  kind     : SignalKind
  initExpr : Term
  bitIdx   : Nat
  stx      : Syntax
  deriving Inhabited

structure MemoDecl where
  name     : Name
  kind     : SignalKind
  bodyExpr : Term
  bitIdx   : Nat
  stx      : Syntax
  deriving Inhabited

structure TableDecl where
  name         : Name
  rowTypeIdent : Ident
  schema       : StoreSchema
  stx          : Syntax
  deriving Inhabited

structure ActionParam where
  name    : Name
  tyIdent : Ident
  tyName  : Name
  deriving Inhabited

structure ActionDecl where
  name     : Name
  params   : Array ActionParam
  bodyExpr : Term
  stx      : Syntax
  deriving Inhabited

structure CompiledShellBinding where
  slotOffset : Nat
  kind       : ShellBindingKind
  textKind?  : Option SignalKind   -- populated for `.textSplice`
  trueStrId  : Nat                 -- populated if `textKind? == some .bool`
  falseStrId : Nat
  dirtyMask  : UInt64
  stx        : Syntax
  deriving Inhabited

/-! ### 4. Kahn's Topological Sort (Compile-Time Glitch-Freedom & Cycle Detection) -/

private def kahnTopoSort (nodeNames : Array Name) (deps : Array (Array Nat)) (errStx : Syntax)
    : CommandElabM (Array Nat) := do
  let n := nodeNames.size
  let mut inDeg : Array Nat := Array.replicate n 0
  let mut adj : Array (Array Nat) := Array.replicate n #[]

  for v in [:n] do
    let vDeps := deps[v]!
    for u in vDeps do
      adj := adj.set! u (adj[u]!.push v)
      inDeg := inDeg.set! v (inDeg[v]! + 1)

  let mut queue : Array Nat := #[]
  for i in [:n] do
    if inDeg[i]! == 0 then
      queue := queue.push i

  let mut order : Array Nat := #[]
  let mut head : Nat := 0
  while head < queue.size do
    let u := queue[head]!
    head := head + 1
    order := order.push u
    for v in adj[u]! do
      let d := inDeg[v]! - 1
      inDeg := inDeg.set! v d
      if d == 0 then
        queue := queue.push v

  if order.size < n then
    let mut cyclic : List String := []
    for i in [:n] do
      if inDeg[i]! > 0 then
        cyclic := cyclic ++ [nodeNames[i]!.toString]
    throwErrorAt errStx s!"Shief: cyclic reactive dependency detected involving: {", ".intercalate cyclic}"

  return order

/-! ### 5. Compile-Time Type Inference for Shell Text Splices `{expr}` -/

private def inferSpliceKind
    (signals : Array SignalDecl) (memos : Array MemoDecl) (expr : Term) (stx : Syntax)
    : CommandElabM SignalKind := do
  -- Fast path: direct signal or memo identifier
  if expr.raw.isIdent then
    let id := expr.raw.getId
    if let some s := signals.find? (·.name == id) then return s.kind
    if let some m := memos.find? (·.name == id) then return m.kind
  -- General path: elaborate expression in MetaM with signals & memos as local decls
  liftTermElabM do
    let mut ldecls : Array (Name × (Array Expr → TermElabM Expr)) := #[]
    for s in signals do
      ldecls := ldecls.push (s.name, fun _ => pure s.kind.typeExpr)
    for m in memos do
      ldecls := ldecls.push (m.name, fun _ => pure m.kind.typeExpr)
    withLocalDeclsD ldecls fun _fvars => do
      let e ← elabTerm expr none
      Term.synthesizeSyntheticMVarsNoPostponing
      let ty ← whnf (← inferType e)
      match SignalKind.fromExprType? ty with
      | some k => return k
      | none =>
        throwErrorAt stx s!"Shief: unsupported text splice expression type '{← ppExpr ty}' (expected UInt32, Int32, UInt64, Bool, Float, or String)"

/-! ### 6. Codegen Helpers (100% Pure Unboxed Runtime — Zero Lean/Compiler References) -/

private def mkNumLitU32 (n : Nat) : CommandElabM Term := do
  let lit : TSyntax `num := Syntax.mkNumLit (toString n)
  `(($lit : UInt32))

private def mkNumLitU64 (n : UInt64) : CommandElabM Term := do
  let lit : TSyntax `num := Syntax.mkNumLit (toString n.toNat)
  `(($lit : UInt64))

private def mkNumLitU16 (n : Nat) : CommandElabM Term := do
  let lit : TSyntax `num := Syntax.mkNumLit (toString n)
  `(($lit : UInt16))

private def mkStrIdTerm (n : Nat) : CommandElabM Term := do
  let lit ← mkNumLitU16 n
  `(Shief.Runtime.StrId.mk $lit)

private def mkTmplIdTerm (n : Nat) : CommandElabM Term := do
  let lit ← mkNumLitU16 n
  `(Shief.Runtime.TemplateId.mk $lit)

/-- Wraps `body` in `let <sig> := rt.sig_<sig>; ...; let <memo> := rt.memo_<memo>; ...`. -/
private def wrapReactiveLocals
    (rtIdent : Ident) (signals : Array SignalDecl) (memos : Array MemoDecl)
    (body : Term) : CommandElabM Term := do
  let mut cur := body
  for m in memos.reverse do
    let mId := mkIdent m.name
    let fieldId := mkIdent (Name.mkSimple ("memo_" ++ m.name.toString))
    cur ← `(let $mId := ($rtIdent).$fieldId; $cur)
  for s in signals.reverse do
    let sId := mkIdent s.name
    let fieldId := mkIdent (Name.mkSimple ("sig_" ++ s.name.toString))
    cur ← `(let $sId := ($rtIdent).$fieldId; $cur)
  return cur

/-- Generates the `OpBuf.*` statement for a single `CompiledShellBinding`. -/
private def emitShellBindingStmt
    (rtIdent : Ident) (signals : Array SignalDecl) (memos : Array MemoDecl)
    (b : CompiledShellBinding) : CommandElabM (TSyntax `Lean.Parser.Term.doSeqItem) := do
  let offLit ← mkNumLitU32 b.slotOffset
  let nodeExpr ← `(Shief.Runtime.NodeId.mk (($rtIdent).baseNode.raw + $offLit))
  let opTerm : Term ← match b.kind with
    | .textSplice expr =>
      let valExpr ← wrapReactiveLocals rtIdent signals memos expr
      match b.textKind?.getD .str with
      | .u32  => `(Shief.Runtime.OpBuf.setTextU32 $nodeExpr ($valExpr))
      | .i32  => `(Shief.Runtime.OpBuf.setTextI32 $nodeExpr ($valExpr))
      | .u64  => `(Shief.Runtime.OpBuf.setTextU32 $nodeExpr ($valExpr).toUInt32)
      | .f64  => `(Shief.Runtime.OpBuf.setTextF64 $nodeExpr ($valExpr))
      | .str  => `(Shief.Runtime.OpBuf.setTextStr $nodeExpr ($valExpr))
      | .bool =>
        let tId ← mkStrIdTerm b.trueStrId
        let fId ← mkStrIdTerm b.falseStrId
        `(Shief.Runtime.OpBuf.setTextStatic $nodeExpr (if ($valExpr) then $tId else $fId))
    | .showHidden cond hiddenStrId =>
      let condExpr ← wrapReactiveLocals rtIdent signals memos cond
      let hId ← mkStrIdTerm hiddenStrId
      `(Shief.Runtime.OpBuf.setPropBool $nodeExpr $hId (!($condExpr)))
    | .toggleClass clsStrId cond =>
      let condExpr ← wrapReactiveLocals rtIdent signals memos cond
      let cId ← mkStrIdTerm clsStrId
      `(Shief.Runtime.OpBuf.toggleClass $nodeExpr $cId ($condExpr))
    | .dynClassIf cond trueStrId falseStrId =>
      let condExpr ← wrapReactiveLocals rtIdent signals memos cond
      let tId ← mkStrIdTerm trueStrId
      let fId ← mkStrIdTerm falseStrId
      `(Shief.Runtime.OpBuf.setClassStatic $nodeExpr (if ($condExpr) then $tId else $fId))
    | .dynClassStr expr classAttrStrId =>
      let valExpr ← wrapReactiveLocals rtIdent signals memos expr
      let aId ← mkStrIdTerm classAttrStrId
      `(Shief.Runtime.OpBuf.setAttrDyn $nodeExpr $aId ($valExpr))
    | .propValue expr =>
      let valExpr ← wrapReactiveLocals rtIdent signals memos expr
      `(Shief.Runtime.OpBuf.setInputValue $nodeExpr ($valExpr))
    | .propBool propStrId expr =>
      let valExpr ← wrapReactiveLocals rtIdent signals memos expr
      let pId ← mkStrIdTerm propStrId
      `(Shief.Runtime.OpBuf.setPropBool $nodeExpr $pId ($valExpr))
    | .dynAttr attrStrId expr =>
      let valExpr ← wrapReactiveLocals rtIdent signals memos expr
      let aId ← mkStrIdTerm attrStrId
      `(Shief.Runtime.OpBuf.setAttrDyn $nodeExpr $aId ($valExpr))
  `(Lean.Parser.Term.doSeqItem| $opTerm:term)

/-- Emits `OpBuf.mountBatchPush*` statements for all deduplicated `batchFields` of a row. -/
private def emitBatchRowPushStmts
    (slotIdent : Ident) (rowIdent : Ident) (batchFields : Array StoreField)
    : CommandElabM (Array (TSyntax `Lean.Parser.Term.doSeqItem)) := do
  let mut stmts : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
  stmts := stmts.push (← `(Lean.Parser.Term.doSeqItem| Shief.Runtime.OpBuf.mountBatchPushU32 $slotIdent))
  for bf in batchFields do
    let fId := mkIdent bf.name
    let fieldExpr ← `(($rowIdent).$fId)
    match bf.kind with
    | .u32 =>
      stmts := stmts.push (← `(Lean.Parser.Term.doSeqItem| Shief.Runtime.OpBuf.mountBatchPushU32 $fieldExpr))
    | .u64 =>
      stmts := stmts.push (← `(Lean.Parser.Term.doSeqItem| Shief.Runtime.OpBuf.mountBatchPushU32 ($fieldExpr).toUInt32))
      stmts := stmts.push (← `(Lean.Parser.Term.doSeqItem| Shief.Runtime.OpBuf.mountBatchPushU32 (($fieldExpr) >>> 32).toUInt32))
    | .bool =>
      stmts := stmts.push (← `(Lean.Parser.Term.doSeqItem| Shief.Runtime.OpBuf.mountBatchPushBool $fieldExpr))
    | .f64 =>
      stmts := stmts.push (← `(Lean.Parser.Term.doSeqItem| Shief.Runtime.OpBuf.mountBatchPushF64 $fieldExpr))
    | .str =>
      stmts := stmts.push (← `(Lean.Parser.Term.doSeqItem| Shief.Runtime.OpBuf.mountBatchPushStr $fieldExpr))
  return stmts

/-- Emits DOM update statements for a row field mutation (`set_<f>`, `modify_<f>`, `updateEvery_<f>`, `toggle_<f>`). -/
private def emitRowFieldDomStmts
    (rowBaseIdent : Ident) (valIdent : Ident) (bindings : Array RowFieldBinding)
    : CommandElabM (Array (TSyntax `Lean.Parser.Term.doSeqItem)) := do
  let mut stmts : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
  for b in bindings do
    let offLit ← mkNumLitU32 b.slotOffset
    let nodeExpr ← `(Shief.Runtime.NodeId.mk ($rowBaseIdent + $offLit))
    let stmt ← match b.kind with
      | .textU32 =>
        `(Lean.Parser.Term.doSeqItem| Shief.Runtime.OpBuf.setTextU32 $nodeExpr $valIdent)
      | .textU64 =>
        `(Lean.Parser.Term.doSeqItem| Shief.Runtime.OpBuf.setTextU32 $nodeExpr ($valIdent).toUInt32)
      | .textF64 =>
        `(Lean.Parser.Term.doSeqItem| Shief.Runtime.OpBuf.setTextF64 $nodeExpr $valIdent)
      | .textStr =>
        `(Lean.Parser.Term.doSeqItem| Shief.Runtime.OpBuf.setTextStr $nodeExpr $valIdent)
      | .textBool tId fId =>
        let tS ← mkStrIdTerm tId
        let fS ← mkStrIdTerm fId
        `(Lean.Parser.Term.doSeqItem| Shief.Runtime.OpBuf.setTextStatic $nodeExpr (if $valIdent then $tS else $fS))
      | .toggleClass cId =>
        let cS ← mkStrIdTerm cId
        `(Lean.Parser.Term.doSeqItem| Shief.Runtime.OpBuf.toggleClass $nodeExpr $cS $valIdent)
      | .propBool pId =>
        let pS ← mkStrIdTerm pId
        `(Lean.Parser.Term.doSeqItem| Shief.Runtime.OpBuf.setPropBool $nodeExpr $pS $valIdent)
      | .propValue =>
        `(Lean.Parser.Term.doSeqItem| Shief.Runtime.OpBuf.setInputValue $nodeExpr $valIdent)
      | .dynAttr aId =>
        let aS ← mkStrIdTerm aId
        `(Lean.Parser.Term.doSeqItem| Shief.Runtime.OpBuf.setAttrDyn $nodeExpr $aS $valIdent)
    stmts := stmts.push stmt
  return stmts

/-- Helper: extracts the action head name and count of explicit arguments in an event handler term. -/
private def splitHandlerApp (t : Term) : Option (Name × Nat) :=
  match t.raw with
  | .ident _ _ val _ => some (val, 0)
  | _ =>
    match t with
    | `($fn:ident $args*) => some (fn.getId, args.size)
    | _ => none

/-- Helper: reconstructs `<AppName>.State` from upfront-destructured `st_*` variables with overrides. -/
private def mkStateReconstruct (stateFieldNames : Array Name) (overrides : Array (Name × Term))
    : CommandElabM Term := do
  let mut vals : Array Term := #[]
  for fn in stateFieldNames do
    match overrides.find? (fun p => p.1 == fn) with
    | some (_, v) => vals := vals.push v
    | none        => vals := vals.push (mkIdent (Name.mkSimple ("st_" ++ fn.toString)))
  `(⟨$[$vals],*⟩)

/-- Helper: emits per-field reactive mutators (`set_<f>`, `toggle_<f>`, `updateEvery_<f>`, `modify_<f>`) for one table. -/
private def emitTableFieldOps
    (appNsName : Name) (actionMIdent : Ident) (stateFieldNames : Array Name)
    (t : TableDecl) (fl : CompiledForLoop) : CommandElabM Unit := do
  let q (sub : Name) : Ident := mkIdent (appNsName ++ sub)
  let statePatVars : Array Term := stateFieldNames.map (fun n => mkIdent (Name.mkSimple ("st_" ++ n.toString)))
  let tblFieldName := Name.mkSimple ("tbl_" ++ t.name.toString)
  let tblVarIdent := mkIdent (Name.mkSimple ("st_" ++ tblFieldName.toString))
  let colPatVars : Array Term := t.schema.fields.map (fun f => mkIdent (Name.mkSimple ("c_" ++ f.name.toString)))
  let mkColsReconstruct (fieldName : Name) (newCol : Term) : CommandElabM Term := do
    let mut vals : Array Term := #[]
    for f in t.schema.fields do
      if f.name == fieldName then vals := vals.push newCol
      else vals := vals.push (mkIdent (Name.mkSimple ("c_" ++ f.name.toString)))
    `(⟨$[$vals],*⟩)

  for sf in t.schema.fields do
    let fTy := sf.kind.typeSyntax
    let fBindings := fl.fieldBindings.filter (fun b => b.fieldName == sf.name)
    let rBaseId := mkIdent `rowBase
    let valId := mkIdent `val
    let domStmts ← emitRowFieldDomStmts rBaseId valId fBindings
    let emitDomIdent := q (Name.mkSimple ("_emitDom_" ++ t.name.toString ++ "_" ++ sf.name.toString))

    elabCommand (← `(command|
      @[inline] private def $emitDomIdent:ident ($rBaseId:ident : UInt32) ($valId:ident : $fTy) : BaseIO Unit := do
        $[$domStmts]*
        pure ()
    ))

    let colVar := mkIdent (Name.mkSimple ("c_" ++ sf.name.toString))
    let colUpdateExpr : Term ← match sf.kind with
      | .u32  => `(($colVar).uset slot.raw $valId)
      | .u64  => `(($colVar).uset slot.raw $valId)
      | .bool => `(($colVar).uset slot.raw (if $valId then (1 : UInt32) else (0 : UInt32)))
      | .f64  => `(if h : slot.raw.toNat < ($colVar).size then ($colVar).set slot.raw.toNat $valId h else $colVar)
      | .str  => `(if h : slot.raw.toNat < ($colVar).size then ($colVar).set slot.raw.toNat $valId h else $colVar)

    let newColsSet ← mkColsReconstruct sf.name colUpdateExpr
    let setTblExpr ← `(⟨parentNode, len, rowKeys, rowDomBase, order, slotToVisual, freeSlots, $newColsSet, isContiguousRange, prevSelectedSlot, currSelectedSlot, rangeBaseNode⟩)
    let setStateExpr ← mkStateReconstruct stateFieldNames #[(tblFieldName, setTblExpr)]

    let setFIdent := q (t.name ++ Name.mkSimple ("set_" ++ sf.name.toString))
    elabCommand (← `(command|
      def $setFIdent:ident (slot : Shief.Runtime.SlotId) ($valId:ident : $fTy) : $actionMIdent Unit := fun rt => do
        let ⟨$[$statePatVars],*⟩ := rt
        let ⟨parentNode, len, rowKeys, rowDomBase, order, slotToVisual, freeSlots, cols,
             isContiguousRange, prevSelectedSlot, currSelectedSlot, rangeBaseNode⟩ := $tblVarIdent
        if slot.raw < slotToVisual.size && slotToVisual.uget slot.raw != Shief.Runtime.INVALID_ID then
          let ⟨$[$colPatVars],*⟩ := cols
          ($emitDomIdent (rowDomBase.uget slot.raw) $valId)
          return ((), $setStateExpr)
        else
          let $tblVarIdent := ⟨parentNode, len, rowKeys, rowDomBase, order, slotToVisual, freeSlots, cols,
                               isContiguousRange, prevSelectedSlot, currSelectedSlot, rangeBaseNode⟩
          return ((), ⟨$[$statePatVars],*⟩)
    ))

    if sf.kind == .bool then
      let toggleIdent := q (t.name ++ Name.mkSimple ("toggle_" ++ sf.name.toString))
      let togNewCols ← mkColsReconstruct sf.name (← `(($colVar).uset slot.raw (if newVal then (1 : UInt32) else (0 : UInt32))))
      let togTblExpr ← `(⟨parentNode, len, rowKeys, rowDomBase, order, slotToVisual, freeSlots, $togNewCols, isContiguousRange, prevSelectedSlot, currSelectedSlot, rangeBaseNode⟩)
      let togStateExpr ← mkStateReconstruct stateFieldNames #[(tblFieldName, togTblExpr)]
      elabCommand (← `(command|
        def $toggleIdent:ident (slot : Shief.Runtime.SlotId) : $actionMIdent Unit := fun rt => do
          let ⟨$[$statePatVars],*⟩ := rt
          let ⟨parentNode, len, rowKeys, rowDomBase, order, slotToVisual, freeSlots, cols,
               isContiguousRange, prevSelectedSlot, currSelectedSlot, rangeBaseNode⟩ := $tblVarIdent
          if slot.raw < slotToVisual.size && slotToVisual.uget slot.raw != Shief.Runtime.INVALID_ID then
            let ⟨$[$colPatVars],*⟩ := cols
            let newVal : Bool := (($colVar).uget slot.raw) == 0
            ($emitDomIdent (rowDomBase.uget slot.raw) newVal)
            return ((), $togStateExpr)
          else
            let $tblVarIdent := ⟨parentNode, len, rowKeys, rowDomBase, order, slotToVisual, freeSlots, cols,
                                 isContiguousRange, prevSelectedSlot, currSelectedSlot, rangeBaseNode⟩
            return ((), ⟨$[$statePatVars],*⟩)
      ))

    let updLoopIdent := q (Name.mkSimple ("_updEveryLoop_" ++ t.name.toString ++ "_" ++ sf.name.toString))
    let colTy ← sf.kind.colTypeSyntax
    match sf.kind with
    | .str =>
      elabCommand (← `(command|
        @[specialize fn]
        private partial def $updLoopIdent:ident (fn : String → String)
            (vis step len : UInt32)
            (ord rowDomBase : @& Shief.Runtime.UInt32Array)
            (col : Array String) : BaseIO (Array String) := do
          if vis < len then
            let sl := ord.uget vis
            let idx := sl.toNat
            let col' ←
              if h : idx < col.size then
                let oldVal := col[idx]
                let col1 := col.set idx "" h
                let newVal := fn oldVal
                ($emitDomIdent (rowDomBase.uget sl) newVal)
                pure (col1.set idx newVal (by simpa [col1] using h))
              else
                pure col
            ($updLoopIdent fn (vis + step) step len ord rowDomBase col')
          else
            return col
      ))
    | .u32 =>
      elabCommand (← `(command|
        @[specialize fn]
        private partial def $updLoopIdent:ident (fn : UInt32 → UInt32)
            (vis step len : UInt32)
            (ord rowDomBase : @& Shief.Runtime.UInt32Array)
            (col : Shief.Runtime.UInt32Array) : BaseIO Shief.Runtime.UInt32Array := do
          if vis < len then
            let sl := ord.uget vis
            let newVal := fn (col.uget sl)
            ($emitDomIdent (rowDomBase.uget sl) newVal)
            ($updLoopIdent fn (vis + step) step len ord rowDomBase (col.uset sl newVal))
          else
            return col
      ))
    | .u64 =>
      elabCommand (← `(command|
        @[specialize fn]
        private partial def $updLoopIdent:ident (fn : UInt64 → UInt64)
            (vis step len : UInt32)
            (ord rowDomBase : @& Shief.Runtime.UInt32Array)
            (col : Shief.Runtime.UInt64Array) : BaseIO Shief.Runtime.UInt64Array := do
          if vis < len then
            let sl := ord.uget vis
            let newVal := fn (col.uget sl)
            ($emitDomIdent (rowDomBase.uget sl) newVal)
            ($updLoopIdent fn (vis + step) step len ord rowDomBase (col.uset sl newVal))
          else
            return col
      ))
    | .bool =>
      elabCommand (← `(command|
        @[specialize fn]
        private partial def $updLoopIdent:ident (fn : Bool → Bool)
            (vis step len : UInt32)
            (ord rowDomBase : @& Shief.Runtime.UInt32Array)
            (col : Shief.Runtime.UInt32Array) : BaseIO Shief.Runtime.UInt32Array := do
          if vis < len then
            let sl := ord.uget vis
            let newVal := fn ((col.uget sl) != 0)
            ($emitDomIdent (rowDomBase.uget sl) newVal)
            ($updLoopIdent fn (vis + step) step len ord rowDomBase (col.uset sl (if newVal then (1 : UInt32) else (0 : UInt32))))
          else
            return col
      ))
    | .f64 =>
      elabCommand (← `(command|
        @[specialize fn]
        private partial def $updLoopIdent:ident (fn : Float → Float)
            (vis step len : UInt32)
            (ord rowDomBase : @& Shief.Runtime.UInt32Array)
            (col : FloatArray) : BaseIO FloatArray := do
          if vis < len then
            let sl := ord.uget vis
            let idx := sl.toNat
            let col' ←
              if h : idx < col.size then
                let newVal := fn (col.get idx h)
                ($emitDomIdent (rowDomBase.uget sl) newVal)
                pure (col.set idx newVal h)
              else
                pure col
            ($updLoopIdent fn (vis + step) step len ord rowDomBase col')
          else
            return col
      ))

    let updEveryIdent := q (t.name ++ Name.mkSimple ("updateEvery_" ++ sf.name.toString))
    let col'Id := mkIdent `col'
    let updNewCols ← mkColsReconstruct sf.name col'Id
    let updTblExpr ← `(⟨parentNode, len, rowKeys, rowDomBase, order, slotToVisual, freeSlots, $updNewCols, isContiguousRange, prevSelectedSlot, currSelectedSlot, rangeBaseNode⟩)
    let updStateExpr ← mkStateReconstruct stateFieldNames #[(tblFieldName, updTblExpr)]
    elabCommand (← `(command|
      @[inline] def $updEveryIdent:ident (step : UInt32) (fn : $fTy → $fTy) : $actionMIdent Unit := fun rt => do
        let ⟨$[$statePatVars],*⟩ := rt
        let ⟨parentNode, len, rowKeys, rowDomBase, order, slotToVisual, freeSlots, cols,
             isContiguousRange, prevSelectedSlot, currSelectedSlot, rangeBaseNode⟩ := $tblVarIdent
        if step == 0 || len == 0 then
          let $tblVarIdent := ⟨parentNode, len, rowKeys, rowDomBase, order, slotToVisual, freeSlots, cols,
                               isContiguousRange, prevSelectedSlot, currSelectedSlot, rangeBaseNode⟩
          return ((), ⟨$[$statePatVars],*⟩)
        let ⟨$[$colPatVars],*⟩ := cols
        let $col'Id : $colTy ← ($updLoopIdent fn 0 step len order rowDomBase $colVar)
        return ((), $updStateExpr)
    ))

    let modFIdent := q (t.name ++ Name.mkSimple ("modify_" ++ sf.name.toString))
    let modSingleBody : Term ← match sf.kind with
      | .str =>
        `(do
          let idx := slot.raw.toNat
          if h : idx < ($colVar).size then
            let oldVal := ($colVar)[idx]
            let col1 := ($colVar).set idx "" h
            let newVal := fn oldVal
            ($emitDomIdent (rowDomBase.uget slot.raw) newVal)
            pure (col1.set idx newVal (by simpa [col1] using h))
          else pure $colVar)
      | .u32 =>
        `(do
          let newVal := fn (($colVar).uget slot.raw)
          ($emitDomIdent (rowDomBase.uget slot.raw) newVal)
          pure (($colVar).uset slot.raw newVal))
      | .u64 =>
        `(do
          let newVal := fn (($colVar).uget slot.raw)
          ($emitDomIdent (rowDomBase.uget slot.raw) newVal)
          pure (($colVar).uset slot.raw newVal))
      | .bool =>
        `(do
          let newVal := fn ((($colVar).uget slot.raw) != 0)
          ($emitDomIdent (rowDomBase.uget slot.raw) newVal)
          pure (($colVar).uset slot.raw (if newVal then (1 : UInt32) else (0 : UInt32))))
      | .f64 =>
        `(do
          let idx := slot.raw.toNat
          if h : idx < ($colVar).size then
            let newVal := fn (($colVar).get idx h)
            ($emitDomIdent (rowDomBase.uget slot.raw) newVal)
            pure (($colVar).set idx newVal h)
          else pure $colVar)
    elabCommand (← `(command|
      @[inline] def $modFIdent:ident (slot : Shief.Runtime.SlotId) (fn : $fTy → $fTy) : $actionMIdent Unit := fun rt => do
        let ⟨$[$statePatVars],*⟩ := rt
        let ⟨parentNode, len, rowKeys, rowDomBase, order, slotToVisual, freeSlots, cols,
             isContiguousRange, prevSelectedSlot, currSelectedSlot, rangeBaseNode⟩ := $tblVarIdent
        if slot.raw < slotToVisual.size && slotToVisual.uget slot.raw != Shief.Runtime.INVALID_ID then
          let ⟨$[$colPatVars],*⟩ := cols
          let $col'Id ← ($modSingleBody)
          return ((), $updStateExpr)
        else
          let $tblVarIdent := ⟨parentNode, len, rowKeys, rowDomBase, order, slotToVisual, freeSlots, cols,
                               isContiguousRange, prevSelectedSlot, currSelectedSlot, rangeBaseNode⟩
          return ((), ⟨$[$statePatVars],*⟩)
    ))

/-- Helper: emits structural table operations (`clear`, `push`, `replaceAll*`, `appendBatch*`,
    `swapVisual`, `removeSlot`, `selectSlot`) for one table. -/
private def emitTableStructuralOps
    (appNsName : Name) (actionMIdent : Ident) (stateFieldNames : Array Name)
    (shellStride : Nat) (singleTable : Bool) (t : TableDecl) (fl : CompiledForLoop)
    (selBitVal : UInt64) : CommandElabM Unit := do
  let q (sub : Name) : Ident := mkIdent (appNsName ++ sub)
  let statePatVars : Array Term := stateFieldNames.map (fun n => mkIdent (Name.mkSimple ("st_" ++ n.toString)))
  let stBaseNodeId := mkIdent `st_baseNode
  let stNextNodeId := mkIdent `st_nextNodeId
  let stDirtyMaskId := mkIdent `st_dirtyMask
  let tblFieldName := Name.mkSimple ("tbl_" ++ t.name.toString)
  let tblVarIdent := mkIdent (Name.mkSimple ("st_" ++ tblFieldName.toString))
  let rowTy := t.rowTypeIdent
  let colsTy := mkIdent (t.rowTypeIdent.getId ++ `Columns)
  let colsPushFn := mkIdent (t.rowTypeIdent.getId ++ `Columns ++ `push)
  let colsClearFn := mkIdent (t.rowTypeIdent.getId ++ `Columns ++ `clear)

  let tmplIdTerm ← mkTmplIdTerm fl.tmpl.id
  let rowStride := fl.tmpl.stride
  let rowStrideU32 ← mkNumLitU32 rowStride
  let flagsAndStrideVal : Nat := (1 <<< 16) ||| rowStride
  let flagsAndStrideLit ← mkNumLitU32 flagsAndStrideVal
  let wordsPerRowVal : Nat := 1 + fl.batchFields.foldl (fun acc bf => acc + bf.kind.u32Words) 0
  let wordsPerRowLit ← mkNumLitU32 wordsPerRowVal

  let rowIdent := mkIdent `row
  let slotIdent := mkIdent `slot
  let rowKeyExpr : Term ←
    match t.schema.fields.find? (fun f => f.kind == .u32) with
    | some kf =>
      let kfId := mkIdent kf.name
      `(($rowIdent).$kfId)
    | none => `($slotIdent)

  let batchPushStmts ← emitBatchRowPushStmts slotIdent rowIdent fl.batchFields

  let freeLoopIdent := q (Name.mkSimple ("_freeNodesLoop_" ++ t.name.toString))
  elabCommand (← `(command|
    private partial def $freeLoopIdent:ident
        (domBase ord : @& Shief.Runtime.UInt32Array) (k curLen : UInt32) : BaseIO Unit := do
      if k < curLen then
        let sl := ord.uget k
        Shief.Runtime.OpBuf.freeNodes ⟨domBase.uget sl⟩ $rowStrideU32
        ($freeLoopIdent domBase ord (k + 1) curLen)
  ))

  let seedResIdent := q (Name.mkSimple ("_MakeRowsSeedRes_" ++ t.name.toString))
  elabCommand (← `(command|
    private structure $seedResIdent:ident (α : Type) where
      keys    : Shief.Runtime.UInt32Array
      domBase : Shief.Runtime.UInt32Array
      ord     : Shief.Runtime.UInt32Array
      s2v     : Shief.Runtime.UInt32Array
      cols    : $colsTy
      baseOff : UInt32
      visIdx  : UInt32
      seed    : α
    deriving Inhabited
  ))

  let seedLoopIdent := q (Name.mkSimple ("_makeRowsSeedLoop_" ++ t.name.toString))
  elabCommand (← `(command|
    @[specialize step]
    private partial def $seedLoopIdent:ident {α : Type} [Inhabited α]
        (step : α → UInt32 → α × $rowTy)
        (i count baseOff visIdx : UInt32) (seed : α)
        (keys domBase ord s2v : Shief.Runtime.UInt32Array)
        (cols : $colsTy)
        : BaseIO ($seedResIdent α) := do
      if i < count then
        let (seed', $rowIdent) := step seed i
        let $slotIdent : UInt32 := keys.size
        let keys'    := keys.push $rowKeyExpr
        let domBase' := domBase.push baseOff
        let ord'     := ord.push $slotIdent
        let s2v'     := s2v.push visIdx
        $[$batchPushStmts]*
        let cols'    := $colsPushFn cols $rowIdent
        ($seedLoopIdent step (i + 1) count (baseOff + $rowStrideU32) (visIdx + 1) seed'
          keys' domBase' ord' s2v' cols')
      else
        return ⟨keys, domBase, ord, s2v, cols, baseOff, visIdx, seed⟩
  ))

  let plainResIdent := q (Name.mkSimple ("_MakeRowsRes_" ++ t.name.toString))
  elabCommand (← `(command|
    private structure $plainResIdent:ident where
      keys    : Shief.Runtime.UInt32Array
      domBase : Shief.Runtime.UInt32Array
      ord     : Shief.Runtime.UInt32Array
      s2v     : Shief.Runtime.UInt32Array
      cols    : $colsTy
      baseOff : UInt32
      visIdx  : UInt32
    deriving Inhabited
  ))

  let plainLoopIdent := q (Name.mkSimple ("_makeRowsLoop_" ++ t.name.toString))
  elabCommand (← `(command|
    @[specialize gen]
    private partial def $plainLoopIdent:ident
        (gen : UInt32 → $rowTy)
        (i count baseOff visIdx : UInt32)
        (keys domBase ord s2v : Shief.Runtime.UInt32Array)
        (cols : $colsTy)
        : BaseIO $plainResIdent := do
      if i < count then
        let $rowIdent := gen i
        let $slotIdent : UInt32 := keys.size
        let keys'    := keys.push $rowKeyExpr
        let domBase' := domBase.push baseOff
        let ord'     := ord.push $slotIdent
        let s2v'     := s2v.push visIdx
        $[$batchPushStmts]*
        let cols'    := $colsPushFn cols $rowIdent
        ($plainLoopIdent gen (i + 1) count (baseOff + $rowStrideU32) (visIdx + 1)
          keys' domBase' ord' s2v' cols')
      else
        return ⟨keys, domBase, ord, s2v, cols, baseOff, visIdx⟩
  ))

  let selBitLit ← mkNumLitU64 selBitVal
  let clearIdent := q (t.name ++ `clear)
  let nextNid'Id := mkIdent `nextNid'
  let clearTblExpr ← `(⟨parentNode, 0, rowKeys.clear, rowDomBase.clear, order.clear, slotToVisual.clear, freeSlots.clear, $colsClearFn cols, true, Shief.Runtime.SlotId.none, Shief.Runtime.SlotId.none, $nextNid'Id⟩)
  let clearStateExpr ← mkStateReconstruct stateFieldNames #[(tblFieldName, clearTblExpr), (`nextNodeId, nextNid'Id)]
  let resetNextNodeExpr ←
    if singleTable then `(($stBaseNodeId).raw + $(← mkNumLitU32 shellStride))
    else `(if isContiguousRange && rangeBaseNode + len * $rowStrideU32 == $stNextNodeId then rangeBaseNode else $stNextNodeId)
  elabCommand (← `(command|
    def $clearIdent:ident : $actionMIdent Unit := fun rt => do
      let ⟨$[$statePatVars],*⟩ := rt
      let ⟨parentNode, len, rowKeys, rowDomBase, order, slotToVisual, freeSlots, cols,
           isContiguousRange, prevSelectedSlot, currSelectedSlot, rangeBaseNode⟩ := $tblVarIdent
      if len == 0 then
        let $tblVarIdent := ⟨parentNode, len, rowKeys, rowDomBase, order, slotToVisual, freeSlots, cols,
                             isContiguousRange, prevSelectedSlot, currSelectedSlot, rangeBaseNode⟩
        return ((), ⟨$[$statePatVars],*⟩)
      let $nextNid'Id := $resetNextNodeExpr
      if isContiguousRange then
        let freeCnt := if $stNextNodeId >= rangeBaseNode then $stNextNodeId - rangeBaseNode else 0
        Shief.Runtime.OpBuf.clearChildren parentNode ⟨rangeBaseNode⟩ freeCnt
      else
        Shief.Runtime.OpBuf.clearChildren parentNode ⟨0⟩ 0
        ($freeLoopIdent rowDomBase order 0 len)
      return ((), $clearStateExpr)
  ))

  let pushIdent := q (t.name ++ `push)
  let pushTblExpr ← `(⟨parentNode, len + 1, rowKeys.push $rowKeyExpr, rowDomBase.push baseOff, order.push $slotIdent, slotToVisual.push len, freeSlots, $colsPushFn cols $rowIdent, contig', prevSelectedSlot, currSelectedSlot, rBase'⟩)
  let pushStateExpr ← mkStateReconstruct stateFieldNames #[(tblFieldName, pushTblExpr), (`nextNodeId, ← `(baseOff + $rowStrideU32))]
  elabCommand (← `(command|
    def $pushIdent:ident ($rowIdent:ident : $rowTy) : $actionMIdent Unit := fun rt => do
      let ⟨$[$statePatVars],*⟩ := rt
      let ⟨parentNode, len, rowKeys, rowDomBase, order, slotToVisual, freeSlots, cols,
           isContiguousRange, prevSelectedSlot, currSelectedSlot, rangeBaseNode⟩ := $tblVarIdent
      let baseOff := $stNextNodeId
      let rBase' := if len == 0 then baseOff else rangeBaseNode
      let contig' := if len == 0 then true else isContiguousRange
      let $slotIdent : UInt32 := rowKeys.size
      Shief.Runtime.OpBuf.mountListBatchHead $tmplIdTerm parentNode Shief.Runtime.NodeId.none 1 $flagsAndStrideLit ⟨baseOff⟩ $wordsPerRowLit
      $[$batchPushStmts]*
      Shief.Runtime.OpBuf.mountListBatchEnd
      return ((), $pushStateExpr)
  ))

  let execSeedIdent := q (Name.mkSimple ("_execBatchSeed_" ++ t.name.toString))
  let seedTblExpr ← `(⟨parentNode, res.visIdx, res.keys, res.domBase, res.ord, res.s2v, freeS, res.cols, contig, prevSel, currSel, rBase⟩)
  let seedStateExpr ← mkStateReconstruct stateFieldNames #[(tblFieldName, seedTblExpr), (`nextNodeId, ← `(res.baseOff))]
  elabCommand (← `(command|
    @[specialize step]
    private def $execSeedIdent:ident {α : Type} [Inhabited α]
        (count : UInt32) (replace : Bool) (initSeed : α)
        (step : α → UInt32 → α × $rowTy) : $actionMIdent α := fun rt => do
      let ⟨$[$statePatVars],*⟩ := rt
      let ⟨parentNode, len, rowKeys, rowDomBase, order, slotToVisual, freeSlots, cols,
           isContiguousRange, prevSelectedSlot, currSelectedSlot, rangeBaseNode⟩ := $tblVarIdent
      let mut curLen  := len
      let mut keys    := rowKeys
      let mut domBase := rowDomBase
      let mut ord     := order
      let mut s2v     := slotToVisual
      let mut freeS   := freeSlots
      let mut curCols := cols
      let mut contig  := isContiguousRange
      let mut prevSel := prevSelectedSlot
      let mut currSel := currSelectedSlot
      let mut nextNid := $stNextNodeId
      let mut rBase   := rangeBaseNode
      if replace && curLen > 0 then
        let reclaimed := $resetNextNodeExpr
        if contig then
          let freeCnt := if nextNid >= rBase then nextNid - rBase else 0
          Shief.Runtime.OpBuf.clearChildren parentNode ⟨rBase⟩ freeCnt
        else
          Shief.Runtime.OpBuf.clearChildren parentNode ⟨0⟩ 0
          ($freeLoopIdent domBase ord 0 curLen)
        curLen  := 0
        keys    := keys.clear
        domBase := domBase.clear
        ord     := ord.clear
        s2v     := s2v.clear
        freeS   := freeS.clear
        curCols := $colsClearFn curCols
        contig  := true
        prevSel := Shief.Runtime.SlotId.none
        currSel := Shief.Runtime.SlotId.none
        nextNid := reclaimed
        rBase   := reclaimed
      if curLen == 0 then
        rBase := nextNid
        contig := true
      let firstBase : Shief.Runtime.NodeId := ⟨nextNid⟩
      Shief.Runtime.OpBuf.mountListBatchHead $tmplIdTerm parentNode Shief.Runtime.NodeId.none count $flagsAndStrideLit firstBase $wordsPerRowLit
      let res ← ($seedLoopIdent step 0 count firstBase.raw curLen initSeed keys domBase ord s2v curCols)
      Shief.Runtime.OpBuf.mountListBatchEnd
      return (res.seed, $seedStateExpr)
  ))

  let replaceSeedIdent := q (t.name ++ `replaceAllSeed)
  let appendSeedIdent  := q (t.name ++ `appendBatchSeed)
  elabCommand (← `(command|
    @[inline] def $replaceSeedIdent:ident {α : Type} [Inhabited α] (count : UInt32) (initSeed : α)
        (step : α → UInt32 → α × $rowTy) : $actionMIdent α :=
      $execSeedIdent count true initSeed step
  ))
  elabCommand (← `(command|
    @[inline] def $appendSeedIdent:ident {α : Type} [Inhabited α] (count : UInt32) (initSeed : α)
        (step : α → UInt32 → α × $rowTy) : $actionMIdent α :=
      $execSeedIdent count false initSeed step
  ))

  let execPlainIdent := q (Name.mkSimple ("_execBatchPlain_" ++ t.name.toString))
  elabCommand (← `(command|
    @[specialize gen]
    private def $execPlainIdent:ident
        (count : UInt32) (replace : Bool)
        (gen : UInt32 → $rowTy) : $actionMIdent Unit := fun rt => do
      let ⟨$[$statePatVars],*⟩ := rt
      let ⟨parentNode, len, rowKeys, rowDomBase, order, slotToVisual, freeSlots, cols,
           isContiguousRange, prevSelectedSlot, currSelectedSlot, rangeBaseNode⟩ := $tblVarIdent
      let mut curLen  := len
      let mut keys    := rowKeys
      let mut domBase := rowDomBase
      let mut ord     := order
      let mut s2v     := slotToVisual
      let mut freeS   := freeSlots
      let mut curCols := cols
      let mut contig  := isContiguousRange
      let mut prevSel := prevSelectedSlot
      let mut currSel := currSelectedSlot
      let mut nextNid := $stNextNodeId
      let mut rBase   := rangeBaseNode
      if replace && curLen > 0 then
        let reclaimed := $resetNextNodeExpr
        if contig then
          let freeCnt := if nextNid >= rBase then nextNid - rBase else 0
          Shief.Runtime.OpBuf.clearChildren parentNode ⟨rBase⟩ freeCnt
        else
          Shief.Runtime.OpBuf.clearChildren parentNode ⟨0⟩ 0
          ($freeLoopIdent domBase ord 0 curLen)
        curLen  := 0
        keys    := keys.clear
        domBase := domBase.clear
        ord     := ord.clear
        s2v     := s2v.clear
        freeS   := freeS.clear
        curCols := $colsClearFn curCols
        contig  := true
        prevSel := Shief.Runtime.SlotId.none
        currSel := Shief.Runtime.SlotId.none
        nextNid := reclaimed
        rBase   := reclaimed
      if curLen == 0 then
        rBase := nextNid
        contig := true
      let firstBase : Shief.Runtime.NodeId := ⟨nextNid⟩
      Shief.Runtime.OpBuf.mountListBatchHead $tmplIdTerm parentNode Shief.Runtime.NodeId.none count $flagsAndStrideLit firstBase $wordsPerRowLit
      let res ← ($plainLoopIdent gen 0 count firstBase.raw curLen keys domBase ord s2v curCols)
      Shief.Runtime.OpBuf.mountListBatchEnd
      return ((), $seedStateExpr)
  ))

  let replaceIdent := q (t.name ++ `replaceAll)
  let appendIdent  := q (t.name ++ `appendBatch)
  elabCommand (← `(command|
    @[inline] def $replaceIdent:ident (count : UInt32) (gen : UInt32 → $rowTy) : $actionMIdent Unit :=
      $execPlainIdent count true gen
  ))
  elabCommand (← `(command|
    @[inline] def $appendIdent:ident (count : UInt32) (gen : UInt32 → $rowTy) : $actionMIdent Unit :=
      $execPlainIdent count false gen
  ))

  let swapIdent := q (t.name ++ `swapVisual)
  let swapTblExpr ← `(⟨parentNode, len, rowKeys, rowDomBase, ord', s2v', freeSlots, cols, isContiguousRange, prevSelectedSlot, currSelectedSlot, rangeBaseNode⟩)
  let swapStateExpr ← mkStateReconstruct stateFieldNames #[(tblFieldName, swapTblExpr)]
  elabCommand (← `(command|
    def $swapIdent:ident (i j : UInt32) : $actionMIdent Unit := fun rt => do
      let ⟨$[$statePatVars],*⟩ := rt
      let ⟨parentNode, len, rowKeys, rowDomBase, order, slotToVisual, freeSlots, cols,
           isContiguousRange, prevSelectedSlot, currSelectedSlot, rangeBaseNode⟩ := $tblVarIdent
      if i < len && j < len && i != j then
        let slotA := order.uget i
        let slotB := order.uget j
        let ord'  := (order.uset i slotB).uset j slotA
        let s2v'  := (slotToVisual.uset slotA j).uset slotB i
        Shief.Runtime.OpBuf.swapNodes parentNode ⟨rowDomBase.uget slotA⟩ ⟨rowDomBase.uget slotB⟩
        return ((), $swapStateExpr)
      else
        let $tblVarIdent := ⟨parentNode, len, rowKeys, rowDomBase, order, slotToVisual, freeSlots, cols,
                             isContiguousRange, prevSelectedSlot, currSelectedSlot, rangeBaseNode⟩
        return ((), ⟨$[$statePatVars],*⟩)
  ))

  let removeIdent := q (t.name ++ `removeSlot)
  let remTblExpr ← `(⟨parentNode, len - 1, rowKeys, rowDomBase, ord', s2v', free', cols, isContiguousRange, prevSel, currSel, rangeBaseNode⟩)
  let remStateExpr ← mkStateReconstruct stateFieldNames #[(tblFieldName, remTblExpr)]
  elabCommand (← `(command|
    def $removeIdent:ident (slot : Shief.Runtime.SlotId) : $actionMIdent Unit := fun rt => do
      let ⟨$[$statePatVars],*⟩ := rt
      let ⟨parentNode, len, rowKeys, rowDomBase, order, slotToVisual, freeSlots, cols,
           isContiguousRange, prevSelectedSlot, currSelectedSlot, rangeBaseNode⟩ := $tblVarIdent
      if slot.raw >= slotToVisual.size then
        let $tblVarIdent := ⟨parentNode, len, rowKeys, rowDomBase, order, slotToVisual, freeSlots, cols,
                             isContiguousRange, prevSelectedSlot, currSelectedSlot, rangeBaseNode⟩
        return ((), ⟨$[$statePatVars],*⟩)
      let vis := slotToVisual.uget slot.raw
      if vis == Shief.Runtime.INVALID_ID || vis >= len then
        let $tblVarIdent := ⟨parentNode, len, rowKeys, rowDomBase, order, slotToVisual, freeSlots, cols,
                             isContiguousRange, prevSelectedSlot, currSelectedSlot, rangeBaseNode⟩
        return ((), ⟨$[$statePatVars],*⟩)
      let rootNode : Shief.Runtime.NodeId := ⟨rowDomBase.uget slot.raw⟩
      Shief.Runtime.OpBuf.removeNode rootNode
      Shief.Runtime.OpBuf.freeNodes rootNode $rowStrideU32
      let s2vTomb := slotToVisual.uset slot.raw Shief.Runtime.INVALID_ID
      let (ord', s2v') := Shief.Collection.KeyedTableMeta.eraseVisualAt order s2vTomb vis len
      let free'   := freeSlots.push slot.raw
      let currSel := if currSelectedSlot == slot then Shief.Runtime.SlotId.none else currSelectedSlot
      let prevSel := if prevSelectedSlot == slot then Shief.Runtime.SlotId.none else prevSelectedSlot
      return ((), $remStateExpr)
  ))

  let selectIdent := q (t.name ++ `selectSlot)
  let selTblExpr ← `(⟨parentNode, len, rowKeys, rowDomBase, order, slotToVisual, freeSlots, cols, isContiguousRange, prevSelectedSlot, slot, rangeBaseNode⟩)
  let selStateExpr ← mkStateReconstruct stateFieldNames #[(tblFieldName, selTblExpr), (`dirtyMask, ← `($stDirtyMaskId ||| $selBitLit))]
  elabCommand (← `(command|
    @[inline] def $selectIdent:ident (slot : Shief.Runtime.SlotId) : $actionMIdent Unit := fun rt => do
      let ⟨$[$statePatVars],*⟩ := rt
      let ⟨parentNode, len, rowKeys, rowDomBase, order, slotToVisual, freeSlots, cols,
           isContiguousRange, prevSelectedSlot, currSelectedSlot, rangeBaseNode⟩ := $tblVarIdent
      if slot.raw < slotToVisual.size && slotToVisual.uget slot.raw != Shief.Runtime.INVALID_ID then
        return ((), $selStateExpr)
      else
        let $tblVarIdent := ⟨parentNode, len, rowKeys, rowDomBase, order, slotToVisual, freeSlots, cols,
                             isContiguousRange, prevSelectedSlot, currSelectedSlot, rangeBaseNode⟩
        return ((), ⟨$[$statePatVars],*⟩)
  ))

/-! ### 7. Main `shief_app` Command Elaborator -/

@[command_elab shiefAppDeclCmd]
def elabShiefAppDecl : CommandElab := fun stx => do
  match stx with
  | `(command| shief_app $appIdent:ident manifest := $manifestStr:str where $clauses:shiefAppClause*) =>
    let appName := appIdent.getId
    let manifestPath := manifestStr.getString
    let env ← getEnv
    let currNs ← getCurrNamespace

    -- 1. Parse all clauses
    let mut signals : Array SignalDecl := #[]
    let mut memos   : Array MemoDecl   := #[]
    let mut tables  : Array TableDecl  := #[]
    let mut actions : Array ActionDecl := #[]
    let mut viewNode? : Option ViewNode := none

    for cl in clauses do
      match cl with
      | `(shiefAppClause| signal $sId:ident : $tyId:ident := $init:term) =>
        let nm := sId.getId
        if signals.any (·.name == nm) || memos.any (·.name == nm) || tables.any (·.name == nm) then
          throwErrorAt sId s!"Shief: duplicate state declaration '{nm}'"
        let kind ← SignalKind.parse tyId tyId.getId
        signals := signals.push { name := nm, kind, initExpr := init, bitIdx := 0, stx := cl }

      | `(shiefAppClause| memo $mId:ident : $tyId:ident := $body:term) =>
        let nm := mId.getId
        if signals.any (·.name == nm) || memos.any (·.name == nm) || tables.any (·.name == nm) then
          throwErrorAt mId s!"Shief: duplicate state declaration '{nm}'"
        let kind ← SignalKind.parse tyId tyId.getId
        memos := memos.push { name := nm, kind, bodyExpr := body, bitIdx := 0, stx := cl }

      | `(shiefAppClause| table $tId:ident : $rowTyId:ident) =>
        let nm := tId.getId
        if signals.any (·.name == nm) || memos.any (·.name == nm) || tables.any (·.name == nm) then
          throwErrorAt tId s!"Shief: duplicate state declaration '{nm}'"
        let some schema := findStoreSchema? env currNs rowTyId.getId
          | throwErrorAt rowTyId s!"Shief: unknown shief_store '{rowTyId.getId}' (declare it with `shief_store {rowTyId.getId} where ...` first)"
        tables := tables.push { name := nm, rowTypeIdent := rowTyId, schema, stx := cl }

      | `(shiefAppClause| action $aId:ident $params:shiefActionParam* := $body:term) =>
        let nm := aId.getId
        if actions.any (·.name == nm) then
          throwErrorAt aId s!"Shief: duplicate action '{nm}'"
        let mut parsedParams : Array ActionParam := #[]
        for p in params do
          match p with
          | `(shiefActionParam| ( )) => pure ()
          | `(shiefActionParam| ( $pName:ident : $pTy:ident )) =>
            parsedParams := parsedParams.push { name := pName.getId, tyIdent := pTy, tyName := pTy.getId }
          | _ => throwErrorAt p "Shief: invalid action parameter"
        actions := actions.push { name := nm, params := parsedParams, bodyExpr := body, stx := cl }

      | `(shiefAppClause| view { $vn:shiefViewNode }) =>
        if viewNode?.isSome then
          throwErrorAt cl "Shief: duplicate view clause in shief_app"
        let parsed ← parseViewNode vn
        viewNode? := some parsed

      | _ => throwErrorAt cl "Shief: invalid shief_app clause"

    let some rootViewNode := viewNode?
      | throwErrorAt stx s!"Shief: shief_app '{appName}' is missing a view clause"

    -- Assign dirty bit indices to signals & memos
    let numSignals := signals.size
    let numMemos := memos.size
    let mut signalsWithBits : Array SignalDecl := #[]
    for i in [:numSignals] do
      signalsWithBits := signalsWithBits.push { signals[i]! with bitIdx := i }
    let mut memosWithBits : Array MemoDecl := #[]
    for j in [:numMemos] do
      memosWithBits := memosWithBits.push { memos[j]! with bitIdx := numSignals + j }
    signals := signalsWithBits
    memos := memosWithBits

    -- 2. Lower HTML view AST -> CompiledView
    let tableSchemas := tables.map (fun t => (t.name, t.schema))
    let mut compiledView ← lowerView tableSchemas rootViewNode

    -- 3. Build reactive dependency DAG (signals + memos) and run Kahn's topological sort
    let totalReactive := numSignals + numMemos
    let mut nodeNames : Array Name := #[]
    for s in signals do nodeNames := nodeNames.push s.name
    for m in memos   do nodeNames := nodeNames.push m.name

    let findReactiveIdx? (nm : Name) : Option Nat :=
      nodeNames.findIdx? (· == nm)

    let mut deps : Array (Array Nat) := Array.replicate totalReactive #[]
    let mut memoDepMasks : Array UInt64 := Array.replicate numMemos 0
    let mut hasDependent : Array Bool := Array.replicate totalReactive false

    for j in [:numMemos] do
      let m := memos[j]!
      let mNode := numSignals + j
      let idents := collectSyntaxIdents m.bodyExpr.raw
      let mut mDeps : Array Nat := #[]
      let mut dMask : UInt64 := 0
      for id in idents do
        if let some u := findReactiveIdx? id then
          if !mDeps.contains u then
            mDeps := mDeps.push u
            dMask := dMask ||| ((1 : UInt64) <<< u.toUInt64)
            hasDependent := hasDependent.set! u true
      deps := deps.set! mNode mDeps
      memoDepMasks := memoDepMasks.set! j dMask

    -- Compile-time Kahn's topological sort (throws on cycle!)
    let topoOrder ← kahnTopoSort nodeNames deps stx
    let topoMemoIndices : Array Nat :=
      topoOrder.filterMap (fun idx => if idx >= numSignals then some (idx - numSignals) else none)

    -- 4. Compile shell bindings (infer splice types, intern bool strings if needed, compute dirtyMasks)
    let mut strings := compiledView.strings
    let internStrMut (arr : Array String) (s : String) : Array String × Nat :=
      match arr.findIdx? (· == s) with
      | some idx => (arr, idx)
      | none     => (arr.push s, arr.size)

    let mut compiledShellBindings : Array CompiledShellBinding := #[]
    for b in compiledView.shellBindings do
      let exprTerm : Term := match b.kind with
        | .textSplice e      => e
        | .showHidden c _    => c
        | .toggleClass _ c   => c
        | .dynClassIf c _ _  => c
        | .dynClassStr e _   => e
        | .propValue e       => e
        | .propBool _ e      => e
        | .dynAttr _ e       => e
      let idents := collectSyntaxIdents exprTerm.raw
      let mut bMask : UInt64 := 0
      for id in idents do
        if let some u := findReactiveIdx? id then
          bMask := bMask ||| ((1 : UInt64) <<< u.toUInt64)
          hasDependent := hasDependent.set! u true

      let mut textKind? : Option SignalKind := none
      let mut tStrId : Nat := 0
      let mut fStrId : Nat := 0
      match b.kind with
      | .textSplice e =>
        let sk ← inferSpliceKind signals memos e b.stx
        textKind? := some sk
        if sk == .bool then
          let (s1, ti) := internStrMut strings "true"
          let (s2, fi) := internStrMut s1 "false"
          strings := s2
          tStrId := ti
          fStrId := fi
      | _ => pure ()

      compiledShellBindings := compiledShellBindings.push {
        slotOffset := b.slotOffset
        kind       := b.kind
        textKind?  := textKind?
        trueStrId  := tStrId
        falseStrId := fStrId
        dirtyMask  := bMask
        stx        := b.stx
      }

    compiledView := { compiledView with strings := strings }

    -- Assign dirty bits for table selections
    let mut tableSelBit : Array (Name × Nat) := #[]
    let mut nextBit := totalReactive
    for fl in compiledView.forLoops do
      if fl.selection?.isSome then
        tableSelBit := tableSelBit.push (fl.tableName, nextBit)
        nextBit := nextBit + 1

    if nextBit > 64 then
      throwErrorAt stx s!"Shief: shief_app '{appName}' uses {nextBit} dirty bits (maximum supported is 64)"

    -- 5. Emit the JS ES Module manifest file to disk during elaboration!
    try
      writeManifestFile manifestPath compiledView
    catch e =>
      throwErrorAt manifestStr m!"Shief: failed to write manifest '{manifestPath}': {e.toMessageData}"

    -- 6. Generate pure unboxed Lean 4 code inside `namespace <AppName>`
    let appNsName := appName
    let q (sub : Name) : Ident := mkIdent (appNsName ++ sub)

    -- 6a. Per-table `TableState_<t>` structures
    for t in tables do
      let tblStIdent := q (Name.mkSimple ("TableState_" ++ t.name.toString))
      let colsTypeIdent := mkIdent (t.rowTypeIdent.getId ++ `Columns)
      let tblStCmd ← `(command|
        structure $tblStIdent:ident where
          parentNode        : Shief.Runtime.NodeId      := Shief.Runtime.NodeId.none
          len               : UInt32                    := 0
          rowKeys           : Shief.Runtime.UInt32Array := Shief.Runtime.UInt32Array.empty
          rowDomBase        : Shief.Runtime.UInt32Array := Shief.Runtime.UInt32Array.empty
          order             : Shief.Runtime.UInt32Array := Shief.Runtime.UInt32Array.empty
          slotToVisual      : Shief.Runtime.UInt32Array := Shief.Runtime.UInt32Array.empty
          freeSlots         : Shief.Runtime.UInt32Array := Shief.Runtime.UInt32Array.empty
          cols              : $colsTypeIdent            := {}
          isContiguousRange : Bool                      := true
          prevSelectedSlot  : Shief.Runtime.SlotId      := Shief.Runtime.SlotId.none
          currSelectedSlot  : Shief.Runtime.SlotId      := Shief.Runtime.SlotId.none
          rangeBaseNode     : UInt32                    := 0
        deriving Inhabited
      )
      elabCommand tblStCmd

    -- 6b. Top-level `<AppName>.State` structure
    let stateIdent := q `State
    let shellStride := compiledView.shellTmpl.stride
    let initNextNodeLit ← mkNumLitU32 (1 + shellStride)

    let mut stateFieldDecls : Array (TSyntax ``Parser.Command.structSimpleBinder) := #[]
    stateFieldDecls := stateFieldDecls.push (← `(Parser.Command.structSimpleBinder| baseNode : Shief.Runtime.NodeId := Shief.Runtime.NodeId.none))
    stateFieldDecls := stateFieldDecls.push (← `(Parser.Command.structSimpleBinder| nextNodeId : UInt32 := $initNextNodeLit))
    stateFieldDecls := stateFieldDecls.push (← `(Parser.Command.structSimpleBinder| dirtyMask : UInt64 := 0))
    for s in signals do
      let fId := mkIdent (Name.mkSimple ("sig_" ++ s.name.toString))
      let fTy := s.kind.typeSyntax
      let fDef ← s.kind.defaultSyntax
      stateFieldDecls := stateFieldDecls.push (← `(Parser.Command.structSimpleBinder| $fId:ident : $fTy := $fDef))
    for m in memos do
      let fId := mkIdent (Name.mkSimple ("memo_" ++ m.name.toString))
      let fTy := m.kind.typeSyntax
      let fDef ← m.kind.defaultSyntax
      stateFieldDecls := stateFieldDecls.push (← `(Parser.Command.structSimpleBinder| $fId:ident : $fTy := $fDef))
    for t in tables do
      let fId := mkIdent (Name.mkSimple ("tbl_" ++ t.name.toString))
      let tblStIdent := q (Name.mkSimple ("TableState_" ++ t.name.toString))
      stateFieldDecls := stateFieldDecls.push (← `(Parser.Command.structSimpleBinder| $fId:ident : $tblStIdent := {}))

    let stateStructCmd ← `(command|
      structure $stateIdent:ident where
        $[$stateFieldDecls]*
      deriving Inhabited
    )
    elabCommand stateStructCmd

    -- 6c. `gStateRef` & `ActionM`
    let refIdent := q `gStateRef
    let refCmd ← `(command|
      initialize $refIdent:ident : IO.Ref $stateIdent ← IO.mkRef {}
    )
    elabCommand refCmd

    let actionMIdent := q `ActionM
    let actionMCmd ← `(command|
      abbrev $actionMIdent:ident (α : Type) := StateT $stateIdent BaseIO α
    )
    elabCommand actionMCmd

    -- Helper for upfront State destructuring + reconstruction (strict FBIP m_rc == 1)
    let stateFieldNames : Array Name :=
      #[`baseNode, `nextNodeId, `dirtyMask]
      ++ signals.map (fun s => Name.mkSimple ("sig_" ++ s.name.toString))
      ++ memos.map (fun m => Name.mkSimple ("memo_" ++ m.name.toString))
      ++ tables.map (fun t => Name.mkSimple ("tbl_" ++ t.name.toString))

    let statePatVars : Array Term := stateFieldNames.map (fun n => mkIdent (Name.mkSimple ("st_" ++ n.toString)))
    let stDirtyMaskId := mkIdent `st_dirtyMask

    -- 6d. Signal getters / setters / modifiers
    for s in signals do
      let sFieldName := Name.mkSimple ("sig_" ++ s.name.toString)
      let sFieldId := mkIdent sFieldName
      let sTy := s.kind.typeSyntax
      let getIdent := q (s.name ++ `get)
      let setIdent := q (s.name ++ `set)
      let modIdent := q (s.name ++ `modify)
      let bitVal : UInt64 := if hasDependent[s.bitIdx]! then ((1 : UInt64) <<< s.bitIdx.toUInt64) else 0
      let bitLit ← mkNumLitU64 bitVal
      let vId := mkIdent `v
      let newStateSet ← mkStateReconstruct stateFieldNames #[(sFieldName, vId), (`dirtyMask, ← `($stDirtyMaskId ||| $bitLit))]
      let newStateMod ← mkStateReconstruct stateFieldNames #[(sFieldName, vId), (`dirtyMask, ← `($stDirtyMaskId ||| $bitLit))]
      let curVar := mkIdent (Name.mkSimple ("st_" ++ sFieldName.toString))

      elabCommand (← `(command|
        @[inline] def $getIdent:ident : $actionMIdent $sTy := fun rt => pure (rt.$sFieldId, rt)
      ))
      elabCommand (← `(command|
        @[inline] def $setIdent:ident ($vId:ident : $sTy) : $actionMIdent Unit := fun rt =>
          let ⟨$[$statePatVars],*⟩ := rt
          if $curVar == $vId then
            pure ((), ⟨$[$statePatVars],*⟩)
          else
            pure ((), $newStateSet)
      ))
      elabCommand (← `(command|
        @[inline] def $modIdent:ident (f : $sTy → $sTy) : $actionMIdent Unit := fun rt =>
          let ⟨$[$statePatVars],*⟩ := rt
          let $vId := f $curVar
          if $curVar == $vId then
            pure ((), ⟨$[$statePatVars],*⟩)
          else
            pure ((), $newStateMod)
      ))

    -- 6e. Memo getters
    for m in memos do
      let mFieldId := mkIdent (Name.mkSimple ("memo_" ++ m.name.toString))
      let mTy := m.kind.typeSyntax
      let getIdent := q (m.name ++ `get)
      elabCommand (← `(command|
        @[inline] def $getIdent:ident : $actionMIdent $mTy := fun rt => pure (rt.$mFieldId, rt)
      ))

    -- 6f. Per-table unboxed FBIP operations
    let singleTable := tables.size == 1
    for t in tables do
      let some fl := compiledView.forLoops.find? (fun f => f.tableName == t.name)
        | throwErrorAt t.stx s!"Shief: declared table '{t.name}' is never rendered in a <For> element"
      let selBitVal : UInt64 :=
        match tableSelBit.find? (fun p => p.1 == t.name) with
        | some (_, b) => ((1 : UInt64) <<< b.toUInt64)
        | none => 0
      emitTableStructuralOps appNsName actionMIdent stateFieldNames shellStride singleTable t fl selBitVal
      emitTableFieldOps appNsName actionMIdent stateFieldNames t fl

    -- 6g. Actions (elaborated inside `namespace <AppName>` so `<sig>.*` and `<table>.*` resolve naturally!)
    if !actions.isEmpty then
      elabCommand (← `(command| namespace $appIdent:ident))
      try
        for a in actions do
          let aIdent := mkIdent a.name
          let mut fullTy : Term ← `($actionMIdent Unit)
          let mut fullBody : Term := a.bodyExpr
          for p in a.params.reverse do
            let pId := mkIdent p.name
            let pTy := p.tyIdent
            fullTy ← `($pTy → $fullTy)
            fullBody ← `(fun ($pId : $pTy) => $fullBody)
          elabCommand (← `(command|
            def $aIdent:ident : $fullTy := $fullBody
          ))
      finally
        elabCommand (← `(command| end $appIdent:ident))

    -- 6h. Monomorphic topologically sorted `flush_<AppName>` (early-cutoff on memos + O(1) selectors)
    let flushIdent := q (Name.mkSimple ("flush_" ++ appName.toString))
    let rtId := mkIdent `rt
    let curRtId := mkIdent `curRt
    let maskId := mkIdent `mask
    let mut flushStmts : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]

    -- Topologically sorted memo recomputation with early cutoff!
    for mIdx in topoMemoIndices do
      let m := memos[mIdx]!
      let dMask := memoDepMasks[mIdx]!
      if dMask != 0 then
        let dMaskLit ← mkNumLitU64 dMask
        let mBitLit ← mkNumLitU64 ((1 : UInt64) <<< m.bitIdx.toUInt64)
        let mFieldId := mkIdent (Name.mkSimple ("memo_" ++ m.name.toString))
        let mTy := m.kind.typeSyntax
        let mExpr ← wrapReactiveLocals curRtId signals memos m.bodyExpr
        let mStmt ← `(Lean.Parser.Term.doSeqItem|
          if ($maskId &&& $dMaskLit) != 0 then
            let newVal : $mTy := $mExpr
            if newVal != ($curRtId).$mFieldId then
              $curRtId:ident := { $curRtId with $mFieldId:ident := newVal }
              $maskId:ident := $maskId ||| $mBitLit
        )
        flushStmts := flushStmts.push mStmt

    -- Reactive shell DOM bindings
    for b in compiledShellBindings do
      if b.dirtyMask != 0 then
        let bMaskLit ← mkNumLitU64 b.dirtyMask
        let bStmt ← emitShellBindingStmt curRtId signals memos b
        flushStmts := flushStmts.push (← `(Lean.Parser.Term.doSeqItem|
          if ($maskId &&& $bMaskLit) != 0 then
            $bStmt
            pure ()
        ))

    -- O(1) Table selection flushes
    for fl in compiledView.forLoops do
      if let some sel := fl.selection? then
        if let some (_, selBit) := tableSelBit.find? (fun p => p.1 == fl.tableName) then
          let selBitLit ← mkNumLitU64 ((1 : UInt64) <<< selBit.toUInt64)
          let tblFId := mkIdent (Name.mkSimple ("tbl_" ++ fl.tableName.toString))
          let offLit ← mkNumLitU32 sel.slotOffset
          let actStr ← mkStrIdTerm sel.activeStrId
          let inactStr ← mkStrIdTerm sel.inactiveStrId
          let prevOp ←
            if sel.useToggle then
              `(Shief.Runtime.OpBuf.toggleClass ⟨tbl.rowDomBase.uget prev.raw + $offLit⟩ $actStr false)
            else
              `(Shief.Runtime.OpBuf.setClassStatic ⟨tbl.rowDomBase.uget prev.raw + $offLit⟩ $inactStr)
          let currOp ←
            if sel.useToggle then
              `(Shief.Runtime.OpBuf.toggleClass ⟨tbl.rowDomBase.uget curr.raw + $offLit⟩ $actStr true)
            else
              `(Shief.Runtime.OpBuf.setClassStatic ⟨tbl.rowDomBase.uget curr.raw + $offLit⟩ $actStr)
          flushStmts := flushStmts.push (← `(Lean.Parser.Term.doSeqItem|
            if ($maskId &&& $selBitLit) != 0 then
              let tbl := ($curRtId).$tblFId
              let prev := tbl.prevSelectedSlot
              let curr := tbl.currSelectedSlot
              if prev != curr then
                if prev.raw < tbl.rowDomBase.size && tbl.slotToVisual.uget prev.raw != Shief.Runtime.INVALID_ID then
                  ($prevOp)
                if curr.raw < tbl.rowDomBase.size && tbl.slotToVisual.uget curr.raw != Shief.Runtime.INVALID_ID then
                  ($currOp)
                $curRtId:ident := { $curRtId with $tblFId:ident := { tbl with prevSelectedSlot := curr } }
          ))

    let flushBody ← `(do
      let mut $curRtId:ident := $rtId
      let mut $maskId:ident := dirtyMask
      $[$flushStmts]*
      return { $curRtId with dirtyMask := 0 }
    )
    elabCommand (← `(command|
      @[inline] def $flushIdent:ident ($rtId:ident : $stateIdent) (dirtyMask : UInt64) : BaseIO $stateIdent :=
        $flushBody
    ))

    -- 6i. Initial shell render helper (`renderInitShell_<AppName>`)
    let initRenderIdent := q (Name.mkSimple ("renderInitShell_" ++ appName.toString))
    let mut initRenderStmts : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
    for b in compiledShellBindings do
      initRenderStmts := initRenderStmts.push (← emitShellBindingStmt rtId signals memos b)

    elabCommand (← `(command|
      def $initRenderIdent:ident ($rtId:ident : $stateIdent) : BaseIO Unit := do
        $[$initRenderStmts]*
        pure ()
    ))

    -- 6j. `@[export shief_lean_init]`
    let initFnIdent := q `shiefLeanInit
    let baseId := mkIdent `base
    let mut initStmts : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
    initStmts := initStmts.push (← `(Lean.Parser.Term.doSeqItem| let $baseId : Shief.Runtime.NodeId := ⟨1⟩))
    initStmts := initStmts.push (← `(Lean.Parser.Term.doSeqItem| Shief.Runtime.OpBuf.cloneTmpl ⟨0⟩ ⟨rootNodeId⟩ $baseId))

    -- Initialize signals
    for s in signals do
      let sId := mkIdent s.name
      let sTy := s.kind.typeSyntax
      let sInit := s.initExpr
      initStmts := initStmts.push (← `(Lean.Parser.Term.doSeqItem| let $sId : $sTy := $sInit))

    -- Initialize memos in topological order!
    for mIdx in topoMemoIndices do
      let m := memos[mIdx]!
      let mId := mkIdent m.name
      let mTy := m.kind.typeSyntax
      let mBody := m.bodyExpr
      initStmts := initStmts.push (← `(Lean.Parser.Term.doSeqItem| let $mId : $mTy := $mBody))

    -- Construct initial State
    let shellStrideLit ← mkNumLitU32 shellStride
    let mut initStateVals : Array Term := #[
      baseId,
      ← `(($baseId).raw + $shellStrideLit),
      ← `((0 : UInt64))
    ]
    for s in signals do
      initStateVals := initStateVals.push (mkIdent s.name)
    for m in memos do
      initStateVals := initStateVals.push (mkIdent m.name)
    for t in tables do
      let some fl := compiledView.forLoops.find? (fun f => f.tableName == t.name)
        | throwErrorAt t.stx "Shief: internal error missing compiled <For>"
      let pOffLit ← mkNumLitU32 fl.parentSlotOffset
      let colsEmptyFn := mkIdent (t.rowTypeIdent.getId ++ `Columns ++ `empty)
      let initCapLit ← mkNumLitU32 64
      let tblInit ← `(⟨⟨($baseId).raw + $pOffLit⟩, 0,
        Shief.Runtime.UInt32Array.mkEmpty $initCapLit,
        Shief.Runtime.UInt32Array.mkEmpty $initCapLit,
        Shief.Runtime.UInt32Array.mkEmpty $initCapLit,
        Shief.Runtime.UInt32Array.mkEmpty $initCapLit,
        Shief.Runtime.UInt32Array.mkEmpty 16,
        $colsEmptyFn $initCapLit,
        true, Shief.Runtime.SlotId.none, Shief.Runtime.SlotId.none,
        ($baseId).raw + $shellStrideLit⟩)
      initStateVals := initStateVals.push tblInit

    let expInitId := mkIdent `shief_lean_init
    initStmts := initStmts.push (← `(Lean.Parser.Term.doSeqItem| let initState : $stateIdent := ⟨$[$initStateVals],*⟩))
    if !compiledShellBindings.isEmpty then
      let callInitRender ← `($initRenderIdent initState)
      initStmts := initStmts.push (← `(Lean.Parser.Term.doSeqItem| $callInitRender:term))
    let setRefCall ← `(($refIdent).set initState)
    initStmts := initStmts.push (← `(Lean.Parser.Term.doSeqItem| $setRefCall:term))
    elabCommand (← `(command|
      @[export $expInitId:ident]
      def $initFnIdent:ident (rootNodeId : UInt32) : BaseIO Unit := do
        $[$initStmts]*
        Shief.Runtime.OpBuf.flush
    ))

    -- 6k. `@[export shief_lean_dispatch_event]`
    let mut dispatchChain : Term ← `(pure rt)

    for hb in compiledView.handlers.reverse do
      let tagLit ← mkNumLitU32 hb.tag
      -- Determine whether an unapplied trailing event payload parameter should be auto-injected
      let mut callExpr : Term := hb.expr
      let mut needsIngressStr : Bool := false

      if let some (actName, appliedCount) := splitHandlerApp hb.expr then
        if let some actDecl := actions.find? (·.name == actName) then
          let remaining := actDecl.params.size - appliedCount
          if remaining == 1 then
            let lastParam := actDecl.params[actDecl.params.size - 1]!
            match lastParam.tyName.getString! with
            | "String" =>
              needsIngressStr := true
              callExpr ← `(($callExpr) __evStr)
            | "Bool" =>
              callExpr ← `(($callExpr) (eventPayload != 0))
            | "UInt32" =>
              callExpr ← `(($callExpr) eventPayload)
            | "SlotId" =>
              callExpr ← `(($callExpr) (Shief.Runtime.SlotId.mk rowSlotId))
            | _ => pure ()
          else if remaining == 2 && hb.forTable?.isSome then
            let p1 := actDecl.params[actDecl.params.size - 2]!
            let p2 := actDecl.params[actDecl.params.size - 1]!
            if p1.tyName.getString! == "SlotId" then
              callExpr ← `(($callExpr) (Shief.Runtime.SlotId.mk rowSlotId))
              match p2.tyName.getString! with
              | "String" =>
                needsIngressStr := true
                callExpr ← `(($callExpr) __evStr)
              | "Bool" =>
                callExpr ← `(($callExpr) (eventPayload != 0))
              | "UInt32" =>
                callExpr ← `(($callExpr) eventPayload)
              | _ => pure ()

      -- Bind `slotVar` if inside `<For>`
      let armBody : Term ← do
        let runAct ←
          if needsIngressStr then
            `(do
              let __evStr ← Shief.Runtime.OpBuf.ingressReadStr eventPayload
              let ((), rt') ← ($callExpr) rt
              pure rt')
          else
            `(do
              let ((), rt') ← ($callExpr) rt
              pure rt')
        match hb.slotVar? with
        | some sv =>
          let svId := mkIdent sv
          `(let $svId : Shief.Runtime.SlotId := ⟨rowSlotId⟩; $runAct)
        | none => pure runAct

      dispatchChain ← `(if handlerTag == $tagLit then $armBody else $dispatchChain)

    let flushLocalIdent := q (Name.mkSimple ("flush_" ++ appName.toString))
    let expDispatchId := mkIdent `shief_lean_dispatch_event
    let expTickId := mkIdent `shief_lean_flush_tick
    let expAsyncId := mkIdent `shief_lean_on_async_resolve
    elabCommand (← `(command| namespace $appIdent:ident))
    try
      elabCommand (← `(command|
        @[export $expDispatchId:ident]
        def shiefLeanDispatchEvent (handlerTag : UInt32) (rowSlotId : UInt32) (eventPayload : UInt32)
            : BaseIO Unit := do
          let rt ← ($refIdent).swap {}
          let rt ← ($dispatchChain)
          let rt ← if rt.dirtyMask != 0 then ($flushLocalIdent rt rt.dirtyMask) else pure rt
          ($refIdent).set rt
          Shief.Runtime.OpBuf.flush
      ))
      elabCommand (← `(command|
        @[export $expTickId:ident]
        def shiefLeanFlushTick (_nowMs : Float) : BaseIO Unit :=
          pure ()
      ))
      elabCommand (← `(command|
        @[export $expAsyncId:ident]
        def shiefLeanOnAsyncResolve (_reqId : UInt32) (_statusCode : UInt32) (_byteLen : UInt32)
            : BaseIO Unit :=
          pure ()
      ))
    finally
      elabCommand (← `(command| end $appIdent:ident))
  | _ => throwUnsupportedSyntax

end Shief.Compiler
