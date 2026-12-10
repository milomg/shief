import Lean
import Shief.Component
import Shief.Runtime.Types
import Shief.Runtime.Host
import Shief.Runtime.Shared
import Shief.Collection
import Shief.Compiler.Store
import Shief.Compiler.ViewAst
import Shief.Compiler.Context
import Shief.Compiler.Shared

namespace Shief.Compiler

open Lean Elab Command Term Meta

declare_syntax_cat shiefModelClause (behavior := both)
syntax &"prop" ident " : " term : shiefModelClause
syntax &"event" ident (" : " term)? : shiefModelClause
syntax &"callback" ident (" : " term)? : shiefModelClause
syntax "signal " ident " : " term " := " term : shiefModelClause
syntax "memo "   ident " : " term " := " term : shiefModelClause
syntax "table "  ident " : " ident : shiefModelClause
syntax &"context" (&"mut")? ident : shiefModelClause
syntax &"use" ident ("(" sepBy1(ident, ",") ")")? : shiefModelClause
syntax &"var" ident " : " term " := " term : shiefModelClause
syntax &"ref" ident : shiefModelClause

syntax (name := shiefModelCmd)
  "shief_model" " where" ppLine withPosition((colGe shiefModelClause)+) : command

structure Reactive where
  nameId  : Ident
  name    : Name
  ty      : Term
  field   : Name
  bit     : Nat
  isProp  : Bool := false
  isModel : Bool := true
  init?   : Option Term := none
  memo?   : Option Term := none
  stx     : Syntax
  deriving Inhabited

structure EventDecl where
  nameId        : Ident
  name          : Name
  payload       : Option Term
  payloadConst? : Option Name := none
  deriving Inhabited

structure CallbackDecl where
  nameId  : Ident
  name    : Name
  payload : Option Term
  tag     : Nat
  deriving Inhabited

structure TableDecl where
  nameId  : Ident
  name    : Name
  rowTy   : Name
  schema  : StoreSchema
  stx     : Syntax
  isModel : Bool := true
  show?   : Option Name := none
  each?   : Option (Name × Option Term) := none
  deriving Inhabited

structure ModelCtxUse where
  nameId : Ident
  name   : Name
  ref    : CtxRef
  isMut  : Bool
  deriving Inhabited

structure ModelDesc where
  fullName    : Name
  stx         : Syntax
  props       : Array Reactive := #[]
  signals     : Array Reactive := #[]
  memos       : Array Reactive := #[]
  memoOrder   : Array Reactive := #[]
  tables      : Array TableDecl := #[]
  events      : Array EventDecl := #[]
  callbacks   : Array CallbackDecl := #[]
  ctxUses     : Array ModelCtxUse := #[]
  sharedUses  : Array (SharedDecl × Array (Ident × SharedFieldDecl)) := #[]
  vars        : Array (Ident × Name × Term × Term) := #[]
  refs        : Array (Ident × Name) := #[]
  hasModelOut : Bool := false
  groupVars   : Bool := false
  /-- In bit order: props, ctxUses, shared, signals, memos. -/
  modelRs     : Array Reactive := #[]
  deriving Inhabited

initialize shiefModelExt : EnvExtension (Array ModelDesc) ←
  registerEnvExtension (pure #[])

def findModelDesc? (env : Environment) (fullName : Name) : Option ModelDesc :=
  (shiefModelExt.getState env).find? (·.fullName == fullName)

def lit (n : Nat) : Term := ⟨Syntax.mkNumLit (toString n)⟩
def u64Lit (n : UInt64) : CommandElabM Term := `(($(lit n.toNat) : UInt64))
def fld (pfx : String) (n : Name) : Name := Name.mkSimple (pfx ++ n.toString)

abbrev Mask := UInt64

def subBit : UInt64 := (1 : UInt64) <<< 63

def bitOf (r : Reactive) : Mask := (1 : UInt64) <<< (min r.bit 62).toUInt64

def depMask (rs : Array Reactive) (e : Term) : Mask :=
  let ids := collectSyntaxIdents e.raw
  rs.foldl (fun m r => if ids.contains r.name then m ||| bitOf r else m) 0

def maskTest (m : Mask) : CommandElabM Term := do `((mask &&& $(← u64Lit m)) != 0)

def ctxField (c : CtxRef) : Name := Name.mkSimple s!"ctx_{c.id}"
def ctxHidden (c : CtxRef) : Name := Name.mkSimple s!"shiefCtx✝{c.id}"
def outEvent (e : Name) : Name := `Out ++ e
def outCtx (c : CtxRef) : Name := `Out ++ Name.mkSimple s!"ctx_{c.id}"
def modelOutEvent (e : Name) : Name := `ModelOut ++ e
def modelOutCtx (c : CtxRef) : Name := `ModelOut ++ Name.mkSimple s!"ctx_{c.id}"

def parseModelClauses (fullName : Name) (stx : Syntax) (clauses : Array (TSyntax `shiefModelClause))
    : CommandElabM ModelDesc := do
  let mut props : Array Reactive := #[]
  let mut signals : Array Reactive := #[]
  let mut memos : Array Reactive := #[]
  let mut tables : Array TableDecl := #[]
  let mut events : Array EventDecl := #[]
  let mut callbacks : Array CallbackDecl := #[]
  let mut ctxUses : Array ModelCtxUse := #[]
  let mut sharedUses : Array (SharedDecl × Array (Ident × SharedFieldDecl)) := #[]
  let mut vars : Array (Ident × Name × Term × Term) := #[]
  let mut refs : Array (Ident × Name) := #[]
  let mut names : Array Name := #[]
  for cl in clauses do
    let fresh (x : Ident) (ns : Array Name) : CommandElabM (Array Name) := do
      if ns.contains x.getId then throwErrorAt x s!"Shief: duplicate '{x.getId}'"
      return ns.push x.getId
    match cl with
    | `(shiefModelClause| prop $x:ident : $ty) =>
      names ← fresh x names
      props := props.push { nameId := x, name := x.getId, ty, field := fld "sig_" x.getId, bit := 0, isProp := true, stx := cl }
    | `(shiefModelClause| signal $x:ident : $ty := $e) =>
      names ← fresh x names
      signals := signals.push { nameId := x, name := x.getId, ty, field := fld "sig_" x.getId, bit := 0, init? := e, stx := cl }
    | `(shiefModelClause| memo $x:ident : $ty := $e) =>
      names ← fresh x names
      memos := memos.push { nameId := x, name := x.getId, ty, field := fld "memo_" x.getId, bit := 0, memo? := e, stx := cl }
    | `(shiefModelClause| table $x:ident : $row:ident) =>
      names ← fresh x names
      let schema ← resolveStoreSchema row
      tables := tables.push { nameId := x, name := x.getId, rowTy := schema.fullName, schema, stx := cl, isModel := true }
    | `(shiefModelClause| context $x:ident) =>
      names ← fresh x names
      let ref ← resolveContext x
      ctxUses := ctxUses.push { nameId := x, name := x.getId, ref, isMut := false }
    | `(shiefModelClause| context mut $x:ident) =>
      names ← fresh x names
      let ref ← resolveContext x
      ctxUses := ctxUses.push { nameId := x, name := x.getId, ref, isMut := true }
    | `(shiefModelClause| use $s:ident $[ ( $fs?:ident,* ) ]?) =>
      let sd ← resolveShared s
      if sharedUses.any (·.1.fullName == sd.fullName) then
        throwErrorAt s s!"Shief: shared store '{s.getId}' is used twice"
      let picked ← match fs? with
        | none => pure (sd.fields.map fun fd => (mkIdentFrom s fd.name, fd))
        | some xs => xs.getElems.mapM fun x => do
            let some fd := sd.fields.find? (·.name == x.getId)
              | throwErrorAt x s!"Shief: shared store '{s.getId}' has no signal or memo '{x.getId}'"
            pushConstInfo x (sd.fullName ++ fd.name)
            pure (⟨x⟩, fd)
      for (xId, _) in picked do
        names ← fresh xId names
      sharedUses := sharedUses.push (sd, picked)
    | `(shiefModelClause| var $x:ident : $ty := $e) =>
      names ← fresh x names
      vars := vars.push (x, x.getId, ty, e)
    | `(shiefModelClause| ref $x:ident) =>
      names ← fresh x names
      refs := refs.push (x, x.getId)
    | `(shiefModelClause| event $x:ident $[: $ty?]?) =>
      if events.any (·.name == x.getId) then throwErrorAt x s!"Shief: duplicate event '{x.getId}'"
      events := events.push { nameId := x, name := x.getId, payload := ty? }
    | `(shiefModelClause| callback $x:ident $[: $ty?]?) =>
      if callbacks.any (·.name == x.getId) then throwErrorAt x s!"Shief: duplicate callback '{x.getId}'"
      callbacks := callbacks.push { nameId := x, name := x.getId, payload := ty?, tag := callbacks.size + 1 }
    | _ => throwErrorAt cl "Shief: invalid shief_model clause"
  return { fullName, stx, props, signals, memos, tables, events, callbacks, ctxUses, sharedUses, vars, refs }

def elabModelDesc (md0 : ModelDesc) (emitMarker : Bool := true) : CommandElabM ModelDesc := do
  let fullName := md0.fullName
  let ctxRs : Array Reactive ← md0.ctxUses.mapM fun cu => do
    pure { nameId := cu.nameId, name := cu.name, ty := ← ctxTyTerm cu.ref,
           field := ctxField cu.ref, bit := 0, isProp := true, isModel := true, stx := cu.nameId }
  let sharedRs : Array Reactive := md0.sharedUses.foldl (init := #[]) fun acc (_, fds) =>
    fds.foldl (init := acc) fun acc (xId, fd) =>
      acc.push { nameId := xId, name := fd.name,
                 ty := mkCIdent fd.tyConst, field := fld "sig_" fd.name,
                 bit := 0, isProp := false, isModel := true, stx := xId }
  let sharedFieldMap : Array (SharedDecl × SharedFieldDecl) :=
    md0.sharedUses.foldl (init := #[]) fun acc (sd, fds) => acc ++ fds.map fun (_, fd) => (sd, fd)
  let mut rs : Array Reactive := #[]
  for r in md0.props ++ ctxRs ++ sharedRs ++ md0.signals ++ md0.memos do
    rs := rs.push { r with bit := rs.size }
  let nonMemos := rs.filter (·.memo?.isNone)
  let memoRs := rs.filter (·.memo?.isSome)
  let memoDeps : Array (Array Nat) := memoRs.map fun m =>
    let ids := collectSyntaxIdents m.memo?.get!.raw
    (memoRs.filter (ids.contains ·.name)).map (·.bit)
  let mut memoOrder : Array Reactive := #[]
  let mut pending := memoRs
  while !pending.isEmpty do
    let ready := pending.filter fun m =>
      (memoDeps[m.bit - nonMemos.size]!).all fun d => memoOrder.any (·.bit == d)
    if ready.isEmpty then
      throwErrorAt md0.stx s!"Shief: cyclic memo dependency among: {pending.map (·.name)}"
    memoOrder := memoOrder ++ ready
    pending := pending.filter fun m => !ready.any (·.bit == m.bit)

  let mut events : Array EventDecl := #[]
  for e in md0.events do
    let payloadConst? ← match e.payload with
      | none => pure none
      | some ty =>
        let tyN := Name.mkSimple s!"shiefEvTy_{e.name}"
        withEnableInfoTree false do
          elabCommand (← `(command| abbrev $(mkIdent tyN):ident : Type := $ty))
        pure (some (fullName ++ tyN))
    events := events.push { e with payloadConst? }

  if emitMarker && !((← getEnv).contains fullName) then
    let refStx := if md0.stx.isMissing then Syntax.missing else md0.stx[0]
    withRef refStx do
      elabCommand (← `(command| def $(mkIdent (`_root_ ++ fullName)):ident : Shief.CompMarker := {}))

  let mutCtxs := md0.ctxUses.filter (·.isMut)
  let hasModelOut := !events.isEmpty || !mutCtxs.isEmpty
  let mId := mkIdent `Model
  let am := mkIdent `ActionM
  let groupVars := md0.vars.size ≥ 3

  if hasModelOut then
    let mut outCtors : Array (TSyntax ``Lean.Parser.Command.ctor) :=
      #[← `(Lean.Parser.Command.ctor| | $(mkIdent `shiefNone):ident)]
    for e in events do
      outCtors := outCtors.push (← match e.payload with
        | some ty => `(Lean.Parser.Command.ctor| | $(mkIdent e.name):ident (v : $ty))
        | none => `(Lean.Parser.Command.ctor| | $(mkIdent e.name):ident))
    for cu in mutCtxs do
      outCtors := outCtors.push (← `(Lean.Parser.Command.ctor|
        | $(mkIdent (Name.mkSimple s!"ctx_{cu.ref.id}")):ident (v : $(← ctxTyTerm cu.ref))))
    withEnableInfoTree false do
      elabCommand (← `(command| inductive $(mkIdent `ModelOut):ident where $[$outCtors]*))

  if groupVars then
    let mut vFields : Array (TSyntax ``Parser.Command.structSimpleBinder) := #[]
    for (_, v, ty, _) in md0.vars do
      vFields := vFields.push (← `(Parser.Command.structSimpleBinder| $(mkIdent (fld "var_" v)):ident : $ty := default))
    withEnableInfoTree false do
      elabCommand (← `(command| structure $(mkIdent `Vars):ident where $[$vFields]* deriving Inhabited))

  let mut mFields : Array (TSyntax ``Parser.Command.structSimpleBinder) := #[
    ← `(Parser.Command.structSimpleBinder| base : Shief.Runtime.NodeId := Shief.Runtime.NodeId.none),
    ← `(Parser.Command.structSimpleBinder| hBase : UInt32 := 0),
    ← `(Parser.Command.structSimpleBinder| dirty : UInt64 := 0)]
  let mut mFieldNames : Array Name := #[`base, `hBase, `dirty]
  if hasModelOut then
    mFields := mFields.push (← `(Parser.Command.structSimpleBinder| outbox : Array $(mkIdent `ModelOut) := #[]))
    mFieldNames := mFieldNames.push `outbox
  for r in rs do
    mFields := mFields.push (← `(Parser.Command.structSimpleBinder| $(mkIdent r.field):ident : $(r.ty) := default))
    mFieldNames := mFieldNames.push r.field
  if groupVars then
    mFields := mFields.push (← `(Parser.Command.structSimpleBinder| vars : $(mkIdent `Vars) := default))
    mFieldNames := mFieldNames.push `vars
  else
    for (_, v, ty, _) in md0.vars do
      let fn := fld "var_" v
      mFields := mFields.push (← `(Parser.Command.structSimpleBinder| $(mkIdent fn):ident : $ty := default))
      mFieldNames := mFieldNames.push fn
  for (_, rn) in md0.refs do
    let fn := fld "ref_" rn
    mFields := mFields.push (← `(Parser.Command.structSimpleBinder| $(mkIdent fn):ident : Shief.NodeRef := Shief.Runtime.NodeId.none))
    mFieldNames := mFieldNames.push fn
  for t in md0.tables do
    let fn := fld "tbl_" t.name
    let colsTy := mkCIdent (t.rowTy ++ `Columns)
    mFields := mFields.push (← `(Parser.Command.structSimpleBinder|
      $(mkIdent fn):ident : Shief.Collection.TableData $colsTy := default))
    mFieldNames := mFieldNames.push fn

  withEnableInfoTree false do
    elabCommand (← `(command| structure $mId:ident where $[$mFields]* deriving Inhabited))
    elabCommand (← `(command| abbrev $am:ident (α : Type) := StateT $mId BaseIO α))
    elabCommand (← `(command| instance : Shief.Instance $mId := ⟨fun m => m.base, fun m => m.hBase⟩))

  -- Elaborated once with the user's idents as binders, so go-to-definition in memos reaches their clauses.
  let propAndCtxRs := rs.filter (·.isProp)
  let mut initBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := #[
    ← `(bracketedBinder| (baseRaw : UInt32)),
    ← `(bracketedBinder| (hBase : UInt32))]
  for (_, rn) in md0.refs do
    initBinders := initBinders.push (← `(bracketedBinder| ($(mkIdent (fld "ref_" rn)) : Shief.NodeRef)))
  for r in propAndCtxRs do
    initBinders := initBinders.push (← `(bracketedBinder| ($(r.nameId) : $(r.ty))))
  let mut initLets : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
  for r in sharedRs do
    initLets := initLets.push (← `(Lean.Parser.Term.doSeqItem| let $(r.nameId) : $(r.ty) := default))
  for s in rs.filter (·.init?.isSome) do
    initLets := initLets.push (← `(Lean.Parser.Term.doSeqItem| let $(s.nameId) : $(s.ty) := $(s.init?.get!)))
  for m in memoOrder do
    initLets := initLets.push (← `(Lean.Parser.Term.doSeqItem| let $(m.nameId) : $(m.ty) := $(m.memo?.get!)))
  let mut mVals : Array Term := #[← `(Shief.Runtime.NodeId.mk baseRaw), ← `(hBase), ← `(0)]
  if hasModelOut then mVals := mVals.push (← `(#[]))
  for r in rs do mVals := mVals.push (mkIdent r.name)
  if groupVars then
    let vVals ← md0.vars.mapM fun (_, _, ty, e) => `(($e : $ty))
    mVals := mVals.push (← `(($(mkIdent (`Vars ++ `mk)) $vVals*)))
  else
    for (_, _, ty, e) in md0.vars do mVals := mVals.push (← `(($e : $ty)))
  for (_, rn) in md0.refs do mVals := mVals.push (mkIdent (fld "ref_" rn))
  for t in md0.tables do
    mVals := mVals.push (← `(Shief.Collection.TableData.empty (Row := $(mkCIdent t.rowTy))))
  elabCommand (← `(command|
    @[inline] def $(mkIdent `shiefInitModel):ident $[$initBinders]* : $mId := Id.run do
      $[$initLets]*
      return ⟨$[$mVals],*⟩))

  -- Duplicates the memo expressions, hence no InfoTree.
  withEnableInfoTree false do
    let cur := mkIdent `cur
    let mut memoItems : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
    for m in memoOrder do
      let dm := depMask rs m.memo?.get!
      if dm == 0 then continue
      let f := mkIdent m.field
      let mb ← u64Lit (bitOf m)
      let ids := collectSyntaxIdents m.memo?.get!.raw
      let body ← rs.foldrM (init := m.memo?.get!) fun r acc =>
        if ids.contains r.name then `(let $(mkIdent r.name) := ($cur).$(mkIdent r.field); $acc)
        else pure acc
      memoItems := memoItems.push (← `(Lean.Parser.Term.doSeqItem|
        if $(← maskTest dm) then
          let v : $(m.ty) := $body
          if v != ($cur).$f then
            $cur:ident := { $cur with $f:ident := v }
            mask := mask ||| $mb))
    elabCommand (← `(command|
      @[inline] def $(mkIdent `shiefFlushModelMemos):ident (m : $mId) (mask0 : UInt64) : $mId × UInt64 := Id.run do
        let mut $cur:ident := m
        let mut mask := mask0
        $[$memoItems]*
        return ($cur, mask)))

  let inlineSetters := mFields.size ≤ 10
  for r in rs do
    let f := mkIdent r.field
    let ty := r.ty
    match sharedFieldMap.find? (·.2.name == r.name) with
    | some (sd, fd) =>
      let sAcc := mkCIdent (sd.fullName ++ fd.name)
      withRef r.nameId do
        if fd.isSignal then
          elabCommand (← `(command|
            @[macro_inline] def $(r.nameId):ident : Shief.SharedSig $mId $ty :=
              ⟨($sAcc).get, ($sAcc).set, ($sAcc).modify⟩))
        else
          elabCommand (← `(command|
            @[macro_inline] def $(r.nameId):ident : Shief.SharedRo $mId $ty :=
              ⟨($sAcc).get⟩))
    | none =>
      let mutCtx? := md0.ctxUses.find? fun cu => cu.isMut && ctxField cu.ref == r.field
      match mutCtx? with
      | some cu =>
        let ctor := mkIdent (modelOutCtx cu.ref)
        withRef r.nameId do
          elabCommand (← `(command|
            @[macro_inline] def $(r.nameId):ident : Shief.Signal $mId $ty :=
              ⟨fun m => m.$f, fun m v =>
                let ob := m.outbox
                let m := { m with outbox := #[] }
                { m with outbox := ob.push ($ctor v) }⟩))
      | none =>
        if r.isProp || r.memo?.isSome then
          withRef r.nameId do
            elabCommand (← `(command|
              @[macro_inline] def $(r.nameId):ident : Shief.ReadOnly $mId $ty :=
                ⟨fun m => m.$f⟩))
        else
          let setFn := mkIdent (Name.mkSimple s!"shiefSet_{r.name}")
          let bitT ← u64Lit (bitOf r)
          withEnableInfoTree false do
            if inlineSetters then
              elabCommand (← `(command|
                @[inline] def $setFn:ident (m : $mId) (v : $ty) : $mId :=
                  if m.$f == v then m else { m with $f:ident := v, dirty := m.dirty ||| $bitT }))
            else
              elabCommand (← `(command|
                def $setFn:ident (m : $mId) (v : $ty) : $mId :=
                  if m.$f == v then m else { m with $f:ident := v, dirty := m.dirty ||| $bitT }))
          withRef r.nameId do
            elabCommand (← `(command|
              @[macro_inline] def $(r.nameId):ident : Shief.Signal $mId $ty :=
                ⟨fun m => m.$f, $setFn⟩))

  for (vid, v, ty, _) in md0.vars do
    let f := mkIdent (fld "var_" v)
    let setFn := mkIdent (Name.mkSimple s!"shiefSetVar_{v}")
    let modFn := mkIdent (Name.mkSimple s!"shiefModVar_{v}")
    withEnableInfoTree false do
      if groupVars then
        if inlineSetters then
          elabCommand (← `(command|
            @[inline] def $setFn:ident (m : $mId) (x : $ty) : $mId :=
              let vs := m.vars; let m := { m with vars := default }
              { m with vars := { vs with $f:ident := x } }))
        else
          elabCommand (← `(command|
            def $setFn:ident (m : $mId) (x : $ty) : $mId :=
              let vs := m.vars; let m := { m with vars := default }
              { m with vars := { vs with $f:ident := x } }))
        elabCommand (← `(command|
          @[inline] def $modFn:ident (m : $mId) (g : $ty → $ty) : $mId :=
            let vs := m.vars; let m := { m with vars := default }
            let x := vs.$f; let vs := { vs with $f:ident := default }
            { m with vars := { vs with $f:ident := g x } }))
      else
        elabCommand (← `(command|
          @[inline] def $setFn:ident (m : $mId) (x : $ty) : $mId := { m with $f:ident := x }))
        elabCommand (← `(command|
          @[inline] def $modFn:ident (m : $mId) (g : $ty → $ty) : $mId :=
            let x := m.$f; let m := { m with $f:ident := default }
            { m with $f:ident := g x }))
    let readT ← if groupVars then `(fun m => m.vars.$f) else `(fun m => m.$f)
    withRef vid do
      elabCommand (← `(command|
        @[macro_inline] def $vid:ident : Shief.Var $mId $ty := ⟨$readT, $setFn, $modFn⟩))

  for (rid, rn) in md0.refs do
    let f := mkIdent (fld "ref_" rn)
    withRef rid do
      elabCommand (← `(command|
        @[macro_inline] def $rid:ident : Shief.Ref $mId := ⟨fun m => m.$f⟩))

  for e in events do
    let ctor := mkIdent (modelOutEvent e.name)
    withRef e.nameId do
      match e.payload with
      | none =>
        elabCommand (← `(command|
          @[macro_inline] def $(e.nameId):ident : Shief.UnitEmitter $mId :=
            ⟨fun m =>
              let ob := m.outbox; let m := { m with outbox := #[] }
              pure ((), { m with outbox := ob.push $ctor })⟩))
      | some ty =>
        elabCommand (← `(command|
          @[macro_inline] def $(e.nameId):ident : Shief.Emitter $mId $ty :=
            ⟨fun v m =>
              let ob := m.outbox; let m := { m with outbox := #[] }
              pure ((), { m with outbox := ob.push ($ctor v) })⟩))

  for cb in md0.callbacks do
    let ty ← match cb.payload with
      | some t => pure t
      | none => `(Unit)
    withRef cb.nameId do
      elabCommand (← `(command|
        @[inline] def $(cb.nameId):ident : Shief.Callback $ty := ⟨$(lit cb.tag)⟩))

  let sub ← u64Lit subBit
  for t in md0.tables do
    let tfName := fld "tbl_" t.name
    let tf := mkIdent tfName
    let colsTy := mkCIdent (t.rowTy ++ `Columns)
    let rowTy := mkCIdent t.rowTy
    let patIds : Array Term := mFieldNames.mapIdx fun i _ => mkIdent (Name.mkSimple s!"shiefF_{i}")
    let tdIdx := (mFieldNames.findIdx? (· == tfName)).get!
    let dirtyIdx := (mFieldNames.findIdx? (· == `dirty)).get!
    let tdPat := patIds[tdIdx]!
    let outVals : Array Term ← mFieldNames.mapIdxM fun i _ => do
      if i == tdIdx then `(shiefTd')
      else if i == dirtyIdx then `($(patIds[i]!) ||| $sub)
      else pure patIds[i]!
    let updFn := mkIdent (Name.mkSimple s!"shiefUpdate_{t.name}")
    withEnableInfoTree false do
      elabCommand (← `(command|
        @[inline] def $updFn:ident {α : Type}
            (f : Shief.Collection.TableData $colsTy → α × Shief.Collection.TableData $colsTy)
            (m : $mId) : α × $mId :=
          match m with
          | ⟨$[$patIds],*⟩ =>
            let (shiefRes, shiefTd') := f $tdPat
            (shiefRes, ⟨$[$outVals],*⟩)))
    withRef t.nameId do
      elabCommand (← `(command|
        @[macro_inline] def $(t.nameId):ident : Shief.Collection.ModelTable $mId $colsTy $rowTy :=
          { getData := fun m => m.$tf, update := $updFn }))
    for sf in t.schema.fields, k in [:t.schema.fields.size] do
      let ty := mkCIdent sf.ty
      let col := mkIdent sf.colName
      let fid := mkIdent (t.name ++ Name.mkSimple s!"{sf.name}✝field")
      let ns (n : String) : Ident := mkIdentFrom t.nameId (t.name ++ Name.mkSimple s!"{n}_{sf.name}")
      withEnableInfoTree false do
        elabCommand (← `(command|
          @[macro_inline] def $fid:ident : Shief.Collection.Field $colsTy $ty :=
            { col := fun c => c.$col, setCol := fun c x => { c with $col:ident := x }, bit := $(lit (1 <<< k)) }))
      withRef t.nameId do
        elabCommand (← `(command| @[inline] def $(ns "get"):ident (slot : Shief.Runtime.SlotId) : $am $ty :=
          Shief.Collection.ModelTable.get $(mkIdent t.name) $fid slot))
        elabCommand (← `(command| @[inline] def $(ns "set"):ident (slot : Shief.Runtime.SlotId) (v : $ty) : $am Unit :=
          Shief.Collection.ModelTable.set $(mkIdent t.name) $fid slot v))
        elabCommand (← `(command| @[inline] def $(ns "modify"):ident (slot : Shief.Runtime.SlotId) (g : $ty → $ty) : $am Unit :=
          Shief.Collection.ModelTable.modify $(mkIdent t.name) $fid slot g))

  let md : ModelDesc := {
    md0 with events, memoOrder, hasModelOut, groupVars, modelRs := rs
  }
  modifyEnv (shiefModelExt.modifyState · (·.push md))
  return md

@[command_elab shiefModelCmd]
def elabShiefModel : CommandElab := fun stx => do
  let `(command| shief_model where $clauses:shiefModelClause*) := stx
    | throwUnsupportedSyntax
  let fullName ← getCurrNamespace
  if fullName.isAnonymous then
    throwErrorAt stx "Shief: `shief_model` must be inside a `namespace <ComponentName>`"
  if (findModelDesc? (← getEnv) fullName).isSome then
    throwErrorAt stx s!"Shief: `shief_model` is already declared in '{fullName}'"
  let md0 ← parseModelClauses fullName stx clauses
  discard <| elabModelDesc md0

end Shief.Compiler
