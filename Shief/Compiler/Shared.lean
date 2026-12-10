import Lean
import Shief.Component
import Shief.Runtime.Shared
import Shief.Compiler.Store
import Shief.Compiler.ViewAst

namespace Shief.Compiler

open Lean Elab Command Term Meta

structure SharedFieldDecl where
  name     : Name
  tyConst  : Name
  field    : Name
  isSignal : Bool
  deriving Inhabited

structure SharedDecl where
  fullName  : Name
  shortName : Name
  fields    : Array SharedFieldDecl
  deriving Inhabited

initialize shiefSharedExt : SimplePersistentEnvExtension SharedDecl (Array SharedDecl) ←
  registerSimplePersistentEnvExtension {
    addEntryFn    := fun s e => s.push e
    addImportedFn := fun ess => ess.foldl (· ++ ·) #[]
  }

def resolveShared (id : Ident) : CommandElabM SharedDecl := do
  let fullName ← resolveGlobalConstNoOverload id
  pushConstInfo id fullName
  let some sd := (shiefSharedExt.getState (← getEnv)).find? (·.fullName == fullName)
    | throwErrorAt id s!"Shief: '{fullName}' is not a `shief_shared` store"
  return sd

declare_syntax_cat shiefSharedClause (behavior := both)
syntax "signal " ident " : " term " := " term : shiefSharedClause
syntax "memo "   ident " : " term " := " term : shiefSharedClause
syntax &"var" ident " : " term " := " term : shiefSharedClause

syntax (name := shiefSharedCmd)
  "shief_shared" " where" ppLine withPosition((colGe shiefSharedClause)+) : command

private def sLit (n : Nat) : Term := ⟨Syntax.mkNumLit (toString n)⟩
private def sU64 (n : UInt64) : CommandElabM Term := `(($(sLit n.toNat) : UInt64))
private def sFld (pfx : String) (n : Name) : Name := Name.mkSimple (pfx ++ n.toString)

@[command_elab shiefSharedCmd]
def elabShiefShared : CommandElab := fun stx => do
  let `(command| shief_shared where $clauses:shiefSharedClause*) := stx
    | throwUnsupportedSyntax
  let fullName ← getCurrNamespace
  if fullName.isAnonymous then
    throwErrorAt stx "Shief: `shief_shared` must be inside a `namespace <StoreName>`"
  let short := fullName.componentsRev.head!
  let mut sigs : Array (Ident × Term × Term × Nat) := #[]
  let mut memos : Array (Ident × Term × Term × Nat) := #[]
  let mut vars : Array (Ident × Term × Term) := #[]
  let mut names : Array Name := #[]
  for cl in clauses do
    let fresh (x : Ident) (ns : Array Name) : CommandElabM (Array Name) := do
      if ns.contains x.getId then throwErrorAt x s!"Shief: duplicate '{x.getId}' in shief_shared"
      return ns.push x.getId
    match cl with
    | `(shiefSharedClause| signal $x:ident : $ty := $e) =>
      names ← fresh x names
      sigs := sigs.push (x, ty, e, sigs.size)
    | `(shiefSharedClause| memo $x:ident : $ty := $e) =>
      names ← fresh x names
      memos := memos.push (x, ty, e, 0)
    | `(shiefSharedClause| var $x:ident : $ty := $e) =>
      names ← fresh x names
      vars := vars.push (x, ty, e)
    | _ => throwErrorAt cl "Shief: invalid shief_shared clause"
  let sigCount := sigs.size
  memos := memos.mapIdx fun i (x, ty, e, _) => (x, ty, e, sigCount + i)
  let bitOf (b : Nat) : UInt64 := (1 : UInt64) <<< (min b 62).toUInt64
  let mut memoOrder : Array (Ident × Term × Term × Nat) := #[]
  let mut pending := memos
  while !pending.isEmpty do
    let ready := pending.filter fun (_, _, e, _) =>
      let ids := collectSyntaxIdents e.raw
      pending.all fun (mx, _, _, mb) => !ids.contains mx.getId || memoOrder.any (·.2.2.2 == mb)
    if ready.isEmpty then
      throwErrorAt stx s!"Shief: cyclic memo dependency in shief_shared '{short}'"
    memoOrder := memoOrder ++ ready
    pending := pending.filter fun m => !ready.any (·.1.getId == m.1.getId)
  let allRs : Array (Ident × Name × Nat) :=
    sigs.map (fun (x, _, _, b) => (x, sFld "sig_" x.getId, b)) ++
    memos.map (fun (x, _, _, b) => (x, sFld "memo_" x.getId, b))
  let depMaskOf (e : Term) : UInt64 :=
    let ids := collectSyntaxIdents e.raw
    allRs.foldl (fun m (x, _, b) => if ids.contains x.getId then m ||| bitOf b else m) 0
  let withRs (rtT : Term) (e : Term) : CommandElabM Term := do
    let ids := collectSyntaxIdents e.raw
    allRs.foldrM (init := e) fun (x, f, _) acc =>
      if ids.contains x.getId then `(let $x:ident := ($rtT).$(mkIdent f); $acc) else pure acc

  withRef stx[0] do
    elabCommand (← `(command| def $(mkIdent (`_root_ ++ fullName)):ident : Shief.SharedMarker := {}))

  let mut fieldDecls : Array SharedFieldDecl := #[]
  for (x, ty, _, _) in sigs do
    let tyName := Name.mkSimple s!"shiefTy_{x.getId}"
    withEnableInfoTree false do
      elabCommand (← `(command| abbrev $(mkIdent tyName):ident : Type := $ty))
    fieldDecls := fieldDecls.push { name := x.getId, tyConst := fullName ++ tyName,
                                    field := sFld "sig_" x.getId, isSignal := true }
  for (x, ty, _, _) in memos do
    let tyName := Name.mkSimple s!"shiefTy_{x.getId}"
    withEnableInfoTree false do
      elabCommand (← `(command| abbrev $(mkIdent tyName):ident : Type := $ty))
    fieldDecls := fieldDecls.push { name := x.getId, tyConst := fullName ++ tyName,
                                    field := sFld "memo_" x.getId, isSignal := false }

  let mut sFields : Array (TSyntax ``Parser.Command.structSimpleBinder) := #[
    ← `(Parser.Command.structSimpleBinder| version : UInt64 := 1),
    ← `(Parser.Command.structSimpleBinder| dirty   : UInt64 := 0)]
  for (x, ty, _, _) in sigs do
    sFields := sFields.push (← `(Parser.Command.structSimpleBinder| $(mkIdent (sFld "sig_" x.getId)):ident : $ty := default))
  for (x, ty, _, _) in memos do
    sFields := sFields.push (← `(Parser.Command.structSimpleBinder| $(mkIdent (sFld "memo_" x.getId)):ident : $ty := default))
  for (x, ty, _) in vars do
    sFields := sFields.push (← `(Parser.Command.structSimpleBinder| $(mkIdent (sFld "var_" x.getId)):ident : $ty := default))
  let stId := mkIdent `State
  withEnableInfoTree false do
    elabCommand (← `(command| structure $stId:ident where $[$sFields]* deriving Inhabited))

  let mut initLets : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
  for (x, ty, e, _) in sigs do
    initLets := initLets.push (← `(Lean.Parser.Term.doSeqItem| let $x:ident : $ty := $e))
  for (x, ty, e, _) in memoOrder do
    initLets := initLets.push (← `(Lean.Parser.Term.doSeqItem| let $x:ident : $ty := $e))
  let mut initVals : Array Term := #[← `(1), ← `(0)]
  for (x, _, _, _) in sigs do initVals := initVals.push (mkIdent x.getId)
  for (x, _, _, _) in memos do initVals := initVals.push (mkIdent x.getId)
  for (_, ty, e) in vars do initVals := initVals.push (← `(($e : $ty)))
  elabCommand (← `(command|
    def $(mkIdent `initState):ident : $stId := Id.run do
      $[$initLets]*
      return ⟨$[$initVals],*⟩))
  withEnableInfoTree false do
    elabCommand (← `(command|
      initialize $(mkIdent `ref):ident : IO.Ref $stId ← IO.mkRef $(mkIdent `initState)))

    let cur := mkIdent `cur
    let mut flItems : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
    for (x, ty, e, b) in memoOrder do
      let dm := depMaskOf e
      if dm == 0 then continue
      let f := mkIdent (sFld "memo_" x.getId)
      let mb ← sU64 (bitOf b)
      let body ← withRs cur e
      flItems := flItems.push (← `(Lean.Parser.Term.doSeqItem|
        if (mask &&& $(← sU64 dm)) != 0 then
          let v : $ty := $body
          if v != ($cur).$f then
            $cur:ident := { $cur with $f:ident := v }
            mask := mask ||| $mb))
    elabCommand (← `(command|
      def $(mkIdent `shiefFlush):ident : BaseIO Unit := do
        let rt ← ST.Ref.swap $(mkIdent `ref) default
        if rt.dirty == 0 then
          ST.Ref.set $(mkIdent `ref) rt
        else
          let mut $cur:ident := rt
          let mut mask := rt.dirty
          $[$flItems]*
          ST.Ref.set $(mkIdent `ref) { $cur with dirty := 0 }))

  let hasMemos := !memos.isEmpty
  for (x, ty, _, b) in sigs do
    let f := mkIdent (sFld "sig_" x.getId)
    let bitT ← sU64 (bitOf b)
    let sched ← if hasMemos then
        `(if wasClean then Shief.Shared.scheduleFlush $(mkIdent `shiefFlush) else pure ())
      else `(pure ())
    let setFn := mkIdent (Name.mkSimple s!"shiefSet_{x.getId}")
    withEnableInfoTree false do
      elabCommand (← `(command|
        def $setFn:ident (v : $ty) : BaseIO Unit := do
          let rt ← ST.Ref.swap $(mkIdent `ref) default
          if rt.$f == v then
            ST.Ref.set $(mkIdent `ref) rt
          else
            let wasClean := rt.dirty == 0
            let gv ← Shief.Shared.bumpGlobal
            ST.Ref.set $(mkIdent `ref) { rt with $f:ident := v, version := gv, dirty := rt.dirty ||| $bitT }
            $sched:term))
    withRef x do
      elabCommand (← `(command|
        @[macro_inline] def $x:ident : Shief.SharedSignal $ty := {
          get := do return (← ST.Ref.get $(mkIdent `ref)).$f
          set := $setFn
          modify := fun g => do
            let v := (← ST.Ref.get $(mkIdent `ref)).$f
            ($setFn:ident (g v))
        }))
  for (x, ty, _, _) in memos do
    let f := mkIdent (sFld "memo_" x.getId)
    let flId := mkIdent `shiefFlush
    withRef x do
      elabCommand (← `(command|
        @[macro_inline] def $x:ident : Shief.SharedMemo $ty := {
          get := do ($flId:ident); return (← ST.Ref.get $(mkIdent `ref)).$f
        }))
  for (x, ty, _) in vars do
    let f := mkIdent (sFld "var_" x.getId)
    withRef x do
      elabCommand (← `(command|
        @[macro_inline] def $x:ident : Shief.SharedVar $ty := {
          get := do return (← ST.Ref.get $(mkIdent `ref)).$f
          set := fun v => do
            let rt ← ST.Ref.swap $(mkIdent `ref) default
            ST.Ref.set $(mkIdent `ref) { rt with $f:ident := v }
          modify := fun g => do
            let rt ← ST.Ref.swap $(mkIdent `ref) default
            let v := rt.$f
            let rt := { rt with $f:ident := default }
            ST.Ref.set $(mkIdent `ref) { rt with $f:ident := g v }
        }))
  modifyEnv (shiefSharedExt.addEntry · { fullName, shortName := short, fields := fieldDecls })

end Shief.Compiler
