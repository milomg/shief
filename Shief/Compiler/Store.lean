import Lean
import Shief.Runtime.Types
import Shief.Collection

namespace Shief.Compiler

open Lean Elab Command Meta

-- A row field; `ty` names a constant unfolding to its type (`Row.f.shiefType`).
structure StoreField where
  name : Name
  ty   : Name
  deriving BEq, Repr, Inhabited

def StoreField.colName (f : StoreField) : Name :=
  Name.mkSimple ("col_" ++ f.name.toString)

structure StoreSchema where
  fullName  : Name
  shortName : Name
  fields    : Array StoreField
  deriving BEq, Repr, Inhabited

def StoreSchema.findField? (s : StoreSchema) (fieldName : Name) : Option StoreField :=
  s.fields.find? (·.name == fieldName)

initialize shiefStoreExt : SimplePersistentEnvExtension StoreSchema (Array StoreSchema) ←
  registerSimplePersistentEnvExtension {
    addEntryFn    := fun s e => s.push e
    addImportedFn := fun ess => ess.foldl (· ++ ·) #[]
  }

def resolveIn {α : Type} (all : Array α) (fullName shortName : α → Name)
    (currNs query : Name) : Option α := Id.run do
  let mut ns := currNs
  repeat
    if let some x := all.find? (fullName · == ns ++ query) then return some x
    if ns.isAnonymous then break
    ns := ns.getPrefix
  match all.filter (shortName · == query) with
  | #[x] => some x
  | _ => none

def findStoreSchema? (env : Environment) (currNs query : Name) : Option StoreSchema :=
  resolveIn (shiefStoreExt.getState env) (·.fullName) (·.shortName) currNs query

def pushConstInfo (stx : Syntax) (declName : Name) : CommandElabM Unit := do
  liftTermElabM do
    let info ← getConstInfo declName
    let lvls := info.levelParams.map Level.param
    Elab.Term.addTermInfo' stx (mkConst declName lvls)

def resolveStoreSchema (rowId : Ident) : CommandElabM StoreSchema := do
  let fullName ← resolveGlobalConstNoOverload rowId
  pushConstInfo rowId fullName
  let some schema := (shiefStoreExt.getState (← getEnv)).find? (·.fullName == fullName)
    | throwErrorAt rowId s!"Shief: '{fullName}' does not derive `Shief.Store` (add `deriving Shief.Store`)"
  return schema

private def addStoreTypeAbbrev (n : Name) (v : Expr) : CommandElabM Unit := liftCoreM do
  addAndCompile <| .defnDecl (mkDefinitionValEx n [] (mkSort Level.one) v (.abbrev) .safe [n])
  setReducibilityStatus n .reducible

def mkStoreInstance (fullName : Name) : CommandElabM Unit := do
  let env ← getEnv
  unless isStructure env fullName do
    throwError "Shief: deriving Store needs a structure ('{fullName}' is not one)"
  let ctor := getStructureCtor env fullName
  if ctor.numParams != 0 then
    throwError "Shief: deriving Store does not support structures with parameters"
  let fieldNames := getStructureFields env fullName
  let fieldTypes ← liftTermElabM do
    forallTelescopeReducing ctor.type fun xs _ => do
      xs.mapM fun x => do instantiateMVars (← inferType x)
  let shortName := fullName.componentsRev.head!
  let mut storeFields : Array StoreField := #[]
  for f in fieldNames, tyExpr in fieldTypes do
    let tyConst := fullName ++ f ++ `shiefType
    addStoreTypeAbbrev tyConst tyExpr
    storeFields := storeFields.push { name := f, ty := tyConst }

  let storeIdent := mkCIdent fullName
  let colName (f : Name) : Name := Name.mkSimple ("col_" ++ f.toString)
  let colFields ← storeFields.mapM fun sf => do
    `(Parser.Command.structSimpleBinder| $(mkIdent (colName sf.name)):ident : Shief.Collection.Columnar.Col $(mkCIdent sf.ty) := default)
  let colsFull := fullName ++ `Columns
  -- Emit `Columns` and helpers at root-relative names so deriving works in any namespace
  let colsId := mkIdent (`_root_ ++ colsFull)
  withEnableInfoTree false do
    elabCommand (← `(command|
      structure $colsId:ident where
        $[$colFields]*
      deriving Inhabited))
    let colsC := mkCIdent colsFull
    let capId := mkIdent `cap
    let iId := mkIdent `i
    let colVars : Array Ident := storeFields.map (mkIdent <| colName ·.name)
    let rowVars : Array Ident := storeFields.map fun sf => mkIdent (Name.mkSimple ("r_" ++ sf.name.toString))
    let tys : Array Term := storeFields.map fun sf => mkCIdent sf.ty
    let emptyVals ← tys.mapM fun ty => `((Shief.Collection.Columnar.empty $capId : Shief.Collection.Columnar.Col $ty))
    let pushVals ← (colVars.zip rowVars).mapM fun (c, r) => `(Shief.Collection.Columnar.push $c $r)
    let clearVals ← colVars.mapM fun c => `(Shief.Collection.Columnar.clear $c)
    let getVals ← (colVars.zip tys).mapM fun (c, ty) => `((Shief.Collection.Columnar.get (α := $ty) c.$c:ident $iId))
    let mut writeBody ← `((⟨$[$colVars],*⟩, bits))
    for c in colVars.reverse, r in rowVars.reverse, k in (List.range storeFields.size).reverse do
      writeBody ← `(let (($c), bits) :=
          if Shief.Collection.Columnar.get $c $iId == $r then ($c, bits)
          else (Shief.Collection.Columnar.set $c $iId $r, bits ||| $(Syntax.mkNumLit (toString (1 <<< k))))
        $writeBody)
    let mkFn (fn : Name) : Ident := mkIdent (`_root_ ++ colsFull ++ fn)
    elabCommand (← `(command|
      @[inline] def $(mkFn `empty):ident ($capId : UInt32) : $colsC := ⟨$[$emptyVals],*⟩))
    elabCommand (← `(command|
      @[inline] def $(mkFn `push):ident (c : $colsC) (r : $storeIdent) : $colsC :=
        let ⟨$[$colVars],*⟩ := c
        let ⟨$[$rowVars],*⟩ := r
        ⟨$[$pushVals],*⟩))
    elabCommand (← `(command|
      @[inline] def $(mkFn `clear):ident (c : $colsC) : $colsC :=
        let ⟨$[$colVars],*⟩ := c
        ⟨$[$clearVals],*⟩))
    elabCommand (← `(command|
      @[inline] def $(mkFn `getRow):ident (c : @& $colsC) ($iId : UInt32) : $storeIdent :=
        ⟨$[$getVals],*⟩))
    elabCommand (← `(command|
      @[inline] def $(mkFn `writeRow):ident (c : $colsC) ($iId : UInt32) (r : $storeIdent) : $colsC × UInt32 :=
        let ⟨$[$colVars],*⟩ := c
        let ⟨$[$rowVars],*⟩ := r
        let bits : UInt32 := 0
        $writeBody))
    elabCommand (← `(command|
      instance : Shief.Collection.RowStore $colsC $storeIdent :=
        ⟨$(mkCIdent (colsFull ++ `empty)), $(mkCIdent (colsFull ++ `push)), $(mkCIdent (colsFull ++ `clear)),
         $(mkCIdent (colsFull ++ `getRow)), $(mkCIdent (colsFull ++ `writeRow))⟩))
    elabCommand (← `(command|
      instance : Shief.Store $storeIdent := ⟨$colsC⟩))

  modifyEnv (shiefStoreExt.addEntry · { fullName, shortName, fields := storeFields })

initialize
  registerDerivingHandler ``Shief.Store fun names => do
    for n in names do mkStoreInstance n
    return true

end Shief.Compiler
