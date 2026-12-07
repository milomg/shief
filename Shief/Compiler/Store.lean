/-
  Shief.Compiler.Store — value kinds and the `shief_store` row schema command.

    shief_store BenchRow where
      id : UInt32
      label : String

  generates `structure BenchRow`, an unboxed structure-of-arrays `BenchRow.Columns`
  (`UInt32 → UInt32Array`, `UInt64 → UInt64Array`, `Bool → UInt32Array`,
  `Float → FloatArray`, `String → Array String`), a `RowStore` instance, and records
  the schema in `shiefStoreExt` so components in any module can render it with `<For>`.
-/
import Lean
import Shief.Runtime.Types
import Shief.Collection

namespace Shief.Compiler

open Lean Elab Command Meta

/-- A row field. Its type is any type with `BEq` and `Inhabited`; `ty` names a constant
    that unfolds to it (`Row.f.shiefType`). -/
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

/-- Resolves `query` against the current namespace and its parents, then by unique short name. -/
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

declare_syntax_cat shiefStoreField
syntax withPosition(ident " : " colGt term) : shiefStoreField

syntax (name := shiefStoreDeclCmd)
  withPosition("shief_store " ident " where" (colGt shiefStoreField)+) : command

@[command_elab shiefStoreDeclCmd]
def elabShiefStoreDecl : CommandElab := fun stx => do
  let `(command| shief_store $storeIdent:ident where $fieldStxs:shiefStoreField*) := stx
    | throwUnsupportedSyntax
  let shortName := storeIdent.getId
  let fullName := (← getCurrNamespace) ++ shortName

  let mut fields : Array (Ident × Term) := #[]
  for fs in fieldStxs do
    let `(shiefStoreField| $fIdent:ident : $ty) := fs
      | throwErrorAt fs "Shief: invalid shief_store field declaration"
    if fields.any (·.1.getId == fIdent.getId) then
      throwErrorAt fIdent s!"Shief: duplicate field '{fIdent.getId}' in shief_store '{shortName}'"
    fields := fields.push (fIdent, ty)

  let rowFields ← fields.mapM fun (f, ty) =>
    `(Parser.Command.structSimpleBinder| $f:ident : $ty)
  elabCommand (← `(command|
    structure $storeIdent:ident where
      $[$rowFields]*
    deriving Inhabited, BEq))
  for (f, ty) in fields do
    elabCommand (← `(command| abbrev $(mkIdent (shortName ++ f.getId ++ `shiefType)):ident : Type := $ty))

  let colName (f : Ident) : Name := Name.mkSimple ("col_" ++ f.getId.toString)
  let colFields ← fields.mapM fun (f, ty) => do
    `(Parser.Command.structSimpleBinder| $(mkIdent (colName f)):ident : Shief.Collection.Columnar.Col $ty := default)
  let colsIdent := mkIdent (shortName ++ `Columns)
  elabCommand (← `(command|
    structure $colsIdent:ident where
      $[$colFields]*
    deriving Inhabited))

  -- Each destructures the columns, so every array stays exclusive
  let capId := mkIdent `cap
  let iId := mkIdent `i
  let colVars : Array Ident := fields.map (mkIdent <| colName ·.1)
  let rowVars : Array Ident := fields.map fun (f, _) => mkIdent (Name.mkSimple ("r_" ++ f.getId.toString))
  let tys := fields.map (·.2)
  let emptyVals ← tys.mapM fun ty => `((Shief.Collection.Columnar.empty $capId : Shief.Collection.Columnar.Col $ty))
  let pushVals ← (colVars.zip rowVars).mapM fun (c, r) => `(Shief.Collection.Columnar.push $c $r)
  let clearVals ← colVars.mapM fun c => `(Shief.Collection.Columnar.clear $c)
  let getVals ← (colVars.zip tys).mapM fun (c, ty) => `((Shief.Collection.Columnar.get (α := $ty) c.$c:ident $iId))
  -- writeRow: each field compared with the stored value; bit k set when field k changed
  let mut writeBody ← `((⟨$[$colVars],*⟩, bits))
  for c in colVars.reverse, r in rowVars.reverse, k in (List.range fields.size).reverse do
    writeBody ← `(let (($c), bits) :=
        if Shief.Collection.Columnar.get $c $iId == $r then ($c, bits)
        else (Shief.Collection.Columnar.set $c $iId $r, bits ||| $(Syntax.mkNumLit (toString (1 <<< k))))
      $writeBody)
  let ns := shortName ++ `Columns
  elabCommand (← `(command|
    @[inline] def $(mkIdent (ns ++ `empty)):ident ($capId : UInt32) : $colsIdent := ⟨$[$emptyVals],*⟩))
  elabCommand (← `(command|
    @[inline] def $(mkIdent (ns ++ `push)):ident (c : $colsIdent) (r : $storeIdent) : $colsIdent :=
      let ⟨$[$colVars],*⟩ := c
      let ⟨$[$rowVars],*⟩ := r
      ⟨$[$pushVals],*⟩))
  elabCommand (← `(command|
    @[inline] def $(mkIdent (ns ++ `clear)):ident (c : $colsIdent) : $colsIdent :=
      let ⟨$[$colVars],*⟩ := c
      ⟨$[$clearVals],*⟩))
  elabCommand (← `(command|
    @[inline] def $(mkIdent (ns ++ `getRow)):ident (c : @& $colsIdent) ($iId : UInt32) : $storeIdent :=
      ⟨$[$getVals],*⟩))
  elabCommand (← `(command|
    @[inline] def $(mkIdent (ns ++ `writeRow)):ident (c : $colsIdent) ($iId : UInt32) (r : $storeIdent) : $colsIdent × UInt32 :=
      let ⟨$[$colVars],*⟩ := c
      let ⟨$[$rowVars],*⟩ := r
      let bits : UInt32 := 0
      $writeBody))
  elabCommand (← `(command|
    instance : Shief.Collection.RowStore $colsIdent $storeIdent :=
      ⟨$(mkIdent (ns ++ `empty)), $(mkIdent (ns ++ `push)), $(mkIdent (ns ++ `clear)),
       $(mkIdent (ns ++ `getRow)), $(mkIdent (ns ++ `writeRow))⟩))

  modifyEnv (shiefStoreExt.addEntry · {
    fullName, shortName
    fields := fields.map fun (f, _) => { name := f.getId, ty := fullName ++ f.getId ++ `shiefType } })

end Shief.Compiler
