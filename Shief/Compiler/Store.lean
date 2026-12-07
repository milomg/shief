/-
  Shief.Compiler.Store — `shief_store` MetaM Elaborator & Persistent Schema Registry

  Parses declarative row store definitions:
    shief_store BenchRow where
      id : UInt32
      label : String

  Generates purely unboxed SoA runtime structures referencing ONLY `Shief.Runtime.Types`
  and Lean core primitives (zero runtime `Lean.*` or `Shief.Compiler.*` references):
    - `structure <Name>` (`deriving Inhabited`)
    - `structure <Name>.Columns` (`UInt32 -> UInt32Array`, `UInt64 -> UInt64Array`,
      `Bool -> UInt32Array`, `Float -> FloatArray`, `String -> Array String`)
    - `<Name>.Columns.empty`, `<Name>.Columns.push`, `<Name>.Columns.clear` (FBIP-clean)
    - `<Name>.FieldBit.<field> : UInt64`
  and registers the row schema in `shiefStoreExt` for generic inspection by `shief_app`.
-/
import Lean
import Shief.Runtime.Types

namespace Shief.Compiler

open Lean Elab Command Meta

inductive FieldKind where
  | u32
  | u64
  | bool
  | f64
  | str
  deriving BEq, Repr, Inhabited

def FieldKind.parse (stx : Syntax) (tyName : Name) : CommandElabM FieldKind := do
  match tyName.getString! with
  | "UInt32" => return .u32
  | "UInt64" => return .u64
  | "Bool"   => return .bool
  | "Float"  => return .f64
  | "String" => return .str
  | other    =>
    throwErrorAt stx s!"Shief: unsupported shief_store field type '{other}' (expected UInt32, UInt64, Bool, Float, or String)"

def FieldKind.u32Words : FieldKind → Nat
  | .u32  => 1
  | .u64  => 2
  | .bool => 1
  | .f64  => 0
  | .str  => 2

def FieldKind.typeSyntax : FieldKind → Term
  | .u32  => mkIdent `UInt32
  | .u64  => mkIdent `UInt64
  | .bool => mkIdent `Bool
  | .f64  => mkIdent `Float
  | .str  => mkIdent `String

def FieldKind.colTypeSyntax : FieldKind → CommandElabM Term
  | .u32  => `(Shief.Runtime.UInt32Array)
  | .u64  => `(Shief.Runtime.UInt64Array)
  | .bool => `(Shief.Runtime.UInt32Array)
  | .f64  => `(FloatArray)
  | .str  => `(Array String)

def FieldKind.colDefaultSyntax : FieldKind → CommandElabM Term
  | .u32  => `(Shief.Runtime.UInt32Array.empty)
  | .u64  => `(Shief.Runtime.UInt64Array.empty)
  | .bool => `(Shief.Runtime.UInt32Array.empty)
  | .f64  => `(FloatArray.empty)
  | .str  => `(#[])

def FieldKind.colEmptyCapSyntax (capIdent : Ident) : FieldKind → CommandElabM Term
  | .u32  => `(Shief.Runtime.UInt32Array.mkEmpty $capIdent)
  | .u64  => `(Shief.Runtime.UInt64Array.mkEmpty $capIdent)
  | .bool => `(Shief.Runtime.UInt32Array.mkEmpty $capIdent)
  | .f64  => `(FloatArray.mkEmpty ($capIdent).toNat)
  | .str  => `(Array.mkEmpty ($capIdent).toNat)

def FieldKind.colPushSyntax (colVar : Ident) (valTerm : Term) : FieldKind → CommandElabM Term
  | .u32  => `(Shief.Runtime.UInt32Array.push $colVar $valTerm)
  | .u64  => `(Shief.Runtime.UInt64Array.push $colVar $valTerm)
  | .bool => `(Shief.Runtime.UInt32Array.push $colVar (if $valTerm then (1 : UInt32) else (0 : UInt32)))
  | .f64  => `(FloatArray.push $colVar $valTerm)
  | .str  => `(Array.push $colVar $valTerm)

def FieldKind.colClearSyntax (colVar : Ident) (clearStrFn : Ident) : FieldKind → CommandElabM Term
  | .u32  => `(Shief.Runtime.UInt32Array.clear $colVar)
  | .u64  => `(Shief.Runtime.UInt64Array.clear $colVar)
  | .bool => `(Shief.Runtime.UInt32Array.clear $colVar)
  | .f64  => `(FloatArray.empty)
  | .str  => `($clearStrFn $colVar)

structure StoreField where
  name : Name
  kind : FieldKind
  deriving BEq, Repr, Inhabited

def StoreField.colName (f : StoreField) : Name :=
  Name.mkSimple ("col_" ++ f.name.toString)

structure StoreSchema where
  fullName  : Name
  shortName : Name
  fields    : Array StoreField
  deriving BEq, Repr, Inhabited

def StoreSchema.findField? (s : StoreSchema) (fieldName : Name) : Option StoreField :=
  s.fields.find? (fun f => f.name == fieldName)

initialize shiefStoreExt : SimplePersistentEnvExtension StoreSchema (Array StoreSchema) ←
  registerSimplePersistentEnvExtension {
    addEntryFn    := fun s e => s.push e
    addImportedFn := fun ess => ess.foldl (fun acc es => acc ++ es) #[]
  }

def findStoreSchema? (env : Environment) (currNs : Name) (query : Name) : Option StoreSchema :=
  let all := shiefStoreExt.getState env
  let candidateFull := if currNs.isAnonymous then query else currNs ++ query
  match all.find? (fun s => s.fullName == query || s.fullName == candidateFull) with
  | some s => some s
  | none => all.find? (fun s => s.shortName == query)

declare_syntax_cat shiefStoreField
syntax ident " : " ident : shiefStoreField

syntax (name := shiefStoreDeclCmd)
  withPosition("shief_store " ident " where" (colGt shiefStoreField)+) : command

@[command_elab shiefStoreDeclCmd]
def elabShiefStoreDecl : CommandElab := fun stx => do
  match stx with
  | `(command| shief_store $storeIdent:ident where $fieldStxs:shiefStoreField*) =>
    let shortName := storeIdent.getId
    let currNs ← getCurrNamespace
    let fullName := currNs ++ shortName

    let mut fields : Array StoreField := #[]
    for fs in fieldStxs do
      match fs with
      | `(shiefStoreField| $fIdent:ident : $tyIdent:ident) =>
        let fName := fIdent.getId
        if fields.any (fun f => f.name == fName) then
          throwErrorAt fIdent s!"Shief: duplicate field '{fName}' in shief_store '{shortName}'"
        let kind ← FieldKind.parse tyIdent tyIdent.getId
        fields := fields.push { name := fName, kind }
      | _ => throwErrorAt fs "Shief: invalid shief_store field declaration"

    if fields.isEmpty then
      throwErrorAt stx s!"Shief: shief_store '{shortName}' must declare at least one field"

    -- 1. Generate `structure <Name> where ... deriving Inhabited`
    let mut rowFieldDecls : Array (TSyntax ``Parser.Command.structSimpleBinder) := #[]
    for f in fields do
      let fId := mkIdent f.name
      let fTy := f.kind.typeSyntax
      let binder ← `(Parser.Command.structSimpleBinder| $fId:ident : $fTy)
      rowFieldDecls := rowFieldDecls.push binder

    let rowStructCmd ← `(command|
      structure $storeIdent:ident where
        $[$rowFieldDecls]*
      deriving Inhabited
    )
    elabCommand rowStructCmd

    -- 2. Generate unboxed SoA `structure <Name>.Columns where ... deriving Inhabited`
    let colsName := shortName ++ `Columns
    let colsIdent := mkIdent colsName
    let mut colFieldDecls : Array (TSyntax ``Parser.Command.structSimpleBinder) := #[]
    for f in fields do
      let cId := mkIdent f.colName
      let cTy ← f.kind.colTypeSyntax
      let cDef ← f.kind.colDefaultSyntax
      let binder ← `(Parser.Command.structSimpleBinder| $cId:ident : $cTy := $cDef)
      colFieldDecls := colFieldDecls.push binder

    let colsStructCmd ← `(command|
      structure $colsIdent:ident where
        $[$colFieldDecls]*
      deriving Inhabited
    )
    elabCommand colsStructCmd

    -- 3. Generate helper `clearStrArr` (zero-boxing tail-recursive Array String clear)
    let clearStrIdent := mkIdent (colsName ++ `_clearStrArr)
    let hasStr := fields.any (fun f => f.kind == .str)
    if hasStr then
      let clearStrCmd ← `(command|
        private partial def $clearStrIdent:ident (a : Array String) : Array String :=
          if a.size == 0 then a else $clearStrIdent a.pop
      )
      elabCommand clearStrCmd

    -- 4. Generate `<Name>.Columns.empty (cap : UInt32 := 0) : <Name>.Columns`
    let emptyIdent := mkIdent (colsName ++ `empty)
    let capIdent := mkIdent `cap
    let mut emptyVals : Array Term := #[]
    for f in fields do
      let val ← f.kind.colEmptyCapSyntax capIdent
      emptyVals := emptyVals.push val

    let emptyCmd ← `(command|
      @[inline] def $emptyIdent:ident ($capIdent:ident : UInt32 := 0) : $colsIdent :=
        ⟨$[$emptyVals],*⟩
    )
    elabCommand emptyCmd

    -- 5. Generate FBIP-clean `<Name>.Columns.push (c : <Name>.Columns) (r : <Name>) : <Name>.Columns`
    let pushIdent := mkIdent (colsName ++ `push)
    let cParam := mkIdent `c
    let rParam := mkIdent `r
    let mut colVars : Array Term := #[]
    let mut rowVars : Array Term := #[]
    let mut pushVals : Array Term := #[]
    for f in fields do
      let cId := mkIdent f.colName
      let rId := mkIdent (Name.mkSimple ("r_" ++ f.name.toString))
      colVars := colVars.push cId
      rowVars := rowVars.push rId
      let pushed ← f.kind.colPushSyntax cId rId
      pushVals := pushVals.push pushed

    let pushCmd ← `(command|
      @[inline] def $pushIdent:ident ($cParam:ident : $colsIdent) ($rParam:ident : $storeIdent) : $colsIdent :=
        let ⟨$[$colVars],*⟩ := $cParam
        let ⟨$[$rowVars],*⟩ := $rParam
        ⟨$[$pushVals],*⟩
    )
    elabCommand pushCmd

    -- 6. Generate FBIP-clean `<Name>.Columns.clear (c : <Name>.Columns) : <Name>.Columns`
    let clearIdent := mkIdent (colsName ++ `clear)
    let mut clearVals : Array Term := #[]
    for f in fields do
      let cId := mkIdent f.colName
      let cleared ← f.kind.colClearSyntax cId clearStrIdent
      clearVals := clearVals.push cleared

    let clearCmd ← `(command|
      @[inline] def $clearIdent:ident ($cParam:ident : $colsIdent) : $colsIdent :=
        let ⟨$[$colVars],*⟩ := $cParam
        ⟨$[$clearVals],*⟩
    )
    elabCommand clearCmd

    -- 7. Generate `<Name>.FieldBit.<field> : UInt64`
    let fbNs := shortName ++ `FieldBit
    let mut bitIdx : Nat := 0
    for f in fields do
      let fbIdent := mkIdent (fbNs ++ f.name)
      let shiftLit : TSyntax `num := Syntax.mkNumLit (toString bitIdx)
      let fbCmd ← `(command| def $fbIdent:ident : UInt64 := (1 : UInt64) <<< $shiftLit)
      elabCommand fbCmd
      bitIdx := bitIdx + 1

    -- 8. Register schema in persistent EnvironmentExtension
    let schema : StoreSchema := { fullName, shortName, fields }
    modifyEnv fun env => shiefStoreExt.addEntry env schema
  | _ => throwUnsupportedSyntax

end Shief.Compiler
