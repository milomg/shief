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

/-- Scalar kinds allowed for signals, memos, props, event payloads and row fields. -/
inductive ValKind where
  | u32 | i32 | u64 | bool | f64 | str
  deriving BEq, Repr, Inhabited

def ValKind.ofName? : Name → Option ValKind
  | ``UInt32 => some .u32
  | ``Int32  => some .i32
  | ``UInt64 => some .u64
  | ``Bool   => some .bool
  | ``Float  => some .f64
  | ``String => some .str
  | _ => none

def ValKind.parse (stx : Syntax) (tyName : Name) : CommandElabM ValKind := do
  let some k := ValKind.ofName? tyName
    | throwErrorAt stx s!"Shief: unsupported type '{tyName}' (expected UInt32, Int32, UInt64, Bool, Float, or String)"
  return k

def ValKind.fromExprType? (e : Expr) : Option ValKind :=
  match e.getAppFn with
  | .const nm _ => ValKind.ofName? nm
  | _ => none

def ValKind.typeName : ValKind → Name
  | .u32 => ``UInt32 | .i32 => ``Int32 | .u64 => ``UInt64
  | .bool => ``Bool | .f64 => ``Float | .str => ``String

def ValKind.typeSyntax (k : ValKind) : Term := mkIdent k.typeName
def ValKind.typeExpr (k : ValKind) : Expr := mkConst k.typeName

/-- Column type in `<Row>.Columns`. -/
def ValKind.colTypeSyntax : ValKind → CommandElabM Term
  | .u32 | .bool | .i32 => `(Shief.Runtime.UInt32Array)
  | .u64  => `(Shief.Runtime.UInt64Array)
  | .f64  => `(FloatArray)
  | .str  => `(Array String)

/-- `u32` words a row field occupies in a `MOUNT_LIST_BATCH` record (floats travel separately). -/
def ValKind.u32Words : ValKind → Nat
  | .u32 | .i32 | .bool => 1
  | .u64 | .str => 2
  | .f64 => 0

structure StoreField where
  name : Name
  kind : ValKind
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
syntax ident " : " ident : shiefStoreField

syntax (name := shiefStoreDeclCmd)
  withPosition("shief_store " ident " where" (colGt shiefStoreField)+) : command

@[command_elab shiefStoreDeclCmd]
def elabShiefStoreDecl : CommandElab := fun stx => do
  let `(command| shief_store $storeIdent:ident where $fieldStxs:shiefStoreField*) := stx
    | throwUnsupportedSyntax
  let shortName := storeIdent.getId
  let fullName := (← getCurrNamespace) ++ shortName

  let mut fields : Array StoreField := #[]
  for fs in fieldStxs do
    let `(shiefStoreField| $fIdent:ident : $tyIdent:ident) := fs
      | throwErrorAt fs "Shief: invalid shief_store field declaration"
    if fields.any (·.name == fIdent.getId) then
      throwErrorAt fIdent s!"Shief: duplicate field '{fIdent.getId}' in shief_store '{shortName}'"
    let kind ← ValKind.parse tyIdent (← resolveGlobalConstNoOverload tyIdent)
    if kind == .i32 then
      throwErrorAt tyIdent "Shief: Int32 row fields are not supported yet"
    fields := fields.push { name := fIdent.getId, kind }

  let rowFields ← fields.mapM fun f =>
    `(Parser.Command.structSimpleBinder| $(mkIdent f.name):ident : $(f.kind.typeSyntax))
  elabCommand (← `(command|
    structure $storeIdent:ident where
      $[$rowFields]*
    deriving Inhabited))

  let colFields ← fields.mapM fun f => do
    `(Parser.Command.structSimpleBinder| $(mkIdent f.colName):ident : $(← f.kind.colTypeSyntax) := default)
  let colsIdent := mkIdent (shortName ++ `Columns)
  elabCommand (← `(command|
    structure $colsIdent:ident where
      $[$colFields]*
    deriving Inhabited))

  -- empty / push / clear, each destructuring the columns so every array stays exclusive
  let capId := mkIdent `cap
  let colVars : Array Term := fields.map (mkIdent ·.colName)
  let rowVars : Array Term := fields.map fun f => mkIdent (Name.mkSimple ("r_" ++ f.name.toString))
  let mut emptyVals : Array Term := #[]
  let mut pushVals : Array Term := #[]
  let mut clearVals : Array Term := #[]
  for f in fields, c in colVars, r in rowVars do
    match f.kind with
    | .u32 | .i32 =>
      emptyVals := emptyVals.push (← `(Shief.Runtime.UInt32Array.mkEmpty $capId))
      pushVals := pushVals.push (← `(Shief.Runtime.UInt32Array.push $c $r))
      clearVals := clearVals.push (← `(Shief.Runtime.UInt32Array.clear $c))
    | .bool =>
      emptyVals := emptyVals.push (← `(Shief.Runtime.UInt32Array.mkEmpty $capId))
      pushVals := pushVals.push (← `(Shief.Runtime.UInt32Array.push $c (if $r then 1 else 0)))
      clearVals := clearVals.push (← `(Shief.Runtime.UInt32Array.clear $c))
    | .u64 =>
      emptyVals := emptyVals.push (← `(Shief.Runtime.UInt64Array.mkEmpty $capId))
      pushVals := pushVals.push (← `(Shief.Runtime.UInt64Array.push $c $r))
      clearVals := clearVals.push (← `(Shief.Runtime.UInt64Array.clear $c))
    | .f64 =>
      emptyVals := emptyVals.push (← `(FloatArray.emptyWithCapacity ($capId).toNat))
      pushVals := pushVals.push (← `(FloatArray.push $c $r))
      clearVals := clearVals.push (← `(FloatArray.empty))
    | .str =>
      emptyVals := emptyVals.push (← `(Array.mkEmpty ($capId).toNat))
      pushVals := pushVals.push (← `(Array.push $c $r))
      clearVals := clearVals.push (← `(Shief.Collection.clearArray $c))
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
  let getVals ← fields.mapM fun f => do
    `((Shief.Collection.Column.get (α := $(f.kind.typeSyntax)) c.$(mkIdent f.colName) i))
  elabCommand (← `(command|
    @[inline] def $(mkIdent (ns ++ `get)):ident (c : @& $colsIdent) (i : UInt32) : $storeIdent := ⟨$[$getVals],*⟩))
  elabCommand (← `(command|
    instance : Shief.Collection.RowStore $colsIdent $storeIdent :=
      ⟨$(mkIdent (ns ++ `empty)), $(mkIdent (ns ++ `push)), $(mkIdent (ns ++ `clear)), $(mkIdent (ns ++ `get))⟩))

  modifyEnv (shiefStoreExt.addEntry · { fullName, shortName, fields })

end Shief.Compiler
