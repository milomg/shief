/-
  Shief.Compiler.Context — `shief_context zoom : Float := 1.0`: values a component provides
  to its subtree. Read with `context zoom`, supplied with `provide zoom := expr`; threaded as
  a hidden prop. A write travels to the nearest provider (applied if its expr is a signal).
-/
import Lean
import Shief.Compiler.Store
import Shief.Compiler.ViewAst

namespace Shief.Compiler

open Lean Elab Command

structure CtxDecl where
  ref       : CtxRef
  shortName : Name
  default   : Name
  deriving Inhabited

initialize shiefCtxExt : SimplePersistentEnvExtension CtxDecl (Array CtxDecl) ←
  registerSimplePersistentEnvExtension {
    addEntryFn    := fun s e => s.push e
    addImportedFn := fun ess => ess.foldl (· ++ ·) #[]
  }

def findCtx? (env : Environment) (currNs query : Name) : Option CtxDecl :=
  resolveIn (shiefCtxExt.getState env) (·.ref.fullName) (·.shortName) currNs query

/-- A context's id: its full name, as one identifier-safe string (unique, unlike a hash). -/
def ctxIdOf (n : Name) : String := "✝".intercalate (n.components.map (·.toString (escape := false)))

syntax (name := shiefContextCmd) "shief_context " ident " : " term " := " term : command

@[command_elab shiefContextCmd]
def elabShiefContext : CommandElab := fun stx => do
  let `(command| shief_context $x:ident : $ty := $e) := stx | throwUnsupportedSyntax
  let fullName := (← getCurrNamespace) ++ x.getId
  let tyId := mkIdent (x.getId ++ `shiefType)
  let defId := mkIdent (x.getId ++ `shiefDefault)
  elabCommand (← `(command| abbrev $tyId:ident : Type := $ty))
  elabCommand (← `(command| def $defId:ident : $tyId := $e))
  modifyEnv (shiefCtxExt.addEntry · {
    ref := { fullName, ty := fullName ++ `shiefType, id := ctxIdOf fullName }
    shortName := x.getId
    default := fullName ++ `shiefDefault })

end Shief.Compiler
