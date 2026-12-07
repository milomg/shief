/-
  Shief.Compiler.Context — `shief_context`: values a component provides to its whole subtree.

    shief_context zoom : Float := 1.0

  A component reads it with the clause `context zoom` (then `zoom` is a reactive name, and
  `zoom.get` / `zoom.set v` work in actions) and an ancestor supplies it with
  `provide zoom := expr`. Components in between need not mention it: the compiler threads
  it through as a hidden prop. With no provider the default is used. A write
  (`zoom.set v`) travels up to the nearest provider, which applies it when its
  expression is a bare signal name and otherwise ignores it.
-/
import Lean
import Shief.Compiler.Store
import Shief.Compiler.ViewAst

namespace Shief.Compiler

open Lean Elab Command

structure CtxDecl where
  ref       : CtxRef
  shortName : Name
  /-- Constant holding the default value. -/
  default   : Name
  deriving Inhabited

initialize shiefCtxExt : SimplePersistentEnvExtension CtxDecl (Array CtxDecl) ←
  registerSimplePersistentEnvExtension {
    addEntryFn    := fun s e => s.push e
    addImportedFn := fun ess => ess.foldl (· ++ ·) #[]
  }

def findCtx? (env : Environment) (currNs query : Name) : Option CtxDecl :=
  resolveIn (shiefCtxExt.getState env) (·.ref.fullName) (·.shortName) currNs query

/-- Context ids have the high bit set so they never collide with event tags. -/
def ctxIdOf (n : Name) : Nat := (n.hash.toUInt32 ||| 0x80000000).toNat

syntax (name := shiefContextCmd) "shief_context " ident " : " ident " := " term : command

@[command_elab shiefContextCmd]
def elabShiefContext : CommandElab := fun stx => do
  let `(command| shief_context $x:ident : $ty:ident := $e) := stx | throwUnsupportedSyntax
  let kind ← ValKind.parse ty (← resolveGlobalConstNoOverload ty)
  unless kind == .u32 || kind == .bool || kind == .f64 || kind == .str do
    throwErrorAt ty "Shief: contexts must be UInt32, Bool, Float or String"
  let fullName := (← getCurrNamespace) ++ x.getId
  let defId := mkIdent (x.getId ++ `shiefDefault)
  elabCommand (← `(command| def $defId:ident : $ty := $e))
  modifyEnv (shiefCtxExt.addEntry · {
    ref := { fullName, kind, id := ctxIdOf fullName }
    shortName := x.getId
    default := fullName ++ `shiefDefault })

end Shief.Compiler
