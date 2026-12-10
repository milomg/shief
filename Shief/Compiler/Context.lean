import Lean
import Shief.Component
import Shief.Compiler.Store
import Shief.Compiler.ViewAst

namespace Shief.Compiler

open Lean Elab Command Meta

/-- Full name rather than a hash, so it is unique. -/
def ctxIdOf (n : Name) : String := "✝".intercalate (n.components.map (·.toString (escape := false)))

def resolveContext (id : Ident) : CommandElabM CtxRef := do
  let fullName ← resolveGlobalConstNoOverload id
  pushConstInfo id fullName
  let ok ← liftTermElabM do
    let info ← getConstInfo fullName
    let ty ← whnfR info.type
    pure (ty.getAppFn.constName? == some ``Shief.Context)
  unless ok do
    throwErrorAt id s!"Shief: '{fullName}' is not a `Shief.Context` (declare with `def {id.getId} : Shief.Context T := ⟨default⟩`)"
  return { fullName, id := ctxIdOf fullName }

def ctxTyTerm (c : CtxRef) : CommandElabM Term :=
  `(Shief.Context.Ty $(mkCIdent c.fullName))

def ctxDefaultTerm (c : CtxRef) : CommandElabM Term :=
  `(Shief.Context.default $(mkCIdent c.fullName))

end Shief.Compiler
