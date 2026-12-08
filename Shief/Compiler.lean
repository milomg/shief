/-
  Shief.Compiler — compile-time umbrella. Macros and manifest emission run at compile time;
  generated code references only `Runtime.Types`, `Runtime.OpBuf` and `Collection`.
-/
import Shief.Compiler.Store
import Shief.Compiler.ViewAst
import Shief.Compiler.ManifestEmit
import Shief.Compiler.Context
import Shief.Compiler.Host
import Shief.Compiler.Component
import Shief.Std
