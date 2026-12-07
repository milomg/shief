/-
  Shief.Compiler — Compile-Time `MetaM` Zero-Runtime Compiler Umbrella

  Import this module in declarative Shief app files (`shief_store` + `shief_app` + `view { ... }`).
  All macro elaboration and JS manifest emission happen strictly at compile time;
  generated app declarations reference ONLY `Shief.Runtime.Types`, `Shief.Runtime.OpBuf`,
  and `Shief.Collection` so ZERO `Lean` / `MetaM` code enters the `.wasm` binary.
-/
import Shief.Compiler.Store
import Shief.Compiler.ViewAst
import Shief.Compiler.ManifestEmit
import Shief.Compiler.Context
import Shief.Compiler.Host
import Shief.Compiler.Component
import Shief.Std
