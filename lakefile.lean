import Lake
open Lake DSL System

package shief where
  version := v!"0.1.0"

/-- The bridge built for this machine (`native.c` includes `shief_bridge.c`). It is linked into
Shief's precompiled library so `#preview` can run apps in the Lean server. -/
target native pkg : FilePath := do
  let src := pkg.dir / "c" / "src"
  let bridge ← computeTrace (TextFilePath.mk (src / "shief_bridge.c"))
  buildO (pkg.buildDir / "c" / "native.o") (← inputTextFile (src / "native.c"))
    #["-I", (← getLeanIncludeDir).toString] #["-fPIC", "-O2", "-Wno-unknown-attributes",
      "-Wno-ignored-attributes", "-Wno-pointer-to-int-cast"] "cc" (return (← getLeanTrace).mix bridge)

-- Before the libraries in ".": on a case-insensitive disk ./Examples is ./examples, and the
-- editor would look for Examples.* sources there.
lean_lib Examples where
  srcDir := "examples"
  globs := #[.submodules `Examples]

lean_lib TestApps where
  srcDir := "test"
  globs := #[.submodules `TestApps]

@[default_target]
lean_lib Shief where
  precompileLibrary := true
  moreLinkObjs := #[`@/native]

lean_lib ShiefTools

lean_lib ShiefStudio where
  precompileLibrary := true

lean_exe shief where
  root := `ShiefTools.Main
