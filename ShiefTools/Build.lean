import Std.Data.HashMap

namespace Shief.Build

structure Target where
  appMod  : String
  outWasm : System.FilePath
  deriving Repr

structure BuildResult where
  appMod        : String
  outWasm       : System.FilePath
  rawBytes      : Nat
  gzipBytes     : Nat

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def padRight (s : String) (w : Nat) : String :=
  if s.length >= w then s else s ++ String.ofList (List.replicate (w - s.length) ' ')

private def fmtKB (bytes : Nat) : String :=
  let hundredths := (bytes * 100 + 512) / 1024
  let whole := hundredths / 100
  let frac := hundredths % 100
  let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
  s!"{whole}.{fracStr} KB"

private def runCmd (cmd : String) (args : Array String) (quiet := false) : IO Unit := do
  let argStr := String.intercalate " " args.toList
  if quiet then
    let out ← IO.Process.output { cmd, args }
    if out.exitCode != 0 then
      throw <| IO.userError s!"{cmd} {argStr}\n{out.stdout}{out.stderr}"
    return
  IO.println s!"+ {cmd} {argStr}"
  let child ← IO.Process.spawn {
    cmd := cmd
    args := args
    stdin := .inherit
    stdout := .inherit
    stderr := .inherit
  }
  let code ← child.wait
  if code != 0 then
    throw <| IO.userError s!"Command failed with exit code {code}: {cmd} {argStr}"

private def stepKey (inputs : Array String) (flags : Array String) : UInt64 :=
  inputs.foldl (fun h s => mixHash h (hash s)) (hash (String.intercalate " " flags.toList))

private def keyPath (out : System.FilePath) : System.FilePath :=
  ⟨out.toString ++ ".key"⟩

private def upToDate (out : System.FilePath) (key : UInt64) : IO Bool := do
  unless (← out.pathExists) && (← (keyPath out).pathExists) do return false
  return (← IO.FS.readFile (keyPath out)).trimAscii.toString == toString key

/-- Force-included into every unit (see the header), so its text is part of each compile key -/
private def rcHeader : System.FilePath := "c/src/shief_rc.h"

private def compileC (flags : Array String) (src obj : System.FilePath) (quiet : Bool)
    : IO (UInt64 × Bool) := do
  let key := stepKey #[← IO.FS.readFile src, ← IO.FS.readFile rcHeader] flags
  if ← upToDate obj key then return (key, false)
  runCmd "zig" (flags ++ #["-c", src.toString, "-o", obj.toString]) quiet
  IO.FS.writeFile (keyPath obj) (toString key)
  return (key, true)

private def mangleModule (m : String) : String :=
  "_".intercalate ((m.splitOn ".").map (·.replace "_" "__"))

private def coreCacheDir (sysroot : System.FilePath) : System.FilePath :=
  ".lake/build/wasm_core" / (sysroot.fileName.getD "toolchain")

private def coreSymbolIndex (sysroot : System.FilePath) : IO (Std.HashMap String String) := do
  let cache := coreCacheDir sysroot / "symbols.txt"
  unless ← cache.pathExists do
    let srcRoot := sysroot / "src" / "lean"
    let mut byInit : Std.HashMap String String := {}
    for top in #["Init", "Std", "Lean"] do
      for p in ← (srcRoot / top).walkDir do
        if p.extension == some "lean" then
          let rel := ((p.withExtension "").toString.drop (srcRoot.toString.length + 1)).toString
          let m := ".".intercalate (rel.splitOn "/")
          byInit := byInit.insert ("initialize_" ++ mangleModule m) m
    let libs : Array String := #["libInit.a", "libStd.a", "libLean.a"].map fun (l : String) =>
      (sysroot / "lib" / "lean" / l).toString
    let out ← IO.Process.output { cmd := "nm", args := #["-A", "-g", "--defined-only"] ++ libs }
    if out.exitCode != 0 then
      throw <| IO.userError s!"`nm` failed on the toolchain's archives: {out.stderr}"
    let strip (sym : String) : String :=
      if System.Platform.isOSX && sym.startsWith "_" then (sym.drop 1).toString else sym
    let mut lines : Array String := #[]
    let mut member := ""
    let mut group : Array String := #[]
    let flush (group : Array String) (lines : Array String) : Array String :=
      match group.find? byInit.contains with
      | some i => group.foldl (fun acc sym => acc.push s!"{sym} {byInit.get! i}") lines
      | none => lines
    for line in out.stdout.splitOn "\n" do
      let ws := (line.splitOn " ").filter (· != "")
      if ws.length < 3 then continue
      let mem := ws[0]!
      let sym := strip ws.getLast!
      if mem != member then
        lines := flush group lines
        group := #[]
        member := mem
      group := group.push sym
    lines := flush group lines
    IO.FS.createDirAll (coreCacheDir sysroot)
    IO.FS.writeFile cache ("\n".intercalate lines.toList)
  let mut idx : Std.HashMap String String := {}
  for line in (← IO.FS.readFile cache).splitOn "\n" do
    match line.splitOn " " with
    | [sym, m] => idx := idx.insert sym m
    | _ => pure ()
  return idx

-- Linked on demand but never initialized: constants init lazily (`lean_once_cell_t`); `initialize` state is unavailable.
private def coreModuleC (sysroot : System.FilePath) (m : String) : IO System.FilePath := do
  let dir := coreCacheDir sysroot / "c"
  let out := dir / (m ++ ".c")
  if ← out.pathExists then return out
  IO.FS.createDirAll dir
  let srcRoot := sysroot / "src" / "lean"
  let src := srcRoot / (String.intercalate "/" (m.splitOn ".") ++ ".lean")
  let tmp := dir / (m ++ ".c.tmp")
  let r ← IO.Process.output {
    cmd := (sysroot / "bin" / "lean").toString
    args := #[s!"--root={srcRoot}", "-c", tmp.toString, src.toString]
    env := #[("LEAN_PATH", (sysroot / "lib" / "lean").toString)]
  }
  if r.exitCode != 0 then
    throw <| IO.userError s!"generating C for {m} failed:\n{r.stdout}{r.stderr}"
  IO.FS.rename tmp out
  return out

private def undefinedSymbols (log : String) : Array String := Id.run do
  let mut out : Array String := #[]
  for line in log.splitOn "\n" do
    match line.splitOn "undefined symbol: " with
    | [_, sym] =>
      let sym := sym.trimAscii.toString
      unless out.contains sym do out := out.push sym
    | _ => pure ()
  return out

private def findExecutable (name : String) : IO (Option String) := do
  let out ← IO.Process.output { cmd := "which", args := #[name] }
  if out.exitCode == 0 then
    let p := out.stdout.trimAscii.toString
    if p.isEmpty then pure none else pure (some p)
  else
    pure none

private def gzipSize (path : System.FilePath) : IO Nat := do
  let gzPath : System.FilePath := s!"{path}.gz"
  let out ← IO.Process.output { cmd := "gzip", args := #["-9", "-k", "-f", path.toString] }
  if out.exitCode != 0 then
    throw <| IO.userError s!"gzip failed: {out.stderr}"
  let gzBytes ← IO.FS.readBinFile gzPath
  IO.FS.removeFile gzPath
  pure gzBytes.size

private partial def moduleClosure (m : String) (acc : Array (String × Array String) := #[])
    : IO (Array (String × Array String)) := do
  if acc.any (·.1 == m) then return acc
  let src : System.FilePath := String.intercalate "/" (m.splitOn ".") ++ ".lean"
  unless ← src.pathExists do return acc
  let mut imports : Array String := #[]
  for line in (← IO.FS.readFile src).splitOn "\n" do
    let t := line.trimAscii.toString
    if t.startsWith "import " then
      imports := imports ++ (((t.drop 7).toString.splitOn " ").filter (· != "")).toArray
  let mut acc := acc.push (m, imports)
  for i in imports do
    acc ← moduleClosure i acc
  return acc

private def appModToIr (appMod : String) : System.FilePath :=
  let parts := appMod.splitOn "."
  let rel := String.intercalate "/" parts ++ ".c"
  System.FilePath.mk (".lake/build/ir/" ++ rel)

-- Elaboration-time only (syntax and macros, whose C refers to `Lean.*`): the WASM build links a stub
-- initializer instead, which still initializes its runtime imports.
private def isCompileTimeOnly (m : String) : IO Bool := do
  let ir := appModToIr m
  return (← ir.pathExists) && hasSubstr (← IO.FS.readFile ir) "l_Lean_"

private def initSym (m : String) : String :=
  "initialize_shief_" ++ m.replace "." "_"

private def stubSource (closure : Array (String × Array String)) (compileTime : Array String) : String := Id.run do
  let mut out := "#include <lean/lean.h>\n\n"
  let known := closure.map (·.1)
  for (m, _) in closure do
    out := out ++ s!"extern lean_obj_res {initSym m}(uint8_t builtin);\n"
  for (m, imports) in closure do
    if compileTime.contains m then
      out := out ++ s!"LEAN_EXPORT lean_obj_res {initSym m}(uint8_t builtin) \{\n"
      out := out ++ "    static uint8_t _done = 0; if (_done) return lean_io_result_mk_ok(lean_box(0)); _done = 1;\n"
      for i in imports do
        if known.contains i then
          out := out ++ s!"    lean_dec_ref({initSym i}(builtin));\n"
      out := out ++ "    return lean_io_result_mk_ok(lean_box(0));\n}\n"
  return out

private def appModTopLib (appMod : String) : String :=
  match appMod.splitOn "." with
  | lib :: _ => lib
  | []       => appMod

def findLeanIncludeDir : IO System.FilePath := do
  let prefixPath ←
    match (← IO.getEnv "LEAN_SYSROOT") with
    | some p => pure (System.FilePath.mk p)
    | none =>
      let out ← IO.Process.output { cmd := "lean", args := #["--print-prefix"] }
      if out.exitCode != 0 then
        throw <| IO.userError s!"Failed to resolve Lean sysroot via `lean --print-prefix`: {out.stderr}"
      pure (System.FilePath.mk out.stdout.trimAscii.toString)
  let incDir := prefixPath / "include"
  if !(← (incDir / "lean" / "lean.h").pathExists) then
    throw <| IO.userError s!"Upstream lean/lean.h not found at {incDir / "lean" / "lean.h"}"
  pure incDir

structure Options where
  optLevel : String := "-Os"
  dev      : Bool   := false
  /-- Keep the function-name section, for profiling and reading the disassembly. -/
  names    : Bool   := false

def Options.devDefault : Options := { optLevel := "-O1", dev := true }

private def ltoFlags (opts : Options) : Array String :=
  if opts.dev then #[] else #["-flto=thin"]

private def makeCFlags (opts : Options) (leanInclude : System.FilePath) : Array String := #[
  "cc",
  "-target", "wasm32-freestanding",
  "-std=c11",
  opts.optLevel] ++ ltoFlags opts ++ #[
  "-ffunction-sections",
  "-fdata-sections",
  "-fno-exceptions",
  "-fno-stack-protector",
  "-DNDEBUG",
  "-DLEAN_EMSCRIPTEN",
  "-mbulk-memory",
  "-msign-ext",
  "-mnontrapping-fptoint",
  "-Wno-unused-parameter",
  "-Wno-unused-label",
  "-Wno-unused-but-set-variable",
  "-Wno-incompatible-pointer-types-discards-qualifiers",
  s!"-I{leanInclude}",
  "-include", rcHeader.toString
]

private def srcToObjPath (objDir : System.FilePath) (src : System.FilePath) : System.FilePath :=
  objDir / ((src.toString.replace "/" "__").replace ".c" ".o")

def buildTarget (t : Target) (opts : Options) (leanInclude : System.FilePath) : IO BuildResult := do
  let t0 ← IO.monoMsNow
  let quiet := opts.dev
  -- Dev objects are built with different flags; keep them apart so switching modes doesn't thrash
  let objDir : System.FilePath := if opts.dev then ".lake/build/wasm_obj_dev" else ".lake/build/wasm_obj"
  IO.FS.createDirAll objDir
  if let some parent := t.outWasm.parent then
    IO.FS.createDirAll parent

  let initSym := initSym t.appMod
  let appSlug := t.appMod.replace "." "_"

  let closure ← moduleClosure t.appMod
  let compileTime ← (closure.map (·.1)).filterM isCompileTimeOnly
  let runtimeMods := (closure.map (·.1)).filter (!compileTime.contains ·)
  let mut leanUnits : Array System.FilePath := runtimeMods.map appModToIr
  let stubC : System.FilePath := objDir / s!"stubs_{appSlug}.c"
  IO.FS.writeFile stubC (stubSource closure compileTime)
  leanUnits := leanUnits.push stubC

  let libleanrt : System.FilePath := "c/src/libleanrt_web.c"
  let bridgeC : System.FilePath := "c/src/shief_bridge.c"

  for src in (#[libleanrt, bridgeC] ++ leanUnits) do
    if !(← src.pathExists) then
      throw <| IO.userError s!"Missing source file: {src} (run `lake build` first)"

  let cflags := makeCFlags opts leanInclude
  let mut objs : Array String := #[]
  let mut objKeys : Array String := #[]
  let mut compiled := 0

  for src in (#[libleanrt] ++ leanUnits) do
    let obj := srcToObjPath objDir src
    let (key, ran) ← compileC cflags src obj quiet
    objs := objs.push obj.toString
    objKeys := objKeys.push (toString key)
    if ran then compiled := compiled + 1

  let bridgeObj := objDir / s!"c__src__shief_bridge__{appSlug}.o"
  let (bridgeKey, bridgeRan) ←
    compileC (cflags ++ #[s!"-DSHIEF_APP_INIT={initSym}"]) bridgeC bridgeObj quiet
  objs := objs.push bridgeObj.toString
  objKeys := objKeys.push (toString bridgeKey)
  if bridgeRan then compiled := compiled + 1

  let ldflags : Array String := #[
    "cc",
    "-target", "wasm32-freestanding",
    opts.optLevel] ++ ltoFlags opts ++ #[
    "-nostdlib",
    "-Wl,--no-entry",
    "-Wl,--gc-sections"] ++ (if opts.names then #["-g"] else #["-Wl,--strip-all"]) ++ #[
    "-Wl,-z,stack-size=65536",
    "-Wl,--initial-memory=524288",
    "-Wl,--max-memory=67108864",
    "-Wl,--export-memory",
    "-o", t.outWasm.toString
  ]
  let sysroot := leanInclude.parent.getD leanInclude
  let coreFile : System.FilePath := ⟨t.outWasm.toString ++ ".core"⟩
  let mut coreMods : Array String := #[]
  if ← coreFile.pathExists then
    coreMods := ((← IO.FS.readFile coreFile).splitOn "\n").toArray.filter (· != "")
  let coreObjDir := objDir / "core"
  IO.FS.createDirAll coreObjDir
  let coreObj (m : String) : IO (String × UInt64) := do
    let obj := coreObjDir / (m ++ ".o")
    let (key, _) ← compileC cflags (← coreModuleC sysroot m) obj true
    return (obj.toString, key)
  let mut coreObjs : Array String := #[]
  let mut coreKeys : Array String := #[]
  for m in coreMods do
    let (o, k) ← coreObj m
    coreObjs := coreObjs.push o
    coreKeys := coreKeys.push (toString k)

  -- `wasm-opt` runs only in release builds, whose flags differ, so the link key also covers its output
  let mut linkKey := stepKey (objKeys ++ coreKeys) (ldflags ++ #[toString opts.dev])
  let relink := !(← upToDate t.outWasm linkKey)
  if relink then
    unless quiet do IO.println s!"+ zig {String.intercalate " " (ldflags ++ objs).toList}"
    let mut index : Option (Std.HashMap String String) := none
    let mut done := false
    while !done do
      let r ← IO.Process.output { cmd := "zig", args := ldflags ++ objs ++ coreObjs }
      if r.exitCode == 0 then
        done := true
      else
        let log := r.stdout ++ r.stderr
        let undef := undefinedSymbols log
        if undef.isEmpty then throw <| IO.userError s!"link failed:\n{log}"
        let idx ← match index with
          | some i => pure i
          | none => coreSymbolIndex sysroot
        index := some idx
        let mut added : Array String := #[]
        for sym in undef do
          if let some m := idx.get? sym then
            unless coreMods.contains m || added.contains m do added := added.push m
        if added.isEmpty then
          let missing := undef.filter (!idx.contains ·)
          throw <| IO.userError <|
            s!"link failed: undefined symbols {missing.toList}\n" ++
            "`lean_*` functions are runtime primitives that c/src/libleanrt_web.c does not implement.\n" ++ log
        unless quiet do IO.println s!"  {t.appMod}: linking toolchain modules {added.toList}"
        for m in added do
          let (o, k) ← coreObj m
          coreMods := coreMods.push m
          coreObjs := coreObjs.push o
          coreKeys := coreKeys.push (toString k)
    IO.FS.writeFile coreFile ("\n".intercalate coreMods.toList)
    linkKey := stepKey (objKeys ++ coreKeys) (ldflags ++ #[toString opts.dev])
    if !opts.dev then
      if let some wasmOpt ← findExecutable "wasm-opt" then
        let tmpOpt : System.FilePath := s!"{t.outWasm}.opt.wasm"
        runCmd wasmOpt <| (if opts.names then #["-g"] else #[]) ++ #[
          "-Oz",
          "--enable-bulk-memory",
          "--enable-sign-ext",
          "--enable-nontrapping-float-to-int",
          t.outWasm.toString,
          "-o", tmpOpt.toString
        ]
        IO.FS.rename tmpOpt t.outWasm
    IO.FS.writeFile (keyPath t.outWasm) (toString linkKey)

  let rawBytes := (← IO.FS.readBinFile t.outWasm).size

  if opts.dev then
    let ms := (← IO.monoMsNow) - t0
    let what := if relink then s!"{compiled} C unit(s) compiled, relinked" else "up to date"
    IO.println s!"  {padRight t.appMod 22} {what} -> {t.outWasm} ({fmtKB rawBytes}, {ms} ms)"
    return { appMod := t.appMod, outWasm := t.outWasm, rawBytes, gzipBytes := 0 }

  IO.println s!"\n=== WASM Verification: {t.appMod} ({t.outWasm}) ==="
  IO.println s!"App init: {initSym}"
  IO.println s!"Objects : {compiled} of {objs.size} compiled, {if relink then "relinked" else "link up to date"}"

  let gzBytes ← gzipSize t.outWasm
  IO.println s!"Output  : {t.outWasm}"
  IO.println s!"Raw size: {rawBytes} bytes ({fmtKB rawBytes})"
  IO.println s!"Gzip(-9): {gzBytes} bytes ({fmtKB gzBytes})"

  pure { appMod := t.appMod, outWasm := t.outWasm, rawBytes, gzipBytes := gzBytes }

def lakeBuild (targets : Array Target) (opts : Options) : IO Unit := do
  let mut libs : Array String := #["Shief"]
  for t in targets do
    let lib := appModTopLib t.appMod
    if !libs.contains lib then
      libs := libs.push lib
  if !opts.dev then
    runCmd "lake" (#["build"] ++ libs)
    return
  let out ← IO.Process.output { cmd := "lake", args := #["build"] ++ libs }
  let log := out.stdout ++ out.stderr
  if out.exitCode != 0 then
    let lines := (log.splitOn "\n").filter (!·.startsWith "trace:")
    throw <| IO.userError ("\n".intercalate lines).trimAscii.toString
  for line in log.splitOn "\n" do
    if hasSubstr line "Built " || hasSubstr line "warning" then
      IO.println s!"  {line.trimAscii}"

def run (targets : Array Target) (opts : Options) (skipLake := false) : IO (Array BuildResult) := do
  if !skipLake then
    lakeBuild targets opts
  let leanInclude ← findLeanIncludeDir
  targets.mapM (buildTarget · opts leanInclude)

def printSummary (results : Array BuildResult) : IO Unit := do
  if results.size > 1 then
    IO.println "\n=== Shief Multi-App Build Summary ==="
    for r in results do
      IO.println s!"  {padRight r.appMod 22} -> {padRight r.outWasm.toString 24} | raw {fmtKB r.rawBytes} | gzip {fmtKB r.gzipBytes}"

/-- `appMod`'s target: `dist/shief_<last component, lower case>.wasm`, or `out`. -/
def target (appMod : String) (out : Option String := none) : Target :=
  { appMod, outWasm := out.getD s!"dist/shief_{((appMod.splitOn ".").getLastD "app").toLower}.wasm" }

/-- The given apps, or else every module in `Examples/` that runs one. -/
def selectTargets (apps : Array String) (out : Option String) : IO (Array Target) := do
  if apps.size == 1 then return #[target apps[0]! out]
  if !apps.isEmpty then return apps.map (target ·)
  let mut mods := #[]
  for e in ← System.FilePath.readDir "Examples" do
    if e.path.extension == some "lean" && hasSubstr (← IO.FS.readFile e.path) "App.run" then
      mods := mods.push s!"Examples.{e.path.fileStem.getD ""}"
  return (mods.qsort (· < ·)).map (target ·)

end Shief.Build
