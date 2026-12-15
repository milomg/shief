import Std.Data.HashMap
import Shief.Json

namespace Shief.Build

structure Target where
  appMod  : String
  outWasm : System.FilePath
  deriving Repr

structure BuildResult where
  appMod    : String
  outWasm   : System.FilePath
  rawBytes  : Nat
  gzipBytes : Nat

/-- The Lean toolchain carries everything the wasm build needs: its clang has the wasm32
target, and its lld (one binary under several names) links wasm under `-flavor wasm`. -/
structure Toolchain where
  sysroot : System.FilePath
  clang   : String
  lld     : String

structure Options where
  optLevel : String := "-Os"
  dev      : Bool   := false
  names    : Bool   := false

def Options.devDefault : Options := { optLevel := "-O1", dev := true }

/-! ## Utilities -/

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def pushUnique [BEq α] (xs : Array α) (x : α) : Array α :=
  if xs.contains x then xs else xs.push x

private def readFile? (p : System.FilePath) : IO (Option String) := do
  if ← p.pathExists then some <$> IO.FS.readFile p else return none

private def padRight (s : String) (w : Nat) : String :=
  if s.length >= w then s else s ++ String.ofList (List.replicate (w - s.length) ' ')

private def fmtKB (bytes : Nat) : String :=
  let h := (bytes * 100 + 512) / 1024
  let frac := h % 100
  s!"{h / 100}.{if frac < 10 then s!"0{frac}" else s!"{frac}"} KB"

private def tomlStr? (line key : String) : Option String :=
  if line.startsWith key then
    match line.splitOn "\"" with | _ :: v :: _ => some v | _ => none
  else none

private def runCmd (cmd : String) (args : Array String) (quiet := false) : IO Unit := do
  let argStr := String.intercalate " " args.toList
  if quiet then
    let out ← IO.Process.output { cmd, args }
    if out.exitCode != 0 then
      throw <| IO.userError s!"{cmd} {argStr}\n{out.stdout}{out.stderr}"
    return
  IO.println s!"+ {cmd} {argStr}"
  let child ← IO.Process.spawn { cmd, args, stdin := .inherit, stdout := .inherit, stderr := .inherit }
  let code ← child.wait
  if code != 0 then
    throw <| IO.userError s!"Command failed with exit code {code}: {cmd} {argStr}"

private def findExecutable (name : String) : IO (Option String) := do
  let out ← IO.Process.output { cmd := "which", args := #[name] }
  let p := out.stdout.trimAscii.toString
  return if out.exitCode == 0 && !p.isEmpty then some p else none

private def gzipSize (path : System.FilePath) : IO Nat := do
  let gzPath : System.FilePath := s!"{path}.gz"
  let out ← IO.Process.output { cmd := "gzip", args := #["-9", "-k", "-f", path.toString] }
  if out.exitCode != 0 then throw <| IO.userError s!"gzip failed: {out.stderr}"
  try return (← gzPath.metadata).byteSize.toNat
  finally if ← gzPath.pathExists then IO.FS.removeFile gzPath

private def stepKey (inputs flags : Array String) : UInt64 :=
  inputs.foldl (fun h s => mixHash h (hash s)) (hash (String.intercalate " " flags.toList))

private def keyPath (out : System.FilePath) : System.FilePath :=
  ⟨out.toString ++ ".key"⟩

private def upToDate (out : System.FilePath) (key : UInt64) : IO Bool := do
  unless ← out.pathExists do return false
  return (← readFile? (keyPath out)).map (·.trimAscii.toString) == some (toString key)

/-! ## Toolchain & Flags -/

def findToolchain : IO Toolchain := do
  let sysroot : System.FilePath ← match ← IO.getEnv "LEAN_SYSROOT" with
    | some p => pure p
    | none =>
      let out ← IO.Process.output { cmd := "lean", args := #["--print-prefix"] }
      if out.exitCode != 0 then
        throw <| IO.userError s!"Failed to resolve Lean sysroot via `lean --print-prefix`: {out.stderr}"
      pure out.stdout.trimAscii.toString
  let leanH := sysroot / "include" / "lean" / "lean.h"
  unless ← leanH.pathExists do
    throw <| IO.userError s!"Upstream lean/lean.h not found at {leanH}"
  let findBin (names : List String) : IO (Option String) := do
    for n in names do
      let p := sysroot / "bin" / (if System.Platform.isWindows then n ++ ".exe" else n)
      if ← p.pathExists then return some p.toString
    return none
  let some clang ← findBin ["clang"]
    | throw <| IO.userError s!"clang not found in the Lean toolchain at {sysroot / "bin"}"
  let some lld ← findBin ["ld.lld", "ld64.lld", "lld", "wasm-ld", "lld-link"]
    | throw <| IO.userError s!"lld not found in the Lean toolchain at {sysroot / "bin"}"
  return { sysroot, clang, lld }

private def cFlags (opts : Options) (tc : Toolchain) (rcHeader : System.FilePath) : Array String :=
  #[ "--target=wasm32-unknown-unknown", "-std=c11", opts.optLevel ] ++
  (if opts.dev then #[] else #["-flto"]) ++ #[
    "-ffunction-sections", "-fdata-sections", "-fno-exceptions", "-fno-stack-protector",
    "-DNDEBUG", "-DLEAN_EMSCRIPTEN",
    "-mbulk-memory", "-msign-ext", "-mnontrapping-fptoint",
    "-Wno-unused-parameter", "-Wno-unused-label", "-Wno-unused-but-set-variable",
    "-Wno-incompatible-pointer-types-discards-qualifiers",
    s!"-I{tc.sysroot / "include"}", "-isystem", (tc.sysroot / "include" / "clang").toString,
    "-include", rcHeader.toString ]

private def ldFlags (opts : Options) (outWasm : System.FilePath) : Array String :=
  #[ "-flavor", "wasm", "-m", "wasm32", "--no-entry", "--gc-sections" ] ++
  (if opts.names then #[] else #["--strip-all"]) ++ #[
    "-z", "stack-size=65536", "--initial-memory=524288", "--max-memory=67108864",
    "--export-memory", "-o", outWasm.toString ]

/-! ## Workspace & Target Discovery -/

def findShiefRoot : IO System.FilePath := do
  if let some p ← IO.getEnv "SHIEF_ROOT" then return p
  let mut candidates : Array System.FilePath := #["."]
  if let some txt ← readFile? "lake-manifest.json" then
    if let .ok j := Shief.Json.parse txt then
      let pkgsDir : System.FilePath := (j.get? "packagesDir" >>= Shief.Json.str?).getD ".lake/packages"
      for pkg in (j.get? "packages" >>= Shief.Json.arr?).getD #[] do
        let dir? := (pkg.get? "dir" >>= Shief.Json.str?).map System.FilePath.mk
          <|> (pkg.get? "name" >>= Shief.Json.str?).map (pkgsDir / ·)
        if let some d := dir? then candidates := pushUnique candidates d
  for r in candidates do
    if ← (r / "c" / "src" / "shief_bridge.c").pathExists then return r
  throw <| IO.userError "Could not locate `shief` package root (c/src/shief_bridge.c); set SHIEF_ROOT or require `shief` in your lakefile"

/-- The `lean_lib`s (name, srcDir) of a package, by a line scan of its `lakefile.lean` (where a
library runs from `lean_lib X` to the next unindented line) or else its `lakefile.toml`. -/
def lakeLibs (pkgRoot : System.FilePath) : IO (Array (String × System.FilePath)) := do
  let leanCfg ← readFile? (pkgRoot / "lakefile.lean")
  let txt := leanCfg.getD ((← readFile? (pkgRoot / "lakefile.toml")).getD "")
  let mut libs := #[]
  let mut cur : Option (String × System.FilePath) := none
  for line in txt.splitOn "\n" do
    let t := line.trimAscii.toString
    let words := t.splitOn " "
    let opens := if leanCfg.isSome then !line.isEmpty && !line.front.isWhitespace && !t.startsWith "--"
      else t.startsWith "[["
    if opens then
      if let some c := cur then libs := libs.push c
      cur := if leanCfg.isSome && words[0]? == some "lean_lib" then some ((words[1]?.getD "").replace "\"" "", ".")
        else if t == "[[lean_lib]]" then some ("", ".") else none
    else if let some (n, d) := cur then
      if let some v := tomlStr? t "name" then cur := some (v, d)
      else if let some v := tomlStr? t "srcDir" then cur := some (n, v)
  if let some c := cur then libs := libs.push c
  return libs.filter (!·.1.isEmpty)

def lakeSrcDirs (pkgRoot : System.FilePath) : IO (Array System.FilePath) := do
  let mut dirs : Array System.FilePath := #[pkgRoot]
  for (_, d) in ← lakeLibs pkgRoot do
    if d != "." then dirs := pushUnique dirs (if pkgRoot == "." then d else pkgRoot / d)
  return dirs

def target (appMod : String) (out : Option String := none) : Target :=
  { appMod, outWasm := out.getD s!"dist/{((appMod.splitOn ".").getLastD "app").toLower}.wasm" }

def selectTargets (apps : Array String) (out : Option String) : IO (Array Target) := do
  if apps.size == 1 then return #[target apps[0]! out]
  if !apps.isEmpty then return apps.map (target ·)
  let libs := (← lakeLibs ".").filter fun (n, _) => n != "Shief" && n != "ShiefTools"
  let mut mods := #[]
  for (name, srcDir) in libs do
    let rootFile := if srcDir == "." then System.FilePath.mk (name ++ ".lean") else srcDir / (name ++ ".lean")
    if let some s ← readFile? rootFile then
      if hasSubstr s "initialize App.run" then mods := mods.push name
    let dir := srcDir / name
    if ← dir.isDir then
      for e in ← dir.readDir do
        if e.path.extension == some "lean" && hasSubstr (← IO.FS.readFile e.path) "initialize App.run" then
          mods := mods.push s!"{name}.{e.path.fileStem.getD ""}"
  return (mods.qsort (· < ·)).map (target ·)

/-! ## IR Graph & Compile-Time Stubs -/

private structure IrInfo where
  mod         : String
  path        : System.FilePath
  initSym     : String
  deps        : Array String
  compileTime : Bool
  deriving Inhabited

/-- Read Lake's `.setup.json` for `appMod` to get the exact transitive closure of
non-toolchain modules and their generated `.c` IR paths across all packages. -/
private def appIrModules (appMod : String) : IO (Array (String × System.FilePath)) := do
  let rel := String.intercalate "/" (appMod.splitOn ".")
  let setupPath : System.FilePath := s!".lake/build/ir/{rel}.setup.json"
  let some txt ← readFile? setupPath
    | throw <| IO.userError s!"Missing {setupPath} (run `lake build {appMod}` first)"
  let .ok j := Shief.Json.parse txt
    | throw <| IO.userError s!"Failed to parse {setupPath}"
  let mut imports : Array (String × System.FilePath) := #[]
  for (m, v) in (j.get? "importArts" >>= Shief.Json.obj?).getD #[] do
    let olean? := v.arr? >>= (·[0]?) >>= Shief.Json.arr? >>= (·[0]?) >>= Shief.Json.str?
    if let some olean := olean? then
      let norm := olean.replace "\\" "/"
      let c := (if norm.endsWith ".olean" then (norm.dropEnd 6).toString ++ ".c" else norm).replace "/lib/lean/" "/ir/"
      imports := imports.push (m, c)
  return #[(appMod, System.FilePath.mk s!".lake/build/ir/{rel}.c")] ++ imports.qsort (·.1 < ·.1)

private def inspectIr (mod : String) (path : System.FilePath) : IO IrInfo := do
  let some text ← readFile? path
    | throw <| IO.userError s!"Missing generated C for module {mod} at {path} (run `lake build` first)"
  let mut initSym := "initialize_" ++ mod.replace "." "_"
  let mut deps : Array String := #[]
  for line in text.splitOn "\n" do
    if let some rest := line.dropPrefix? "LEAN_EXPORT lean_object* initialize_" then
      initSym := "initialize_" ++ ((rest.toString.splitOn "(").headD "").trimAscii.toString
    else if let some rest := line.dropPrefix? "lean_object* initialize_" then
      if let sym :: _ := rest.toString.splitOn "(" then
        deps := pushUnique deps ("initialize_" ++ sym.trimAscii.toString)
  return { mod, path, initSym, deps, compileTime := hasSubstr text "l_Lean_" }

private def stubSource (infos : Array IrInfo) : String := Id.run do
  let known := infos.map (·.initSym)
  let mut lines := #["#include <lean/lean.h>", ""] ++
    known.map fun s => s!"extern lean_obj_res {s}(uint8_t builtin);"
  for info in infos do
    if info.compileTime then
      lines := lines ++ #[
        s!"LEAN_EXPORT lean_obj_res {info.initSym}(uint8_t builtin) \{",
        "    static uint8_t _done = 0; if (_done) return lean_io_result_mk_ok(lean_box(0)); _done = 1;" ]
      for d in info.deps do
        if known.contains d then
          lines := lines.push s!"    lean_dec_ref({d}(builtin));"
      lines := lines ++ #["    return lean_io_result_mk_ok(lean_box(0));", "}"]
  return "\n".intercalate lines.toList ++ "\n"

/-! ## On-Demand Toolchain Core Modules -/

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
          let mangled := "_".intercalate ((m.splitOn ".").map (·.replace "_" "__"))
          byInit := byInit.insert ("initialize_" ++ mangled) m
    let libs := #["libInit.a", "libStd.a", "libLean.a"].map fun (l : String) => (sysroot / "lib" / "lean" / l).toString
    let out ← IO.Process.output { cmd := "nm", args := #["-A", "-g", "--defined-only"] ++ libs }
    if out.exitCode != 0 then
      throw <| IO.userError s!"`nm` failed on the toolchain's archives: {out.stderr}"
    let strip (s : String) := if System.Platform.isOSX && s.startsWith "_" then (s.drop 1).toString else s
    let flush (g acc : Array String) :=
      match g.findSome? byInit.get? with
      | some m => g.foldl (fun a s => a.push s!"{s} {m}") acc
      | none => acc
    let mut lines : Array String := #[]
    let mut member := ""
    let mut group : Array String := #[]
    for line in out.stdout.splitOn "\n" do
      let ws := (line.splitOn " ").filter (· != "")
      if ws.length < 3 then continue
      if ws[0]! != member then
        lines := flush group lines; group := #[]; member := ws[0]!
      group := group.push (strip ws.getLast!)
    lines := flush group lines
    IO.FS.createDirAll (coreCacheDir sysroot)
    IO.FS.writeFile cache ("\n".intercalate lines.toList)
  let mut idx : Std.HashMap String String := {}
  for line in (← IO.FS.readFile cache).splitOn "\n" do
    if let [sym, m] := line.splitOn " " then idx := idx.insert sym m
  return idx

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
    if let [_, sym] := line.splitOn "undefined symbol: " then
      out := pushUnique out sym.trimAscii.toString
  return out

/-! ## Compilation & Linking -/

private structure BuildEnv where
  tc           : Toolchain
  shiefRoot    : System.FilePath
  rcHeader     : System.FilePath
  rcHeaderText : String
  wasmOpt?     : Option String
  coreIndexRef : IO.Ref (Option (Std.HashMap String String))

private def BuildEnv.discover (opts : Options) (tc : Toolchain) : IO BuildEnv := do
  let shiefRoot ← findShiefRoot
  let rcHeader := shiefRoot / "c" / "src" / "shief_rc.h"
  let rcHeaderText ← IO.FS.readFile rcHeader
  let wasmOpt? ← if !opts.dev then findExecutable "wasm-opt" else pure none
  return { tc, shiefRoot, rcHeader, rcHeaderText, wasmOpt?, coreIndexRef := ← IO.mkRef none }

private def BuildEnv.coreIndex (env : BuildEnv) : IO (Std.HashMap String String) := do
  if let some idx ← env.coreIndexRef.get then return idx
  let idx ← coreSymbolIndex env.tc.sysroot
  env.coreIndexRef.set (some idx)
  return idx

private def compileC (env : BuildEnv) (flags : Array String) (src obj : System.FilePath) (quiet : Bool)
    : IO (String × Bool) := do
  let some text ← readFile? src
    | throw <| IO.userError s!"Missing source file: {src} (run `lake build` first)"
  let key := stepKey #[text, env.rcHeaderText] flags
  if ← upToDate obj key then return (toString key, false)
  runCmd env.tc.clang (flags ++ #["-c", src.toString, "-o", obj.toString]) quiet
  IO.FS.writeFile (keyPath obj) (toString key)
  return (toString key, true)

private def linkWasm (env : BuildEnv) (opts : Options) (objDir : System.FilePath) (cflags : Array String)
    (t : Target) (objs objKeys : Array String) : IO Bool := do
  let ldflags := ldFlags opts t.outWasm
  let linkFlags := ldflags ++ #[toString opts.dev, env.wasmOpt?.getD ""]
  let coreFile : System.FilePath := ⟨t.outWasm.toString ++ ".core"⟩
  let coreObjDir := objDir / "core"
  IO.FS.createDirAll coreObjDir
  let compileCore (m : String) : IO (String × String) := do
    let obj := coreObjDir / (m ++ ".o")
    let (key, _) ← compileC env cflags (← coreModuleC env.tc.sysroot m) obj true
    return (obj.toString, key)
  let mut coreMods := ((← readFile? coreFile).getD "").splitOn "\n" |>.toArray.filter (· != "")
  let mut coreObjs : Array String := #[]
  let mut coreKeys : Array String := #[]
  for m in coreMods do
    let (o, k) ← compileCore m
    coreObjs := coreObjs.push o; coreKeys := coreKeys.push k
  if ← upToDate t.outWasm (stepKey (objKeys ++ coreKeys) linkFlags) then return false
  unless opts.dev do
    IO.println s!"+ {env.tc.lld} {String.intercalate " " (ldflags ++ objs).toList}"
  repeat do
    let r ← IO.Process.output { cmd := env.tc.lld, args := ldflags ++ objs ++ coreObjs }
    if r.exitCode == 0 then break
    let log := r.stdout ++ r.stderr
    let undef := undefinedSymbols log
    if undef.isEmpty then throw <| IO.userError s!"link failed:\n{log}"
    let idx ← env.coreIndex
    let mut added : Array String := #[]
    for sym in undef do
      if let some m := idx.get? sym then
        unless coreMods.contains m do added := pushUnique added m
    if added.isEmpty then
      let missing := undef.filter (!idx.contains ·)
      throw <| IO.userError <|
        s!"link failed: undefined symbols {missing.toList}\n" ++
        "`lean_*` functions are runtime primitives that c/src/libleanrt_web.c does not implement.\n" ++ log
    unless opts.dev do IO.println s!"  {t.appMod}: linking toolchain modules {added.toList}"
    for m in added do
      let (o, k) ← compileCore m
      coreMods := coreMods.push m; coreObjs := coreObjs.push o; coreKeys := coreKeys.push k
  IO.FS.writeFile coreFile ("\n".intercalate coreMods.toList)
  if let some wasmOpt := env.wasmOpt? then
    let tmpOpt : System.FilePath := s!"{t.outWasm}.opt.wasm"
    runCmd wasmOpt <| (if opts.names then #["-g"] else #[]) ++ #[
      "-Oz", "--converge", "--enable-bulk-memory", "--enable-sign-ext",
      "--enable-nontrapping-float-to-int", t.outWasm.toString, "-o", tmpOpt.toString ]
    IO.FS.rename tmpOpt t.outWasm
  IO.FS.writeFile (keyPath t.outWasm) (toString (stepKey (objKeys ++ coreKeys) linkFlags))
  return true

private def buildTargetWith (env : BuildEnv) (opts : Options) (t : Target) : IO BuildResult := do
  let t0 ← IO.monoMsNow
  let objDir : System.FilePath := if opts.dev then ".lake/build/wasm_obj_dev" else ".lake/build/wasm_obj"
  IO.FS.createDirAll objDir
  if let some parent := t.outWasm.parent then IO.FS.createDirAll parent

  let infos ← (← appIrModules t.appMod).mapM fun (m, p) => inspectIr m p
  let initSym := infos[0]!.initSym
  let stubC : System.FilePath := objDir / s!"stubs_{t.appMod}.c"
  IO.FS.writeFile stubC (stubSource infos)

  let cflags := cFlags opts env.tc env.rcHeader
  let units : Array (System.FilePath × System.FilePath × Array String) :=
    #[(env.shiefRoot / "c" / "src" / "libleanrt_web.c", objDir / "libleanrt_web.o", cflags)] ++
    (infos.filter (!·.compileTime)).map (fun i => (i.path, objDir / (i.mod ++ ".o"), cflags)) ++ #[
      (stubC, objDir / s!"stubs_{t.appMod}.o", cflags),
      (env.shiefRoot / "c" / "src" / "shief_bridge.c", objDir / s!"bridge_{t.appMod}.o",
        cflags ++ #[s!"-DSHIEF_APP_INIT={initSym}"]) ]

  let mut objs : Array String := #[]
  let mut objKeys : Array String := #[]
  let mut compiled := 0
  for (src, obj, flags) in units do
    let (key, ran) ← compileC env flags src obj opts.dev
    objs := objs.push obj.toString; objKeys := objKeys.push key
    if ran then compiled := compiled + 1

  let relinked ← linkWasm env opts objDir cflags t objs objKeys
  let rawBytes := (← t.outWasm.metadata).byteSize.toNat
  if opts.dev then
    let what := if relinked then s!"{compiled} C unit(s) compiled, relinked" else "up to date"
    IO.println s!"  {padRight t.appMod 22} {what} -> {t.outWasm} ({fmtKB rawBytes}, {(← IO.monoMsNow) - t0} ms)"
    return { appMod := t.appMod, outWasm := t.outWasm, rawBytes, gzipBytes := 0 }

  let gzBytes ← gzipSize t.outWasm
  IO.println s!"\n=== WASM Verification: {t.appMod} ({t.outWasm}) ==="
  IO.println s!"App init: {initSym}"
  IO.println s!"Objects : {compiled} of {objs.size} compiled, {if relinked then "relinked" else "link up to date"}"
  IO.println s!"Output  : {t.outWasm}"
  IO.println s!"Raw size: {rawBytes} bytes ({fmtKB rawBytes})"
  IO.println s!"Gzip(-9): {gzBytes} bytes ({fmtKB gzBytes})"
  return { appMod := t.appMod, outWasm := t.outWasm, rawBytes, gzipBytes := gzBytes }

def buildTarget (t : Target) (opts : Options) (tc : Toolchain) : IO BuildResult := do
  buildTargetWith (← BuildEnv.discover opts tc) opts t

/-! ## Orchestration -/

def lakeBuild (targets : Array Target) (opts : Options) : IO Unit := do
  let mods := targets.foldl (fun acc t => pushUnique acc t.appMod) #[]
  let mods := if mods.isEmpty then #["Shief"] else mods
  if !opts.dev then
    runCmd "lake" (#["build"] ++ mods)
    return
  let out ← IO.Process.output { cmd := "lake", args := #["build"] ++ mods }
  let log := out.stdout ++ out.stderr
  if out.exitCode != 0 then
    let lines := (log.splitOn "\n").filter (!·.startsWith "trace:")
    throw <| IO.userError ("\n".intercalate lines).trimAscii.toString
  for line in log.splitOn "\n" do
    if hasSubstr line "Built " || hasSubstr line "warning" then
      IO.println s!"  {line.trimAscii}"

def run (targets : Array Target) (opts : Options) (skipLake := false) : IO (Array BuildResult) := do
  if !skipLake then lakeBuild targets opts
  let tc ← findToolchain
  let env ← BuildEnv.discover opts tc
  targets.mapM (buildTargetWith env opts)

def printSummary (results : Array BuildResult) : IO Unit := do
  if results.size > 1 then
    IO.println "\n=== Shief Multi-App Build Summary ==="
    for r in results do
      IO.println s!"  {padRight r.appMod 22} -> {padRight r.outWasm.toString 24} | raw {fmtKB r.rawBytes} | gzip {fmtKB r.gzipBytes}"

end Shief.Build
