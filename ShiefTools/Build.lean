/-
  Shief.Build — Pure Lean 4 → wasm32-freestanding AOT Build & Verification Driver

  Replaces all external Python build scripts with a self-contained Lean 4 CLI
  (`lake exe shief-wasm`). Compiles Lean-emitted C11 IR + `libleanrt_web.c` +
  `shief_bridge.c` via `zig cc -target wasm32-freestanding`, optionally runs
  `wasm-opt -Oz`, parses the resulting WASM binary in pure Lean to verify
  imports/exports, audits emitted C for hot-path scalar boxing, and reports
  exact raw + gzip (-9) binary sizes.

  Usage:
    lake exe shief-wasm
      Builds the default apps:
        - Bench.Main           -> dist/shief_bench.wasm
        - Examples.CounterTodo -> dist/shief_todo.wasm
        - Examples.Dashboard   -> dist/shief_dashboard.wasm
        - Examples.Whiteboard  -> dist/shief_whiteboard.wasm
        - Examples.Playground  -> dist/shief_playground.wasm
        - Examples.Interop     -> dist/shief_interop.wasm
        - Examples.Nested      -> dist/shief_nested.wasm
        - Examples.Tree        -> dist/shief_tree.wasm
        - Examples.Wide        -> dist/shief_wide.wasm
        - Examples.Catalog     -> dist/shief_catalog.wasm

    lake exe shief-wasm --app Bench.Main --out dist/shief_bench.wasm
    lake exe shief-wasm --app Examples.CounterTodo --out dist/shief_todo.wasm
    lake exe shief-wasm --skip-lake ...

  The CLI entry point is `ShiefTools.Main`; `lake exe shief-dev` (`ShiefTools.Dev`) calls `run`
  with `Options.devDefault`. Compile and link steps are skipped when their inputs and flags
  are unchanged (see "Build cache").
-/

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
  boxingIssues  : Array String

def defaultTargets : Array Target := #[
  { appMod := "Bench.Main",           outWasm := "dist/shief_bench.wasm" },
  { appMod := "Examples.CounterTodo", outWasm := "dist/shief_todo.wasm" },
  { appMod := "Examples.Dashboard",   outWasm := "dist/shief_dashboard.wasm" },
  { appMod := "Examples.Whiteboard",  outWasm := "dist/shief_whiteboard.wasm" },
  { appMod := "Examples.Playground",  outWasm := "dist/shief_playground.wasm" },
  { appMod := "Examples.Interop",     outWasm := "dist/shief_interop.wasm" },
  { appMod := "Examples.Nested",      outWasm := "dist/shief_nested.wasm" },
  { appMod := "Examples.Tree",        outWasm := "dist/shief_tree.wasm" },
  { appMod := "Examples.Wide",        outWasm := "dist/shief_wide.wasm" },
  { appMod := "Examples.Catalog",     outWasm := "dist/shief_catalog.wasm" }
]

def expectedImports : Array (String × String) := #[
  ("env", "shief_flush"),
  ("env", "shief_panic")
]

def expectedExports : Array String := #[
  "memory",
  "shief_init",
  "shief_dispatch_event",
  "shief_ingress_ptr",
  "shief_ingress_cap",
  "shief_ingress_ensure",
  "shief_route_ptr"
]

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

/-! ### Pure Lean 4 WASM Binary Import/Export Inspector -/

private def readUleb128 (data : ByteArray) (pos : Nat) : Except String (Nat × Nat) :=
  go pos 0 0
where
  go (p shift acc : Nat) : Except String (Nat × Nat) :=
    if h : p < data.size then
      let b := data[p].toNat
      let acc' := acc ||| ((b &&& 0x7F) <<< shift)
      if (b &&& 0x80) == 0 then
        .ok (acc', p + 1)
      else if shift >= 35 then
        .error "WASM ULEB128 overflow"
      else
        go (p + 1) (shift + 7) acc'
    else
      .error "Unexpected EOF reading ULEB128"

private def readUtf8Name (data : ByteArray) (pos : Nat) : Except String (String × Nat) := do
  let (len, p) ← readUleb128 data pos
  if p + len > data.size then
    throw "Unexpected EOF reading WASM string"
  let slice := data.extract p (p + len)
  match String.fromUTF8? slice with
  | some s => pure (s, p + len)
  | none   => throw "Invalid UTF-8 in WASM section"

private def skipLimits (data : ByteArray) (pos : Nat) : Except String Nat := do
  if h : pos < data.size then
    let flags := data[pos].toNat
    let (_, p1) ← readUleb128 data (pos + 1)
    if (flags &&& 1) != 0 then
      let (_, p2) ← readUleb128 data p1
      pure p2
    else
      pure p1
  else
    throw "Unexpected EOF reading WASM limits"

private def parseImportSection (data : ByteArray) (pos : Nat) : Except String (Array (String × String)) := do
  let (cnt, p0) ← readUleb128 data pos
  let mut p := p0
  let mut out : Array (String × String) := #[]
  for _ in [:cnt] do
    let (modName, p1) ← readUtf8Name data p
    let (itemName, p2) ← readUtf8Name data p1
    if h : p2 < data.size then
      let kind := data[p2].toNat
      out := out.push (modName, itemName)
      match kind with
      | 0 => -- func
        let (_, p3) ← readUleb128 data (p2 + 1)
        p := p3
      | 1 => -- table
        p ← skipLimits data (p2 + 2)
      | 2 => -- memory
        p ← skipLimits data (p2 + 1)
      | 3 => -- global
        p := p2 + 3
      | _ => throw s!"Unknown WASM import kind {kind}"
    else
      throw "Unexpected EOF in WASM import entry"
  pure out

private def parseExportSection (data : ByteArray) (pos : Nat) : Except String (Array String) := do
  let (cnt, p0) ← readUleb128 data pos
  let mut p := p0
  let mut out : Array String := #[]
  for _ in [:cnt] do
    let (name, p1) ← readUtf8Name data p
    if p1 >= data.size then
      throw "Unexpected EOF in WASM export entry"
    let (_, p2) ← readUleb128 data (p1 + 1)
    out := out.push name
    p := p2
  pure out

private def inspectWasm (wasmPath : System.FilePath) : IO (Array (String × String) × Array String) := do
  let data ← IO.FS.readBinFile wasmPath
  if data.size < 8 ||
     data[0]! != 0x00 || data[1]! != 0x61 || data[2]! != 0x73 || data[3]! != 0x6D then
    throw <| IO.userError s!"Invalid WASM magic in {wasmPath}"
  let mut pos := 8
  let mut imports : Array (String × String) := #[]
  let mut exports : Array String := #[]
  while pos < data.size do
    let secId := data[pos]!.toNat
    match readUleb128 data (pos + 1) with
    | .error err => throw <| IO.userError err
    | .ok (secLen, secStart) =>
      let secEnd := secStart + secLen
      if secId == 2 then
        match parseImportSection data secStart with
        | .error err => throw <| IO.userError err
        | .ok imps   => imports := imps
      else if secId == 7 then
        match parseExportSection data secStart with
        | .error err => throw <| IO.userError err
        | .ok exps   => exports := exps
      pos := secEnd
  pure (imports, exports)

/-! ### Pure Lean 4 Hot-Path Scalar Boxing Audit -/

private def boxingSyms : Array String := #[
  "lean_box_uint32",
  "lean_box_uint64",
  "lean_box_usize",
  "lean_box_float"
]

private def extractFnName (header : String) : Option String :=
  match header.splitOn "(" with
  | beforeParen :: _ =>
    let tokens := (beforeParen.trimAscii.toString.splitOn " ").filter (!·.isEmpty)
    tokens.getLast?
  | [] => none

private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_'

private def containsWord (text word : String) : Bool :=
  if word.isEmpty then false
  else
    let parts := text.splitOn word
    if parts.length <= 1 then false
    else
      let rec check : List String → Bool
        | [] => false
        | [_] => false
        | prev :: next :: rest =>
          let prevOk := match prev.toList.getLast? with
            | none => true
            | some c => !isIdentChar c
          let nextOk := match next.toList.head? with
            | none => true
            | some c => !isIdentChar c
          if prevOk && nextOk then true else check (next :: rest)
      check parts

private def entryPointFns : Array String := #[
  "shief_lean_init",
  "shief_lean_dispatch_event"
]

/-- Audits all C functions in `cPaths` reachable from the WASM entrypoints
    (`shief_lean_*`) for wasm32 scalar boxing (`lean_box_uint32/uint64/usize/float`). -/
private def auditHotBoxing (cPaths : Array System.FilePath) : IO (Nat × Array String) := do
  let mut text := ""
  for cPath in cPaths do
    text := text ++ (← IO.FS.readFile cPath) ++ "\n"
  let lines := text.splitOn "\n"
  -- 1. Parse all top-level function definitions (name, header, body)
  let mut fnNames : Array String := #[]
  let mut fnHeaders : Array String := #[]
  let mut fnBodies : Array String := #[]
  let mut curName : Option String := none
  let mut curHeader : String := ""
  let mut curBody : Array String := #[]

  for line in lines do
    let trimmed := line.trimAscii.toString
    if (line.startsWith "LEAN_EXPORT " || line.startsWith "static ") &&
       hasSubstr line "(" && line.endsWith "{" then
      if let some nm := curName then
        fnNames := fnNames.push nm
        fnHeaders := fnHeaders.push curHeader
        fnBodies := fnBodies.push (String.intercalate "\n" curBody.toList)
      curName := extractFnName trimmed
      curHeader := trimmed
      curBody := #[]
    else if curName.isSome then
      curBody := curBody.push line

  if let some nm := curName then
    fnNames := fnNames.push nm
    fnHeaders := fnHeaders.push curHeader
    fnBodies := fnBodies.push (String.intercalate "\n" curBody.toList)

  -- 2. BFS reachability from WASM entrypoints
  let n := fnNames.size
  let mut visited : Array Bool := Array.replicate n false
  let mut queue : Array Nat := #[]
  for i in [:n] do
    if entryPointFns.contains fnNames[i]! then
      visited := visited.set! i true
      queue := queue.push i

  let mut head : Nat := 0
  while head < queue.size do
    let u := queue[head]!
    head := head + 1
    let body := fnBodies[u]!
    for v in [:n] do
      if !visited[v]! then
        let callee := fnNames[v]!
        if hasSubstr body callee && containsWord body callee then
          visited := visited.set! v true
          queue := queue.push v

  -- 3. Check every reachable function for scalar boxing
  let mut issues : Array String := #[]
  for idx in queue do
    let hdr := fnHeaders[idx]!
    let body := fnBodies[idx]!
    for sym in boxingSyms do
      if hasSubstr body sym then
        issues := issues.push s!"{hdr} calls {sym}"
  pure (queue.size, issues)

/-! ### Process & Toolchain Helpers -/

/-- Runs a command. With `quiet`, output is captured instead of streamed: it becomes the
    error message on failure (so the dev server can show it) and is dropped on success. -/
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

/-! ### Build cache

Each compile and link step stores a key (a hash of its input contents and flags) next to its
output, in `<output>.key`. A step whose key matches is skipped. -/

private def stepKey (inputs : Array String) (flags : Array String) : UInt64 :=
  inputs.foldl (fun h s => mixHash h (hash s)) (hash (String.intercalate " " flags.toList))

private def keyPath (out : System.FilePath) : System.FilePath :=
  ⟨out.toString ++ ".key"⟩

private def upToDate (out : System.FilePath) (key : UInt64) : IO Bool := do
  unless (← out.pathExists) && (← (keyPath out).pathExists) do return false
  return (← IO.FS.readFile (keyPath out)).trimAscii.toString == toString key

/-- Compiles `src` to `obj` unless its cached key matches. Returns the key and whether it ran. -/
private def compileC (flags : Array String) (src obj : System.FilePath) (quiet : Bool)
    : IO (UInt64 × Bool) := do
  let key := stepKey #[← IO.FS.readFile src] flags
  if ← upToDate obj key then return (key, false)
  runCmd "zig" (flags ++ #["-c", src.toString, "-o", obj.toString]) quiet
  IO.FS.writeFile (keyPath obj) (toString key)
  return (key, true)

/-! ### Core library code on demand

The WASM build compiles only this package's modules. Code that calls a function compiled in
the toolchain's `Init`, `Std` or `Lean` (such as `String.splitOn` or `Nat.repr`) fails to
link. `linkResolving` then looks up which module defines each undefined symbol in the
toolchain's native archives, compiles that module's C (generated with `lean -c` from the
toolchain's sources) and links again, until nothing is undefined. A module's constants are
initialized lazily on first use (`lean_once_cell_t`), so its initializer is not needed; its
`initialize` / `builtin_initialize` state is not available.

Generated C is cached per toolchain in `.lake/build/wasm_core/<toolchain>/`; the modules an
app needed are listed in `<app>.wasm.core`, so the next link starts with them. -/

/-- `initialize_<this>` is the initializer of module `m`. -/
private def mangleModule (m : String) : String :=
  "_".intercalate ((m.splitOn ".").map (·.replace "_" "__"))

private def coreCacheDir (sysroot : System.FilePath) : System.FilePath :=
  ".lake/build/wasm_core" / (sysroot.fileName.getD "toolchain")

/-- Symbol → defining module, for every function in the toolchain's `Init`, `Std` and
    `Lean` archives. Built with `nm` once per toolchain and cached. -/
private def coreSymbolIndex (sysroot : System.FilePath) : IO (Std.HashMap String String) := do
  let cache := coreCacheDir sysroot / "symbols.txt"
  unless ← cache.pathExists do
    -- Module of each object, from the `initialize_<module>` it defines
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
    -- `nm -A` prints `archive:member: addr type symbol`, one object after another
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

/-- C for toolchain module `m`, generated with the toolchain's `lean -c` and cached. -/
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

/-- The undefined symbols in a `wasm-ld` error log. -/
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

/-- Source modules of this package reachable from `m` through imports, with their imports. -/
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

/-- `Shief.Compiler*` modules only run at elaboration time; the WASM build links stubs
    for their initializers (which still initialize the runtime modules they import). -/
private def isCompileTimeOnly (m : String) : Bool :=
  m == "Shief.Compiler" || m.startsWith "Shief.Compiler."

private def initSym (m : String) : String :=
  "initialize_shief_" ++ m.replace "." "_"

private def stubSource (closure : Array (String × Array String)) : String := Id.run do
  let mut out := "#include <lean/lean.h>\n\n"
  let known := closure.map (·.1)
  for (m, _) in closure do
    unless isCompileTimeOnly m do
      out := out ++ s!"extern lean_obj_res {initSym m}(uint8_t builtin);\n"
  for (m, imports) in closure do
    if isCompileTimeOnly m then
      out := out ++ s!"LEAN_EXPORT lean_obj_res {initSym m}(uint8_t builtin) \{\n"
      for i in imports do
        if known.contains i && !isCompileTimeOnly i then
          out := out ++ s!"    lean_dec_ref({initSym i}(builtin));\n"
      out := out ++ "    return lean_io_result_mk_ok(lean_box(0));\n}\n"
  return out

private def appModToIr (appMod : String) : System.FilePath :=
  let parts := appMod.splitOn "."
  let rel := String.intercalate "/" parts ++ ".c"
  System.FilePath.mk (".lake/build/ir/" ++ rel)

private def appModToInitSym (appMod : String) : String :=
  "initialize_shief_" ++ appMod.replace "." "_"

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

/-- How to build. `dev` trades size and speed of the output for build time: no LTO, no
    `wasm-opt`, no boxing audit or gzip report, and captured tool output. -/
structure Options where
  optLevel : String := "-O3"
  dev      : Bool   := false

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
  s!"-I{leanInclude}"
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

  let initSym := appModToInitSym t.appMod
  let appSlug := t.appMod.replace "." "_"

  -- Every non-compile-time module the app imports, plus generated initializer stubs
  let closure ← moduleClosure t.appMod
  let runtimeMods := (closure.map (·.1)).filter (!isCompileTimeOnly ·)
  let mut leanUnits : Array System.FilePath := runtimeMods.map appModToIr
  let stubC : System.FilePath := objDir / s!"stubs_{appSlug}.c"
  IO.FS.writeFile stubC (stubSource closure)
  leanUnits := leanUnits.push stubC
  let userUnits := (runtimeMods.filter (!·.startsWith "Shief")).map appModToIr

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
    "-Wl,--gc-sections",
    "-Wl,--strip-all",
    "-Wl,-z,stack-size=65536",
    "-Wl,--initial-memory=524288",
    "-Wl,--max-memory=67108864",
    "-Wl,--export-memory",
    "-Wl,--export=shief_init",
    "-Wl,--export=shief_dispatch_event",
    "-Wl,--export=shief_ingress_ptr",
    "-Wl,--export=shief_ingress_cap",
    "-Wl,--export=shief_ingress_ensure",
    "-Wl,--export=shief_route_ptr",
    "-o", t.outWasm.toString
  ]
  -- Toolchain modules this app needed last time (see "Core library code on demand")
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

  -- The link key covers the objects and flags (`wasm-opt` runs only in release builds, whose
  -- flags differ from dev builds, so the key also identifies the post-processed output)
  let mut linkKey := stepKey (objKeys ++ coreKeys) (ldflags ++ #[toString opts.dev])
  let relink := !(← upToDate t.outWasm linkKey)
  if relink then
    unless quiet do IO.println s!"+ zig {String.intercalate " " (ldflags ++ objs).toList}"
    -- Link; while symbols are undefined, add the toolchain modules that define them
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
        runCmd wasmOpt #[
          "-Oz",
          "--enable-bulk-memory",
          "--enable-sign-ext",
          "--enable-nontrapping-float-to-int",
          t.outWasm.toString,
          "-o", tmpOpt.toString
        ]
        IO.FS.rename tmpOpt t.outWasm
    IO.FS.writeFile (keyPath t.outWasm) (toString linkKey)

  let (imports, exports) ← inspectWasm t.outWasm

  let unexpectedImports := imports.filter (fun imp => !expectedImports.contains imp)
  if !unexpectedImports.isEmpty then
    throw <| IO.userError s!"Unexpected WASM imports in {t.outWasm}: {unexpectedImports.toList}"

  let missingExports := expectedExports.filter (fun exp => !exports.contains exp)
  if !missingExports.isEmpty then
    throw <| IO.userError s!"Missing WASM exports in {t.outWasm}: {missingExports.toList}"

  let rawBytes := (← IO.FS.readBinFile t.outWasm).size

  if opts.dev then
    let ms := (← IO.monoMsNow) - t0
    let what := if relink then s!"{compiled} C unit(s) compiled, relinked" else "up to date"
    IO.println s!"  {padRight t.appMod 22} {what} -> {t.outWasm} ({fmtKB rawBytes}, {ms} ms)"
    return { appMod := t.appMod, outWasm := t.outWasm, rawBytes, gzipBytes := 0, boxingIssues := #[] }

  IO.println s!"\n=== WASM Verification: {t.appMod} ({t.outWasm}) ==="
  IO.println s!"App init: {initSym}"
  IO.println s!"Imports : {imports.toList}"
  IO.println s!"Exports : {exports.toList}"
  IO.println s!"Objects : {compiled} of {objs.size} compiled, {if relink then "relinked" else "link up to date"}"

  let (reachableCount, boxingIssues) ← auditHotBoxing (userUnits.push ".lake/build/ir/Shief/Collection.c")
  if boxingIssues.isEmpty then
    IO.println s!"Boxing audit ({t.appMod}): PASS (0 lean_box_uint32/uint64/usize/float across {reachableCount} reachable functions)"
  else
    IO.println s!"Boxing audit ({t.appMod}): WARN ({boxingIssues.size} issue(s) across {reachableCount} reachable functions):"
    for issue in boxingIssues do
      IO.println s!"  - {issue}"

  let gzBytes ← gzipSize t.outWasm
  IO.println s!"Output  : {t.outWasm}"
  IO.println s!"Raw size: {rawBytes} bytes ({fmtKB rawBytes})"
  IO.println s!"Gzip(-9): {gzBytes} bytes ({fmtKB gzBytes})"

  pure {
    appMod := t.appMod
    outWasm := t.outWasm
    rawBytes := rawBytes
    gzipBytes := gzBytes
    boxingIssues := boxingIssues
  }

/-- Runs `lake build` on Shief and every library the targets live in. In dev mode the output
    is captured: progress lines are echoed, and on failure the whole log becomes the error. -/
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
    -- Drop Lake's `trace:` lines (the full `lean` command line of each failed job)
    let lines := (log.splitOn "\n").filter (!·.startsWith "trace:")
    throw <| IO.userError ("\n".intercalate lines).trimAscii.toString
  for line in log.splitOn "\n" do
    if hasSubstr line "Built " || hasSubstr line "warning" then
      IO.println s!"  {line.trimAscii}"

/-- Builds the Lean libraries (unless `skipLake`), then every target. -/
def run (targets : Array Target) (opts : Options) (skipLake := false) : IO (Array BuildResult) := do
  if !skipLake then
    lakeBuild targets opts
  let leanInclude ← findLeanIncludeDir
  targets.mapM (buildTarget · opts leanInclude)

def printSummary (results : Array BuildResult) : IO Unit := do
  if results.size > 1 then
    IO.println "\n=== Shief Multi-App Build Summary ==="
    for r in results do
      let bstatus := if r.boxingIssues.isEmpty then "PASS (0)" else s!"WARN ({r.boxingIssues.size})"
      IO.println s!"  {padRight r.appMod 22} -> {padRight r.outWasm.toString 24} | raw {r.rawBytes} B ({fmtKB r.rawBytes}) | gzip {r.gzipBytes} B ({fmtKB r.gzipBytes}) | boxing: {bstatus}"

/-- The target for `--app Mod [--out path]`, or the default targets. -/
def selectTargets (apps : Array String) (out : Option String) : Array Target :=
  if apps.isEmpty then defaultTargets
  else apps.map fun appMod =>
    let outWasm := match out, apps.size with
      | some p, 1 => System.FilePath.mk p
      | _, _ =>
        let last := (appMod.splitOn ".").getLastD "app"
        match defaultTargets.find? (·.appMod == appMod) with
        | some t => t.outWasm
        | none => System.FilePath.mk s!"dist/shief_{last.toLower}.wasm"
    { appMod, outWasm }

end Shief.Build
