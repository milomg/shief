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
      Builds BOTH default apps:
        - Bench.Main           -> dist/shief_bench.wasm
        - Examples.CounterTodo -> dist/shief_todo.wasm

    lake exe shief-wasm --app Bench.Main --out dist/shief_bench.wasm
    lake exe shief-wasm --app Examples.CounterTodo --out dist/shief_todo.wasm
    lake exe shief-wasm --skip-lake ...
-/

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
  { appMod := "Examples.CounterTodo", outWasm := "dist/shief_todo.wasm" }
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
  "shief_flush_tick",
  "shief_on_async_resolve"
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
  "shief_lean_dispatch_event",
  "shief_lean_flush_tick",
  "shief_lean_on_async_resolve"
]

/-- Audits all C functions in `cPath` reachable from the 4 WASM entrypoints
    (`shief_lean_*`) for wasm32 scalar boxing (`lean_box_uint32/uint64/usize/float`). -/
private def auditHotBoxing (cPath : System.FilePath) : IO (Nat × Array String) := do
  let text ← IO.FS.readFile cPath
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

private def runCmd (cmd : String) (args : Array String) : IO Unit := do
  let argStr := String.intercalate " " args.toList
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

private def findLeanIncludeDir : IO System.FilePath := do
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

private def makeCFlags (optLevel : String) (leanInclude : System.FilePath) : Array String := #[
  "cc",
  "-target", "wasm32-freestanding",
  "-std=c11",
  optLevel,
  "-flto=thin",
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

private def srcToObjPath (src : System.FilePath) : System.FilePath :=
  let flat := (src.toString.replace "/" "__").replace ".c" ".o"
  System.FilePath.mk (".lake/build/wasm_obj/" ++ flat)

private def buildTarget (t : Target) (optLevel : String) (leanInclude : System.FilePath) : IO BuildResult := do
  let objDir : System.FilePath := ".lake/build/wasm_obj"
  IO.FS.createDirAll objDir
  if let some parent := t.outWasm.parent then
    IO.FS.createDirAll parent

  let appC := appModToIr t.appMod
  let initSym := appModToInitSym t.appMod
  let appSlug := t.appMod.replace "." "_"

  let mut leanUnits : Array System.FilePath := #[
    ".lake/build/ir/Shief/Runtime/Types.c",
    ".lake/build/ir/Shief/Runtime/OpBuf.c",
    ".lake/build/ir/Shief/Collection.c"
  ]
  let umbrellaC : System.FilePath := ".lake/build/ir/Shief.c"
  if ← umbrellaC.pathExists then
    leanUnits := leanUnits.push umbrellaC
  leanUnits := leanUnits.push appC

  let libleanrt : System.FilePath := "c/src/libleanrt_web.c"
  let bridgeC : System.FilePath := "c/src/shief_bridge.c"

  for src in (#[libleanrt, bridgeC] ++ leanUnits) do
    if !(← src.pathExists) then
      throw <| IO.userError s!"Missing source file: {src} (run `lake build` first)"

  let cflags := makeCFlags optLevel leanInclude
  let mut objs : Array String := #[]

  for src in (#[libleanrt] ++ leanUnits) do
    let obj := srcToObjPath src
    objs := objs.push obj.toString
    runCmd "zig" (cflags ++ #["-c", src.toString, "-o", obj.toString])

  let bridgeObj := System.FilePath.mk s!".lake/build/wasm_obj/c__src__shief_bridge__{appSlug}.o"
  objs := objs.push bridgeObj.toString
  runCmd "zig" (cflags ++ #[s!"-DSHIEF_APP_INIT={initSym}", "-c", bridgeC.toString, "-o", bridgeObj.toString])

  let ldflags : Array String := #[
    "cc",
    "-target", "wasm32-freestanding",
    optLevel,
    "-flto=thin",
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
    "-Wl,--export=shief_flush_tick",
    "-Wl,--export=shief_on_async_resolve",
    "-o", t.outWasm.toString
  ]
  runCmd "zig" (ldflags ++ objs)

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

  let (imports, exports) ← inspectWasm t.outWasm

  IO.println s!"\n=== WASM Verification: {t.appMod} ({t.outWasm}) ==="
  IO.println s!"App init: {initSym}"
  IO.println s!"Imports : {imports.toList}"
  IO.println s!"Exports : {exports.toList}"

  let unexpectedImports := imports.filter (fun imp => !expectedImports.contains imp)
  if !unexpectedImports.isEmpty then
    throw <| IO.userError s!"Unexpected WASM imports: {unexpectedImports.toList}"

  let missingExports := expectedExports.filter (fun exp => !exports.contains exp)
  if !missingExports.isEmpty then
    throw <| IO.userError s!"Missing WASM exports: {missingExports.toList}"

  let (reachableCount, boxingIssues) ← auditHotBoxing appC
  if boxingIssues.isEmpty then
    IO.println s!"Boxing audit ({t.appMod}): PASS (0 lean_box_uint32/uint64/usize/float across {reachableCount} reachable functions)"
  else
    IO.println s!"Boxing audit ({t.appMod}): WARN ({boxingIssues.size} issue(s) across {reachableCount} reachable functions):"
    for issue in boxingIssues do
      IO.println s!"  - {issue}"

  let rawBytes := (← IO.FS.readBinFile t.outWasm).size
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

private def parseArgs (args : List String) : Except String (Option String × Option String × Bool × Option String) :=
  go args none none false none
where
  go (rest : List String) (app out : Option String) (skipLake : Bool) (opt : Option String)
      : Except String (Option String × Option String × Bool × Option String) :=
    match rest with
    | [] => .ok (app, out, skipLake, opt)
    | "--app" :: v :: tl => go tl (some v) out skipLake opt
    | "--out" :: v :: tl => go tl app (some v) skipLake opt
    | "--opt" :: v :: tl => go tl app out skipLake (some v)
    | "--skip-lake" :: tl => go tl app out true opt
    | flag :: _ => .error s!"Unknown or incomplete argument: {flag}"

end Shief.Build

open Shief.Build in
def main (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .error msg =>
    IO.eprintln s!"Error: {msg}"
    IO.eprintln "Usage: lake exe shief-wasm [--app <Mod>] [--out <Path>] [--opt -O3|-Oz] [--skip-lake]"
    return 1
  | .ok (appOpt, outOpt, skipLake, optArg) =>
    let envOpt ← IO.getEnv "SHIEF_OPT"
    let optLevel := optArg.getD (envOpt.getD "-O3")
    let targets : Array Target :=
      match appOpt with
      | some appMod =>
        let outPath :=
          match outOpt with
          | some p => System.FilePath.mk p
          | none =>
            let last := (appMod.splitOn ".").getLastD "app"
            System.FilePath.mk s!"dist/shief_{last.toLower}.wasm"
        #[{ appMod, outWasm := outPath }]
      | none => defaultTargets

    if !skipLake then
      let mut libs : Array String := #["Shief"]
      for t in targets do
        let lib := appModTopLib t.appMod
        if !libs.contains lib then
          libs := libs.push lib
      runCmd "lake" (#["build"] ++ libs)

    let leanInclude ← findLeanIncludeDir
    let mut results : Array BuildResult := #[]
    for t in targets do
      let res ← buildTarget t optLevel leanInclude
      results := results.push res

    if results.size > 1 then
      IO.println "\n=== Shief Multi-App Build Summary ==="
      for r in results do
        let bstatus := if r.boxingIssues.isEmpty then "PASS (0)" else s!"WARN ({r.boxingIssues.size})"
        IO.println s!"  {padRight r.appMod 22} -> {padRight r.outWasm.toString 24} | raw {r.rawBytes} B ({fmtKB r.rawBytes}) | gzip {r.gzipBytes} B ({fmtKB r.gzipBytes}) | boxing: {bstatus}"
    return 0
