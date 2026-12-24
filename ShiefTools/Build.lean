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

structure Toolchain where
  sysroot : System.FilePath
  clang   : String
  lld     : String

structure Options where
  optLevel : String := "-Oz"
  dev      : Bool   := false
  names    : Bool   := false

def Options.devDefault : Options := { optLevel := "-O1", dev := true }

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
  (if opts.dev then #[] else #["-flto", "-fmerge-all-constants"]) ++ #[
    "-ffunction-sections", "-fdata-sections", "-fno-exceptions", "-fno-stack-protector",
    "-DNDEBUG", "-DLEAN_EMSCRIPTEN",
    "-mbulk-memory", "-msign-ext", "-mnontrapping-fptoint", "-mtail-call",
    "-Wno-unused-parameter", "-Wno-unused-label", "-Wno-unused-but-set-variable",
    "-Wno-incompatible-pointer-types-discards-qualifiers",
    s!"-I{tc.sysroot / "include"}", "-isystem", (tc.sysroot / "include" / "clang").toString,
    "-include", rcHeader.toString ]

private def ldFlags (opts : Options) (outWasm : System.FilePath) : Array String :=
  #[ "-flavor", "wasm", "-m", "wasm32", "--no-entry", "--gc-sections" ] ++
  (if opts.names then #[] else #["--strip-all"]) ++
  (if opts.dev then #[] else
    (if opts.names then #[] else #["--compress-relocations"]) ++
    #["--mllvm=--enable-merge-functions", "--mllvm=--mergefunc-use-aliases"]) ++ #[
    "-z", "stack-size=1048576", "--initial-memory=2097152", "--max-memory=67108864",
    "--export-memory", "-o", outWasm.toString ]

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

private structure IrInfo where
  mod         : String
  path        : System.FilePath
  initSym     : String
  deps        : Array String
  compileTime : Bool
  deriving Inhabited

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

private def coreCacheDir (sysroot : System.FilePath) : System.FilePath :=
  ".lake/build/wasm_core" / (sysroot.fileName.getD "toolchain")

private def coreSymbolIndex (sysroot : System.FilePath) : IO (Std.HashMap String String) := do
  let cache := coreCacheDir sysroot / "symbols.txt"
  unless ← cache.pathExists do
    let srcRoot := sysroot / "src" / "lean"
    let mut byInit : Std.HashMap String String := {}
    for top in #["Init", "Std"] do
      for p in ← (srcRoot / top).walkDir do
        if p.extension == some "lean" then
          let rel := ((p.withExtension "").toString.drop (srcRoot.toString.length + 1)).toString
          let m := ".".intercalate (rel.splitOn "/")
          let mangled := "_".intercalate ((m.splitOn ".").map (·.replace "_" "__"))
          byInit := byInit.insert ("initialize_" ++ mangled) m
    let libs := #["libInit.a", "libStd.a"].map fun (l : String) => (sysroot / "lib" / "lean" / l).toString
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

private def stripPrefix? (s p : String) : Option String :=
  (s.dropPrefix? p).map (·.toString)

private def stripSuffix? (s p : String) : Option String :=
  (s.dropSuffix? p).map (·.toString)

private def parseUnaryCall? (line fn : String) : Option String := do
  let rest ← stripPrefix? line (fn ++ "(")
  let arg ← stripSuffix? rest ");"
  if arg.contains '(' || arg.contains ')' || arg.contains ',' || arg.contains ';' then none
  else some arg

private def parseSetLine? (line fn var : String) (idx : Nat) : Option String := do
  let rest ← stripPrefix? line s!"{fn}({var}, {idx}, "
  stripSuffix? rest ");"

private def hexU64 (x : UInt64) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut out := ""
  for i in [0:16] do
    let nib := ((x >>> ((15 - i) * 4).toUInt64) &&& 0xF).toNat
    out := out.push digits[nib]!
  return out

private def emitCallRun (out : Array String) (orig shiefFn : String) (pfx : Nat → String) (args : Array String) (maxK : Nat := 6) : Array String := Id.run do
  let mut acc := out
  let mut i := 0
  while i < args.size do
    let k := min (args.size - i) maxK
    if k >= 2 then
      acc := acc.push s!"{shiefFn}{k}({pfx i}{", ".intercalate (args.extract i (i + k)).toList});"
      i := i + k
    else
      acc := acc.push s!"{orig}({pfx i}{args[i]!});"
      i := i + 1
  return acc

private def splitOnce (s sep : String) : Option (String × String) :=
  match s.splitOn sep with
  | a :: b :: rest => some (a, sep.intercalate (b :: rest))
  | _ => none

private def parseAnySetLine? (line fn : String) : Option (String × Nat × String) := do
  let rest ← stripPrefix? line (fn ++ "(")
  let inner ← stripSuffix? rest ");"
  let (var, r1) ← splitOnce inner ", "
  let (idxS, val) ← splitOnce r1 ", "
  let idx ← idxS.toNat?
  return (var, idx, val)

private def parsePushLine? (line : String) : Option (String × String × String) := do
  let [lhs, rhs] := line.splitOn " = lean_array_push(" | none
  let inner ← stripSuffix? rhs ");"
  let [arr, val] := (inner.splitOn ", ").map (·.trimAscii.toString) | none
  if val.contains '(' || val.contains ')' || val.contains ',' then none
  else some (lhs, arr, val)

private def isIdentStart (b : UInt8) : Bool :=
  (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || b == 95

private def isIdentCont (b : UInt8) : Bool :=
  isIdentStart b || (b >= 48 && b <= 57)

private def skipCString (bs : ByteArray) (i : Nat) : Nat := Id.run do
  let n := bs.size
  let mut j := i + 1
  while j < n do
    let c := bs[j]!
    j := j + 1
    if c == 92 && j < n then j := j + 1
    else if c == 34 then break
  return j

private def forEachIdent (s : String) (f : String → α → α) (init : α) : α := Id.run do
  let bs := s.toUTF8
  let n := bs.size
  let mut acc := init
  let mut i := 0
  while i < n do
    let b := bs[i]!
    if b == 34 then i := skipCString bs i
    else if isIdentStart b then
      let start := i
      i := i + 1
      while i < n && isIdentCont bs[i]! do i := i + 1
      acc := f (String.fromUTF8! (bs.extract start i)) acc
    else i := i + 1
  return acc

private def braceDelta (s : String) : Int := Id.run do
  let bs := s.toUTF8
  let n := bs.size
  let mut delta : Int := 0
  let mut i := 0
  while i < n do
    let b := bs[i]!
    if b == 34 then i := skipCString bs i
    else
      if b == 123 then delta := delta + 1
      else if b == 125 then delta := delta - 1
      i := i + 1
  return delta

private inductive ObjArg where
  | ref (vname : String)
  | raw (expr : String)
  deriving Inhabited

private inductive StaticCand where
  | str      (vname rhs : String) (pname? : Option String) (lit? : Option String)
  | clos0    (vname pname fnS arS : String)
  | closN    (vname pname fnS arS : String) (args : Array ObjArg)
  | ctorN    (vname rhs pname tagS : String) (args : Array ObjArg)
  | ctorS8   (vname pname tagS : String) (lo hi : UInt32) (args : Array ObjArg)
  | arrN     (vname pname : String) (args : Array ObjArg)
  | emptyArr (vname rhs : String)
  deriving Inhabited

private def StaticCand.vname : StaticCand → String
  | .str v .. | .clos0 v .. | .closN v .. | .ctorN v .. | .ctorS8 v .. | .arrN v .. | .emptyArr v .. => v

private def StaticCand.pname? : StaticCand → Option String
  | .str _ _ p _ => p
  | .clos0 _ p .. | .closN _ p .. | .ctorN _ _ p .. | .ctorS8 _ p .. | .arrN _ p .. => some p
  | .emptyArr .. => none

private def extractStrLit? (rhs : String) : Option String := do
  let (_, after) ← splitOnce rhs ".m_data = \""
  let lit ← stripSuffix? after "\"};"
  if hasSubstr lit "\\000" || hasSubstr lit "\\x00" then none
  else some lit

private def parseObjArgs? (inner : String) (expected : Nat) : Option (Array ObjArg) := do
  let parts := (inner.splitOn ",").map (·.trimAscii.toString)
  if parts.length != expected then none
  let mut out : Array ObjArg := Array.mkEmpty expected
  for p in parts do
    if let some rest := stripPrefix? p "((lean_object*)&" then
      let v ← stripSuffix? rest ")"
      out := out.push (.ref v)
    else if p.startsWith "((lean_object*)(((size_t)(" then
      out := out.push (.raw p)
    else
      return ← none
  return out

private def extractClos? (rhs : String) : Option (String × String × Option (Array ObjArg)) := do
  let (_, afterFun) ← splitOnce rhs ".m_fun = (void*)"
  let (fnS, afterAr) ← splitOnce afterFun ", .m_arity = "
  let (arS, tail) ← splitOnce afterAr ", .m_num_fixed = "
  if tail == "0, .m_objs = {} };" || tail == "0};" then
    return (fnS, arS, none)
  let (kS, rest) ← splitOnce tail ", .m_objs = {"
  let k ← kS.toNat?
  if k < 1 || k > 4 then none
  let inner ← (stripSuffix? rest "} };") <|> (stripSuffix? rest "}};")
  let args ← parseObjArgs? inner k
  return (fnS, arS, some args)

private def extractCtor0Scalar? (rhs : String) : Option (String × Array ObjArg) := do
  let (_, afterSz) ← splitOnce rhs "+ 0, .m_other = "
  let (kS, afterK) ← splitOnce afterSz ", .m_tag = "
  let k ← kS.toNat?
  if k < 1 || k > 4 then none
  let (tagS, afterTag) ← splitOnce afterK "}, .m_objs = {"
  let inner ← (stripSuffix? afterTag "}};") <|> (stripSuffix? afterTag "} };")
  let args ← parseObjArgs? inner k
  return (tagS, args)

private def parseScalarLit8? (rest : String) : Option (UInt32 × UInt32) := do
  let inner ← stripSuffix? rest ")"
  let bs := (inner.splitOn ",").map (·.trimAscii.toString)
  if bs.length != 8 then none
  let mut vals : Array UInt32 := Array.mkEmpty 8
  for b in bs do
    let v ← b.toNat?
    vals := vals.push v.toUInt32
  let lo := vals[0]! ||| (vals[1]! <<< 8) ||| (vals[2]! <<< 16) ||| (vals[3]! <<< 24)
  let hi := vals[4]! ||| (vals[5]! <<< 8) ||| (vals[6]! <<< 16) ||| (vals[7]! <<< 24)
  return (lo, hi)

private def extractCtorS8? (rhs : String) : Option (String × UInt32 × UInt32 × Array ObjArg) := do
  let (_, afterSz) ← splitOnce rhs "+ 8, .m_other = "
  let (kS, afterK) ← splitOnce afterSz ", .m_tag = "
  let k ← kS.toNat?
  if k != 1 && k != 2 && k != 4 && k != 5 then none
  let (tagS, afterTag) ← splitOnce afterK "}, .m_objs = {"
  let inner ← (stripSuffix? afterTag "}};") <|> (stripSuffix? afterTag "} };")
  let (objsPart, litRest) ← splitOnce inner ",LEAN_SCALAR_PTR_LITERAL("
  let (lo, hi) ← parseScalarLit8? litRest
  let args ← parseObjArgs? objsPart k
  return (tagS, lo, hi, args)

private def extractArrN? (rhs : String) : Option (Array ObjArg) := do
  let (_, afterSz) ← splitOnce rhs ".m_size = "
  let (kS, afterK) ← splitOnce afterSz ", .m_capacity = "
  let k ← kS.toNat?
  if k < 1 || k > 4 then none
  let (_, afterData) ← splitOnce afterK ", .m_data = {"
  let inner ← (stripSuffix? afterData "}};") <|> (stripSuffix? afterData "} };")
  parseObjArgs? inner k

private def parsePtrAlias? (line vname : String) : Option String := do
  let rest ← stripPrefix? line "static const lean_object* "
  let (pname, rhs) ← splitOnce rest " = "
  if rhs == s!"(const lean_object*)&{vname};" then some pname else none

private def resolveObjArgs (valToPtr : Std.HashMap String String) (args : Array ObjArg) : String :=
  ", ".intercalate <| args.toList.map fun
    | .raw e => e
    | .ref v => match valToPtr.get? v with
      | some p => s!"(lean_object*){p}"
      | none => s!"((lean_object*)&{v})"

/-- Size-optimizing peephole over Lean-generated C IR: lazily unpacks static strings, closures,
0-scalar/8B-scalar ctors, and small arrays (unlocking `SHF_STRINGS` merging & omitting static
headers), weak-deduplicates remaining static strings, empty arrays, and raw-arg 0-scalar ctors
across TUs, and fuses alloc+set, standalone set runs, SSA array push chains, RC runs, and module
init checks/persistence. -/
private def compactLeanC (text : String) : String := Id.run do
  let lines := (text.splitOn "\n").toArray
  let n := lines.size
  -- Pass 1: discover static candidates & vname -> pname map
  let mut cands : Std.HashMap Nat StaticCand := {}
  let mut candOrder : Array Nat := #[]
  let mut candSyms : Std.HashMap String Unit := {}
  let mut valToPtr : Std.HashMap String String := {}
  let mut ptrLines : Std.HashMap Nat Unit := {}
  let parseCand (i : Nat) : Option (StaticCand × Bool) :=
    let line := lines[i]!
    let nextPtr (vname : String) : Option String :=
      if i + 1 < n then parsePtrAlias? lines[i + 1]! vname else none
    if let some rest := stripPrefix? line "static const lean_string_object " then
      (splitOnce rest " = ").map fun (vname, rhs) =>
        (.str vname rhs (nextPtr vname) (extractStrLit? rhs), true)
    else if let some rest := stripPrefix? line "static const lean_closure_object " then
      do
        let (vname, rhs) ← splitOnce rest " = "
        let (fnS, arS, args?) ← extractClos? rhs
        let pn ← nextPtr vname
        let c := match args? with
          | none => .clos0 vname pn fnS arS
          | some args => .closN vname pn fnS arS args
        return (c, true)
    else if let some rest := stripPrefix? line "static const lean_ctor_object " then
      do
        let (vname, rhs) ← splitOnce rest " = "
        let pn ← nextPtr vname
        if let some (tagS, args) := extractCtor0Scalar? rhs then
          return (.ctorN vname rhs pn tagS args, true)
        else if let some (tagS, lo, hi, args) := extractCtorS8? rhs then
          return (.ctorS8 vname pn tagS lo hi args, true)
        else none
    else if let some rest := stripPrefix? line "static const lean_array_object " then
      do
        let (vname, rhs) ← splitOnce rest " = "
        if hasSubstr rhs ".m_size = 0, .m_capacity = 0, .m_data = {}};" then
          return (.emptyArr vname rhs, false)
        else
          let args ← extractArrN? rhs
          let pn ← nextPtr vname
          return (.arrN vname pn args, true)
    else none
  for i in [0:n] do
    if let some (c, trackSyms) := parseCand i then
      cands := cands.insert i c
      candOrder := candOrder.push i
      if trackSyms then
        candSyms := candSyms.insert c.vname ()
        if let some pn := c.pname? then
          candSyms := candSyms.insert pn ()
          valToPtr := valToPtr.insert c.vname pn
          ptrLines := ptrLines.insert (i + 1) ()
  -- Pass 2: record non-candidate static references, total use counts, and whether any non-_init_ code uses a symbol
  let mut nonCandStatic : Std.HashMap String Unit := {}
  let mut useCount : Std.HashMap String Nat := {}
  let mut usedOutsideInit : Std.HashMap String Unit := {}
  let mut initBraceDepth : Int := 0
  for i in [0:n] do
    let line := lines[i]!
    if initBraceDepth == 0 && line.startsWith "static lean_object* _init_" && line.endsWith "{" then
      initBraceDepth := 1
    else if initBraceDepth > 0 then
      initBraceDepth := max 0 (initBraceDepth + braceDelta line)
    if ptrLines.contains i then continue
    if cands.contains i then
      if let some (_, rhs) := splitOnce line " = " then
        useCount := forEachIdent rhs (fun tok m =>
          if candSyms.contains tok then m.insert tok (m.getD tok 0 + 1) else m) useCount
      continue
    let isStaticInit :=
      line.startsWith "static const " || line.startsWith "const " ||
      line.startsWith "LEAN_EXPORT const " ||
      (line.startsWith "static " && hasSubstr line " = ")
    if isStaticInit then
      if let some (_, rhs) := splitOnce line " = " then
        nonCandStatic := forEachIdent rhs (fun tok m => if candSyms.contains tok then m.insert tok () else m) nonCandStatic
    else
      useCount := forEachIdent line (fun tok m =>
        if candSyms.contains tok then m.insert tok (m.getD tok 0 + 1) else m) useCount
      if initBraceDepth == 0 then
        usedOutsideInit := forEachIdent line (fun tok m =>
          if candSyms.contains tok then m.insert tok () else m) usedOutsideInit
  -- Pass 2b: fixed-point cascade — a candidate can be rewritten to lazy macro iff no un-rewritten static references it
  let mut rewrite : Std.HashMap Nat Bool := {}
  for idx in candOrder do
    let c := cands.get! idx
    let uses := useCount.getD c.vname 0 + (c.pname?.map (useCount.getD · 0)).getD 0
    let ok := match c with
      | .str _ _ (some _) (some _) => uses <= 5
      | .clos0 .. => uses <= 3
      | .closN .. | .ctorN .. | .ctorS8 .. | .arrN .. => uses <= 1
      | _ => false
    rewrite := rewrite.insert idx ok
  -- Propagate pinned backwards through candidate dependency chains until fixed point
  let mut pinned := nonCandStatic
  let mut changed := true
  while changed do
    changed := false
    let mut k := candOrder.size
    while k > 0 do
      k := k - 1
      let idx := candOrder[k]!
      let c := cands.get! idx
      if rewrite.getD idx false then
        let isPin := pinned.contains c.vname || (c.pname?.map pinned.contains).getD false
        if isPin then
          rewrite := rewrite.insert idx false
          changed := true
      if !(rewrite.getD idx false) then
        if let some (_, rhs) := splitOnce lines[idx]! " = " then
          pinned := forEachIdent rhs (fun tok m => if candSyms.contains tok then m.insert tok () else m) pinned
  -- Propagate usedOutsideInit backwards through rewritten candidates (a child of a non-init rewritten cand is non-init)
  let mut nonInit := usedOutsideInit
  let mut ci := candOrder.size
  while ci > 0 do
    ci := ci - 1
    let idx := candOrder[ci]!
    let c := cands.get! idx
    if nonInit.contains c.vname || (c.pname?.map nonInit.contains).getD false then
      if let some (_, rhs) := splitOnce lines[idx]! " = " then
        nonInit := forEachIdent rhs (fun tok m => if candSyms.contains tok then m.insert tok () else m) nonInit
  -- Pass 3: emit compacted C
  let mut out : Array String := Array.mkEmpty n
  let mut seenWeak : Std.HashMap String Unit := {}
  let emitWeak (out : Array String) (seen : Std.HashMap String Unit) (ty sym vname rhs : String) :
      Array String × Std.HashMap String Unit :=
    let (out, seen) :=
      if seen.contains sym then (out, seen)
      else (out.push s!"__attribute__((weak)) const {ty} {sym} = {rhs}", seen.insert sym ())
    (out.push s!"#define {vname} {sym}", seen)
  let emitMemo (out : Array String) (onlyInit : Bool) (pname initCall memoCall : String) : Array String :=
    if onlyInit then out.push s!"#define {pname} {initCall}"
    else (out.push s!"static lean_object* {pname}_s;").push s!"#define {pname} {memoCall}"
  let mut i := 0
  while i < n do
    let line := lines[i]!
    let mut handled := false
    -- 0. Compact static string literals, closures, ctors, and arrays
    if let some cand := cands.get? i then
      let rw := rewrite.getD i false
      let onlyInit := !nonInit.contains cand.vname && !(cand.pname?.map nonInit.contains).getD false
      match cand with
      | .str vname rhs pname? lit? =>
        if rw then
          out := out.push s!"#define {pname?.get!} shief_cstr(\"{lit?.get!}\")"
          i := i + 2
        else
          let (o, s) := emitWeak out seenWeak "lean_string_object" s!"__shief_s_{rhs.length}_{hexU64 (hash rhs)}" vname rhs
          out := o; seenWeak := s
          i := i + 1
        handled := true
      | .clos0 _ pname fnS arS =>
        if rw then
          let call :=
            if arS == "1" || arS == "2" || arS == "3" || arS == "4" then s!"shief_f{arS}((void*){fnS})"
            else s!"shief_cclos((void*){fnS}, {arS})"
          out := out.push s!"#define {pname} {call}"
          i := i + 2
          handled := true
      | .closN _ pname fnS arS args =>
        if rw then
          let argStr := resolveObjArgs valToPtr args
          out := emitMemo out onlyInit pname
            s!"shief_clos{args.size}((void*){fnS}, {arS}, {argStr})"
            s!"shief_mclos{args.size}(&{pname}_s, (void*){fnS}, {arS}, {argStr})"
          i := i + 2
          handled := true
      | .ctorN vname rhs pname tagS args =>
        if rw then
          let argStr := resolveObjArgs valToPtr args
          let (initCall, memoCall) :=
            if tagS == "1" && args.size == 1 then (s!"shief_some({argStr})", s!"shief_msome(&{pname}_s, {argStr})")
            else if tagS == "0" then (s!"shief_c{args.size}({argStr})", s!"shief_mc{args.size}(&{pname}_s, {argStr})")
            else (s!"shief_ctor{args.size}({tagS}, {argStr})", s!"shief_mctor{args.size}(&{pname}_s, {tagS}, {argStr})")
          out := emitMemo out onlyInit pname initCall memoCall
          i := i + 2
          handled := true
        else if args.all (fun | .raw _ => true | .ref .. => false) then
          let (o, s) := emitWeak out seenWeak "lean_ctor_object" s!"__shief_k_{rhs.length}_{hexU64 (hash rhs)}" vname rhs
          out := o; seenWeak := s
          i := i + 1
          handled := true
      | .ctorS8 _ pname tagS lo hi args =>
        if rw then
          let argStr := resolveObjArgs valToPtr args
          out := emitMemo out onlyInit pname
            s!"shief_s8_{args.size}({tagS}, {lo}u, {hi}u, {argStr})"
            s!"shief_ms8_{args.size}(&{pname}_s, {tagS}, {lo}u, {hi}u, {argStr})"
          i := i + 2
          handled := true
      | .arrN _ pname args =>
        if rw then
          let argStr := resolveObjArgs valToPtr args
          out := emitMemo out onlyInit pname
            s!"shief_arr{args.size}({argStr})"
            s!"shief_marr{args.size}(&{pname}_s, {argStr})"
          i := i + 2
          handled := true
      | .emptyArr vname rhs =>
        let (o, s) := emitWeak out seenWeak "lean_array_object" "__shief_empty_arr" vname rhs
        out := o; seenWeak := s
        i := i + 1
        handled := true
    -- 1. Fuse `var = lean_alloc_ctor(tag, k, sc);` + k consecutive `lean_ctor_set(var, 0..k-1, arg);`
    if !handled then
      if let [lhs, rhs] := line.splitOn " = lean_alloc_ctor(" then
        if let some inner := stripSuffix? rhs ");" then
          if let [tagS, kS, scS] := (inner.splitOn ",").map (·.trimAscii.toString) then
            if let some k := kS.toNat? then
              if 1 <= k && k <= 6 && i + k < n then
                let mut args : Array String := Array.mkEmpty k
                let mut ok := true
                for j in [0:k] do
                  match parseSetLine? lines[i + 1 + j]! "lean_ctor_set" lhs j with
                  | some a => args := args.push a
                  | none => ok := false; break
                if ok then
                  let argList := ", ".intercalate args.toList
                  let call :=
                    if scS == "0" && tagS == "1" && k == 1 then s!"shief_some({argList})"
                    else if scS == "0" && tagS == "0" then s!"shief_c{k}({argList})"
                    else if scS == "0" then s!"shief_ctor{k}({tagS}, {argList})"
                    else s!"shief_ctors{k}({tagS}, {scS}, {argList})"
                  out := out.push s!"{lhs} = {call};"
                  i := i + 1 + k
                  handled := true
    -- 2. Fuse `var = lean_alloc_closure(fn, ar, k);` + k consecutive `lean_closure_set(var, 0..k-1, arg);`
    if !handled then
      if let [lhs, rhs] := line.splitOn " = lean_alloc_closure(" then
        if let some inner := stripSuffix? rhs ");" then
          if let [fnS, arS, kS] := (inner.splitOn ",").map (·.trimAscii.toString) then
            if let some k := kS.toNat? then
              if 1 <= k && k <= 8 && i + k < n then
                let mut args : Array String := Array.mkEmpty k
                let mut ok := true
                for j in [0:k] do
                  match parseSetLine? lines[i + 1 + j]! "lean_closure_set" lhs j with
                  | some a => args := args.push a
                  | none => ok := false; break
                if ok then
                  let argList := ", ".intercalate args.toList
                  out := out.push s!"{lhs} = shief_clos{k}({fnS}, {arS}, {argList});"
                  i := i + 1 + k
                  handled := true
    -- 2b. Fuse standalone consecutive `lean_ctor_set` / `lean_closure_set` runs (k > 6 ctors, k > 8 closures, reset/reuse)
    if !handled then
      let set? (l : String) : Option (Bool × String × Nat × String) :=
        match parseAnySetLine? l "lean_ctor_set" with
        | some (v, idx, a) => some (false, v, idx, a)
        | none => (parseAnySetLine? l "lean_closure_set").map fun (v, idx, a) => (true, v, idx, a)
      if let some (isClos, var0, idx0, a0) := set? line then
        let mut args := #[a0]
        let mut j := i + 1
        while j < n do
          match set? lines[j]! with
          | some (ic, v, idx, a) =>
            if ic == isClos && v == var0 && idx == idx0 + args.size then
              args := args.push a; j := j + 1
            else break
          | none => break
        if args.size >= 2 then
          let (orig, shiefFn) := if isClos then ("lean_closure_set", "shief_cset") else ("lean_ctor_set", "shief_set")
          out := emitCallRun out orig shiefFn (fun i => s!"{var0}, {idx0 + i}, ") args 6
          i := j
          handled := true
    -- 3. Fuse consecutive SSA `a1 = lean_array_push(a0, x0); a2 = lean_array_push(a1, x1); ...`
    if !handled then
      if let some (lhs0, arr0, val0) := parsePushLine? line then
        let mut curLhs := lhs0
        let mut vals := #[val0]
        let mut j := i + 1
        while j < n && vals.size < 4 do
          match parsePushLine? lines[j]! with
          | some (lhs', arr', val') =>
            if arr' == curLhs && val' != curLhs then
              curLhs := lhs'
              vals := vals.push val'
              j := j + 1
            else break
          | none => break
        if vals.size >= 2 then
          out := out.push s!"{curLhs} = shief_push{vals.size}({arr0}, {", ".intercalate vals.toList});"
          i := j
          handled := true
    -- 4. Fuse consecutive `lean_dec` / `lean_dec_ref` / `lean_dec_ref_known` (including mixed!) and `lean_inc` / `lean_inc_ref` runs
    if !handled then
      let decKnown? (l : String) : Option String := do
        let rest ← stripPrefix? l "lean_dec_ref_known("
        let inner ← stripSuffix? rest ");"
        let (arg, _) ← splitOnce inner ","
        let a := arg.trimAscii.toString
        if a.contains '(' || a.contains ')' || a.contains ';' then none else some a
      let dec? (l : String) : Option (String × Bool) :=
        match parseUnaryCall? l "lean_dec_ref" with
        | some a => some (a, true)
        | none =>
          match decKnown? l with
          | some a => some (a, true)
          | none => (parseUnaryCall? l "lean_dec").map (·, false)
      let inc? (l : String) : Option (String × Bool) :=
        match parseUnaryCall? l "lean_inc_ref" with
        | some a => some (a, true)
        | none => (parseUnaryCall? l "lean_inc").map (·, false)
      let fuseRc (parse : String → Option (String × Bool)) (opName : String) : Option (Array String × Nat) :=
        match parse line with
        | none => none
        | some (a0, ref0) => Id.run do
          let mut args := #[a0]
          let mut allRef := ref0
          let mut j := i + 1
          while j < n do
            match parse lines[j]! with
            | some (a, isRef) => args := args.push a; allRef := allRef && isRef; j := j + 1
            | none => break
          if args.size < 2 then return none
          let out' :=
            if allRef && args.size <= 4 then emitCallRun out s!"lean_{opName}_ref" s!"shief_{opName}_ref" (fun _ => "") args 4
            else emitCallRun out s!"lean_{opName}" s!"shief_{opName}" (fun _ => "") args 6
          return some (out', j)
      if let some (out', j) := fuseRc dec? "dec" <|> fuseRc inc? "inc" then
        out := out'; i := j; handled := true
    -- 5. Compact `res = initialize_X(builtin); ...` and `G = _init_G(); lean_mark_persistent(G);`
    if !handled && i + 2 < n then
      if let some rest := stripPrefix? line "res = initialize_" then
        if let some fn := stripSuffix? rest "(builtin);" then
          if lines[i + 1]! == "if (lean_io_result_is_error(res)) return res;" &&
             lines[i + 2]! == "lean_dec_ref(res);" then
            let stmt := s!"if ((res = shief_check_io(initialize_{fn}(builtin)))) return res;"
            if out.back? != some stmt then
              out := out.push stmt
            i := i + 3
            handled := true
    if !handled && i + 1 < n then
      if let some (lhs, rhs) := splitOnce line " = _init_" then
        if rhs == s!"{lhs}();" && lines[i + 1]! == s!"lean_mark_persistent({lhs});" then
          out := out.push s!"{lhs} = shief_persist_val(_init_{lhs}());"
          i := i + 2
          handled := true
    if !handled then
      out := out.push line
      i := i + 1
  return "\n".intercalate out.toList

private def compileC (env : BuildEnv) (flags : Array String) (src obj : System.FilePath) (quiet : Bool)
    (compact : Bool := false) : IO (String × Bool) := do
  let some text ← readFile? src
    | throw <| IO.userError s!"Missing source file: {src} (run `lake build` first)"
  let key := stepKey #[text, env.rcHeaderText, if compact then "compact-v9" else "raw"] flags
  if ← upToDate obj key then return (toString key, false)
  let compileSrc ←
    if compact then
      let tmp : System.FilePath := s!"{obj}.c"
      IO.FS.writeFile tmp (compactLeanC text)
      pure tmp
    else pure src
  try
    runCmd env.tc.clang (flags ++ #["-c", compileSrc.toString, "-o", obj.toString]) quiet
  finally
    if compact then
      if ← compileSrc.pathExists then IO.FS.removeFile compileSrc
  IO.FS.writeFile (keyPath obj) (toString key)
  return (toString key, true)

/-- Index of `LEAN_EXPORT` symbols in stubbed compile-time modules, built lazily when linking
    encounters a specialization that Lean reused from a macro module. -/
private def buildStubIndex (infos : Array IrInfo) : IO (Std.HashMap String String) := do
  let mut idx : Std.HashMap String String := {}
  for i in infos do
    if i.compileTime then
      for line in (← IO.FS.readFile i.path).splitOn "\n" do
        if line.startsWith "LEAN_EXPORT" then
          if let some head := (line.splitOn "(").head? then
            let sym := (head.splitOn " ").getLastD "" |>.trimAscii.toString
            unless sym.isEmpty do idx := idx.insert sym i.mod
  return idx

private def linkWasm (env : BuildEnv) (opts : Options) (objDir : System.FilePath) (cflags : Array String)
    (t : Target) (infos : Array IrInfo) (objs objKeys : Array String) : IO Bool := do
  let ldflags := ldFlags opts t.outWasm
  let linkFlags := ldflags ++ #[toString opts.dev, env.wasmOpt?.getD ""]
  let coreFile : System.FilePath := ⟨t.outWasm.toString ++ ".core"⟩
  let coreObjDir := objDir / "core"
  IO.FS.createDirAll coreObjDir
  let compileCore (m : String) : IO (String × String) := do
    let obj := coreObjDir / (m ++ ".o")
    let (flags, src) ← match infos.find? (·.mod == m) with
      | some i => pure (cflags.push s!"-D{i.initSym}={i.initSym}_unused", i.path)
      | none => pure (cflags, ← coreModuleC env.tc.sysroot m)
    let (key, _) ← compileC env flags src obj true (!opts.dev)
    return (obj.toString, key)
  let mut coreMods := ((← readFile? coreFile).getD "").splitOn "\n" |>.toArray.filter fun m =>
    m.startsWith "Init" || m.startsWith "Std" || infos.any fun i => i.mod == m && i.compileTime
  let mut coreObjs : Array String := #[]
  let mut coreKeys : Array String := #[]
  for m in coreMods do
    let (o, k) ← compileCore m
    coreObjs := coreObjs.push o; coreKeys := coreKeys.push k
  if ← upToDate t.outWasm (stepKey (objKeys ++ coreKeys) linkFlags) then return false
  unless opts.dev do
    IO.println s!"+ {env.tc.lld} {String.intercalate " " (ldflags ++ objs).toList}"
  let mut stubIdx? : Option (Std.HashMap String String) := none
  repeat do
    let r ← IO.Process.output { cmd := env.tc.lld, args := ldflags ++ objs ++ coreObjs }
    if r.exitCode == 0 then break
    let log := r.stdout ++ r.stderr
    let undef := undefinedSymbols log
    if undef.isEmpty then throw <| IO.userError s!"link failed:\n{log}"
    let idx ← env.coreIndex
    let mut added : Array String := #[]
    for sym in undef do
      let mod? ← match idx.get? sym with
        | some m => pure (some m)
        | none =>
          let sidx ← match stubIdx? with
            | some m => pure m
            | none => do let m ← buildStubIndex infos; stubIdx? := some m; pure m
          pure (sidx.get? sym)
      if let some m := mod? then
        unless coreMods.contains m do added := pushUnique added m
    if added.isEmpty then
      let missing := undef.filter (!idx.contains ·)
      throw <| IO.userError <|
        s!"link failed: undefined symbols {missing.toList}\n" ++
        "`lean_*` functions are runtime primitives that c/src/libleanrt_web.c does not implement.\n" ++ log
    unless opts.dev do IO.println s!"  {t.appMod}: linking modules {added.toList}"
    for m in added do
      let (o, k) ← compileCore m
      coreMods := coreMods.push m; coreObjs := coreObjs.push o; coreKeys := coreKeys.push k
  IO.FS.writeFile coreFile ("\n".intercalate coreMods.toList)
  if let some wasmOpt := env.wasmOpt? then
    let tmpOpt : System.FilePath := s!"{t.outWasm}.opt.wasm"
    runCmd wasmOpt <| (if opts.names then #["-g"] else #[]) ++ #[
      "-Oz", "--converge", "--low-memory-unused", "--merge-similar-functions",
      "--enable-bulk-memory", "--enable-sign-ext",
      "--enable-nontrapping-float-to-int", "--enable-tail-call", t.outWasm.toString, "-o", tmpOpt.toString ]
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
  let units : Array (System.FilePath × System.FilePath × Array String × Bool) :=
    #[(env.shiefRoot / "c" / "src" / "libleanrt_web.c", objDir / "libleanrt_web.o", cflags, false)] ++
    (infos.filter (!·.compileTime)).map (fun i =>
      (i.path, objDir / (i.mod ++ ".o"), cflags, !opts.dev)) ++ #[
      (stubC, objDir / s!"stubs_{t.appMod}.o", cflags, false),
      (env.shiefRoot / "c" / "src" / "shief_bridge.c", objDir / s!"bridge_{t.appMod}.o",
        cflags ++ #[s!"-DSHIEF_APP_INIT={initSym}"], false) ]

  let mut objs : Array String := #[]
  let mut objKeys : Array String := #[]
  let mut compiled := 0
  for (src, obj, flags, compact) in units do
    let (key, ran) ← compileC env flags src obj opts.dev compact
    objs := objs.push obj.toString; objKeys := objKeys.push key
    if ran then compiled := compiled + 1

  let relinked ← linkWasm env opts objDir cflags t infos objs objKeys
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
