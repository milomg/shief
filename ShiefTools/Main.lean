import ShiefTools.Build
import ShiefTools.Dev

private def usage : String :=
  "Usage:\n" ++
  "  lake exe shief build [--app <Mod>]... [--out <Path>] [--opt -Os|-O3|-Oz] [--skip-lake]\n" ++
  "  lake exe shief dev [--port <n>] [--app <Mod>]... [--watch <Dir>]... [--web <Dir>]"

private def runBuild (args : List String) : IO UInt32 := do
  let rec parse (rest : List String) (apps : Array String) (out : Option String) (skipLake : Bool) (opt : Option String)
      : Except String (Array String × Option String × Bool × Option String) :=
    match rest with
    | [] => .ok (apps, out, skipLake, opt)
    | "--app" :: v :: tl => parse tl (apps.push v) out skipLake opt
    | "--out" :: v :: tl => parse tl apps (some v) skipLake opt
    | "--opt" :: v :: tl => parse tl apps out skipLake (some v)
    | "--skip-lake" :: tl => parse tl apps out true opt
    | flag :: _ => .error s!"Unknown or incomplete argument: {flag}"
  match parse args #[] none false none with
  | .error msg =>
    IO.eprintln s!"Error: {msg}"
    IO.eprintln "Usage: lake exe shief build [--app <Mod>]... [--out <Path>] [--opt -Os|-O3|-Oz] [--skip-lake]"
    return 1
  | .ok (apps, outOpt, skipLake, optArg) =>
    let envOpt ← IO.getEnv "SHIEF_OPT"
    let names := (← IO.getEnv "SHIEF_NAMES").isSome
    let opts : Shief.Build.Options := { optLevel := optArg.getD (envOpt.getD "-Os"), names }
    let targets ← Shief.Build.selectTargets apps outOpt
    Shief.Build.printSummary (← Shief.Build.run targets opts skipLake)
    return 0

private def runDev (args : List String) : IO UInt32 := do
  let rec parse (rest : List String) (port : Nat) (apps : Array String)
      (watchDirs : Array System.FilePath) (webDir : System.FilePath)
      : Except String (Nat × Array String × Array System.FilePath × System.FilePath) :=
    match rest with
    | [] => .ok (port, apps, watchDirs, webDir)
    | "--port" :: v :: tl => match v.toNat? with
      | some p => parse tl p apps watchDirs webDir
      | none => .error s!"bad port: {v}"
    | "--app" :: v :: tl => parse tl port (apps.push v) watchDirs webDir
    | "--watch" :: v :: tl => parse tl port apps (watchDirs.push v) webDir
    | "--web" :: v :: tl => parse tl port apps watchDirs v
    | flag :: _ => .error s!"Unknown or incomplete argument: {flag}"
  match parse args 8000 #[] #[] "web" with
  | .error msg =>
    IO.eprintln s!"Error: {msg}"
    IO.eprintln "Usage: lake exe shief dev [--port <n>] [--app <Mod>]... [--watch <Dir>]... [--web <Dir>]"
    return 1
  | .ok (port, apps, watchDirs, webDir) =>
    let targets ← Shief.Build.selectTargets apps none
    Shief.Dev.serve { port, targets, watchDirs, webDir }
    return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | "build" :: rest => runBuild rest
  | "dev" :: rest => runDev rest
  | ["-h"] | ["--help"] => IO.println usage; return 0
  | [] => IO.eprintln usage; return 1
  | cmd :: _ =>
    IO.eprintln s!"Unknown subcommand: {cmd}"
    IO.eprintln usage
    return 1

