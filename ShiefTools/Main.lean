/-
  `lake exe shief-wasm`: builds the WASM apps (see `ShiefTools.Build`).
-/
import ShiefTools.Build

open Shief.Build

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

def main (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .error msg =>
    IO.eprintln s!"Error: {msg}"
    IO.eprintln "Usage: lake exe shief-wasm [--app <Mod>] [--out <Path>] [--opt -O3|-Oz] [--skip-lake]"
    return 1
  | .ok (appOpt, outOpt, skipLake, optArg) =>
    let envOpt ← IO.getEnv "SHIEF_OPT"
    let opts : Options := { optLevel := optArg.getD (envOpt.getD "-O3") }
    let targets := selectTargets appOpt.toArray outOpt
    printSummary (← run targets opts skipLake)
    return 0
