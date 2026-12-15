import Std.Http
import Shief.Json
import ShiefTools.Build

open Std Async Http Server

namespace Shief.Dev

structure Message where
  seq   : Nat
  event : String
  data  : String

structure State where
  seq       : Nat := 0
  recent    : Array Message := #[]
  lastError : Option Message := none

structure Context where
  port      : Nat
  shiefRoot : System.FilePath
  buildLock : Std.Mutex Unit
  publish   : String → String → IO Unit

abbrev Middleware := Context → Request Body.Stream → ContextAsync (Option (Response Body.Any))

structure Config where
  port       : Nat := 8000
  targets    : Array Shief.Build.Target := #[]
  watchDirs  : Array System.FilePath := #[]
  webDir     : System.FilePath := "web"
  rootIndex  : Option System.FilePath := none
  middleware : Array Middleware := #[]

def say (msg : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn msg
  out.flush

def publishMsg (st : IO.Ref State) (event data : String) : IO Unit :=
  st.modify fun s =>
    let msg := { seq := s.seq + 1, event, data }
    let recent := (if s.recent.size ≥ 16 then s.recent.extract 1 s.recent.size else s.recent).push msg
    let lastError := if event == "build-error" then some msg
      else if event == "built" then none else s.lastError
    { seq := msg.seq, recent, lastError }

def snapshot (roots : Array System.FilePath) (exts : Array String) : IO (Array String) := do
  let mut out := #[]
  for root in roots do
    unless ← root.isDir do continue
    for p in ← root.walkDir do
      if exts.any (p.extension == some ·) then
        let m ← p.metadata
        out := out.push s!"{p}:{m.modified.sec}.{m.modified.nsec}:{m.byteSize}"
  return out.qsort (· < ·)

def defaultWatchDirs (shiefRoot : System.FilePath) (targets : Array Shief.Build.Target)
    : IO (Array System.FilePath) := do
  let mut dirs : Array System.FilePath := #[]
  let add (p : System.FilePath) (acc : Array System.FilePath) : IO (Array System.FilePath) := do
    if (← p.isDir) && !acc.contains p then return acc.push p else return acc
  let localSrcs ← Shief.Build.lakeSrcDirs "."
  for t in targets do
    match t.appMod.splitOn "." with
    | top :: _ =>
      for s in localSrcs do
        let p := if s == "." then System.FilePath.mk top else s / top
        dirs ← add p dirs
    | [] => pure ()
  dirs ← add (shiefRoot / "Shief") dirs
  dirs ← add (shiefRoot / "c" / "src") dirs
  return dirs

def distHashes (targets : Array Shief.Build.Target) : IO (Array (String × UInt64)) := do
  let mut out := #[]
  for t in targets do
    if ← t.outWasm.pathExists then
      out := out.push (t.outWasm.toString, hash (← IO.FS.readBinFile t.outWasm))
  return out

def rebuild (st : IO.Ref State) (buildLock : Std.Mutex Unit) (targets : Array Shief.Build.Target) : IO Unit := do
  if targets.isEmpty then return
  publishMsg st "building" ""
  say "shief-dev: rebuilding…"
  let before ← distHashes targets
  let t0 ← IO.monoMsNow
  try
    discard <| buildLock.atomically (m := IO) (Shief.Build.run targets Shief.Build.Options.devDefault)
    let after ← distHashes targets
    let changed := after.filterMap fun (p, h) =>
      if before.contains (p, h) then none else some p
    let ms := (← IO.monoMsNow) - t0
    say s!"shief-dev: built in {ms} ms, changed: {if changed.isEmpty then "nothing" else " ".intercalate changed.toList}"
    publishMsg st "built" (" ".intercalate (toString ms :: changed.toList))
  catch e =>
    let msg := toString e
    say s!"shief-dev: build failed\n{msg}"
    publishMsg st "build-error" msg

partial def settle (srcSnap : IO (Array String)) (snap : Array String) : IO (Array String) := do
  IO.sleep 120
  let next ← srcSnap
  if next == snap then return snap else settle srcSnap next

def readToolchain : IO String := do
  try return (← IO.FS.readFile "lean-toolchain").trimAscii.toString catch _ => return ""

def toolchainChanged (st : IO.Ref State) (started : String) : IO Bool := do
  let now ← readToolchain
  if now == started then return false
  let msg := s!"lean-toolchain changed ({started} → {now}).\n\
    Stopped rebuilding: restart `shief-dev`."
  say s!"shief-dev: {msg}"
  publishMsg st "build-error" msg
  return true

partial def watchLoop (st : IO.Ref State) (buildLock : Std.Mutex Unit)
    (targets : Array Shief.Build.Target) (srcSnap webSnap : IO (Array String))
    (toolchain : String) (src web : Array String) : IO Unit := do
  IO.sleep 200
  let src' ← srcSnap
  let web' ← webSnap
  if src' != src then
    let src'' ← settle srcSnap src'
    if ← toolchainChanged st toolchain then return
    rebuild st buildLock targets
    watchLoop st buildLock targets srcSnap webSnap toolchain src'' web'
  else
    if web' != web then
      say "shief-dev: web assets changed, reloading pages"
      publishMsg st "reload" ""
    watchLoop st buildLock targets srcSnap webSnap toolchain src web'

def contentType (p : System.FilePath) : String :=
  match p.extension with
  | some "html" => "text/html; charset=utf-8"
  | some "js" | some "mjs" => "text/javascript; charset=utf-8"
  | some "css" => "text/css; charset=utf-8"
  | some "json" => "application/json"
  | some "wasm" => "application/wasm"
  | some "svg" => "image/svg+xml"
  | some "png" => "image/png"
  | some "md" | some "txt" => "text/plain; charset=utf-8"
  | _ => "application/octet-stream"

def clientTag : String := "<script type=\"module\" src=\"/__shief/shief-dev-client.js\"></script>"

def injectClient (html : String) : String :=
  match html.splitOn "<head>" with
  | pre :: rest@(_ :: _) => pre ++ "<head>\n  " ++ clientTag ++ "<head>".intercalate rest
  | _ => clientTag ++ "\n" ++ html

def respond (status : Status) (ct : String) (body : ByteArray) : ContextAsync (Response Body.Any) := do
  let r ← (Response.withStatus status
    |>.header! "Content-Type" ct
    |>.header! "Cache-Control" "no-store"
    |>.fromBytes body : Async (Response Body.Full))
  return r

def notFound (what : String) : ContextAsync (Response Body.Any) :=
  respond .notFound "text/plain; charset=utf-8" s!"not found: {what}\n".toUTF8

def header? (req : Request Body.Stream) (name : String) : Option String :=
  (req.line.headers.get? (Header.Name.ofString! name)).map (·.value)

def isLocalHost (port : Nat) (req : Request Body.Stream) : Bool :=
  let host := (header? req "host").getD ""
  host == s!"127.0.0.1:{port}" || host == s!"localhost:{port}"

def indexPage (webDir : System.FilePath) : IO String := do
  let mut pages : Array String := #[]
  if ← webDir.isDir then
    for e in ← webDir.readDir do
      if e.fileName.endsWith ".html" then pages := pages.push e.fileName
  let items := (pages.qsort (· < ·)).toList.map fun f =>
    s!"<li><a href=\"/{webDir}/{f}\">{f}</a></li>"
  return s!"<!DOCTYPE html><html><head><meta charset=\"utf-8\"><title>shief-dev</title></head>\
    <body style=\"font:15px system-ui;margin:2rem\"><h1>shief-dev</h1><ul>{String.join items}</ul></body></html>"

def pollReply (bootId : String) (seq : Nat) (msgs : Array Message) : ContextAsync (Response Body.Any) :=
  let events := msgs.map fun m => Shief.Json.obj #[("event", .str m.event), ("data", .str m.data)]
  let body := Shief.Json.obj #[("boot", .str bootId), ("seq", .num seq.toFloat), ("events", .arr events)]
  respond .ok "application/json" body.render.toUTF8

def poll (st : IO.Ref State) (bootId : String) (query : List (String × String))
    : ContextAsync (Response Body.Any) := do
  let since := (query.lookup "since").bind String.toNat?
  match since with
  | some since =>
    if query.lookup "boot" == some bootId then
      for _ in [0:250] do
        let cur ← st.get
        if cur.seq > since then
          return ← pollReply bootId cur.seq (cur.recent.filter (·.seq > since))
        Async.sleep 100
  | none => pure ()
  let cur ← st.get
  pollReply bootId cur.seq cur.lastError.toArray

def parseQuery (target : String) : List (String × String) :=
  match target.splitOn "?" with
  | _ :: q :: _ => (q.splitOn "&").filterMap fun kv =>
    match kv.splitOn "=" with
    | [k, v] => some (k, v)
    | _ => none
  | _ => []

def safeSegments (segs : Array String) : Bool :=
  segs.all fun s => !s.isEmpty && !s.startsWith "."

private def serveFile (file : System.FilePath) (path : String) : ContextAsync (Response Body.Any) := do
  unless ← file.pathExists do
    return ← notFound path
  let bytes ← IO.FS.readBinFile file
  if file.extension == some "html" then
    let html := String.fromUTF8? bytes |>.getD ""
    return ← respond .ok (contentType file) (injectClient html).toUTF8
  respond .ok (contentType file) bytes

private def shiefRuntimeAsset (shiefRoot : System.FilePath) (name : String) : Option System.FilePath :=
  if name == "shief-host.js" || name == "shief-std.js" || name == "shief-dev-client.js" then
    some (shiefRoot / "web" / name)
  else none

def handle (cfg : Config) (ctx : Context) (st : IO.Ref State) (bootId : String)
    (req : Request Body.Stream) : ContextAsync (Response Body.Any) := do
  let path := req.line.uri.path
  let segs := path.toDecodedSegments.filter (· != "")
  if segs == #["__shief", "poll"] then
    return ← poll st bootId (parseQuery (toString req.line.uri))
  if segs.size == 2 && segs[0]! == "__shief" then
    if let some asset := shiefRuntimeAsset ctx.shiefRoot segs[1]! then
      return ← serveFile asset (toString path)
    return ← notFound (toString path)
  for mw in cfg.middleware do
    if let some res ← mw ctx req then
      return res
  if segs.isEmpty then
    match cfg.rootIndex with
    | some idx => return ← serveFile idx "/"
    | none => return ← respond .ok "text/html; charset=utf-8" (← indexPage cfg.webDir).toUTF8
  unless safeSegments segs do
    return ← notFound (toString path)
  let mut file : System.FilePath := segs.foldl (fun (p : System.FilePath) (s : String) => p / s) "."
  if ← file.isDir then file := file / "index.html"
  serveFile file (toString path)

def serve (cfg : Config) : IO Unit := do
  let shiefRoot ← Shief.Build.findShiefRoot
  let watchDirs ← if cfg.watchDirs.isEmpty then defaultWatchDirs shiefRoot cfg.targets else pure cfg.watchDirs
  let st ← IO.mkRef ({} : State)
  let buildLock ← Std.Mutex.new ()
  let bootId := toString (← IO.monoNanosNow)
  let ctx : Context := {
    port := cfg.port
    shiefRoot
    buildLock
    publish := publishMsg st
  }
  let srcSnap := snapshot watchDirs #["lean", "c", "h"]
  let webSnap := snapshot #[cfg.webDir] #["html", "js", "mjs", "css"]

  let toolchain ← readToolchain
  let src ← srcSnap
  let web ← webSnap
  discard <| IO.asTask (prio := .dedicated) do
    rebuild st buildLock cfg.targets
    watchLoop st buildLock cfg.targets srcSnap webSnap toolchain src web

  Async.block do
    let addr : Net.SocketAddress := .v4 ⟨.ofParts 127 0 0 1, cfg.port.toUInt16⟩
    let server ← Server.serve addr (Handler.ofFn (handle cfg ctx st bootId))
    let apps := ", ".intercalate (cfg.targets.map (·.appMod)).toList
    say s!"shief-dev: serving http://127.0.0.1:{cfg.port}/ (apps: {if apps.isEmpty then "none" else apps})"
    server.waitShutdown

end Shief.Dev

