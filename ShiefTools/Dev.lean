/-
  `lake exe shief-dev`: a development server for Shief apps.

  - Serves the repository root over HTTP on 127.0.0.1 (no caching), so `web/*.html` load their
    `../dist/*` files as usual. `/` lists the pages in `web/`.
  - Watches `Shief/`, `Examples/`, `Bench/` and `c/src/` and rebuilds the apps in dev mode
    (`Shief.Build.Options.devDefault`: `-O1`, no LTO, no `wasm-opt`, cached objects).
  - Injects `web/shief-dev-client.js` into every HTML page. The client long-polls
    `/__shief/poll` for build events; it remounts apps whose `dist/` output changed, shows
    build errors in an overlay, and reloads the page when a file in `web/` changes.

  Long-polling rather than Server-Sent Events: in Std.Http before v4.37 a connection whose
  client disconnected while a streamed response was open kept polling the half-closed socket
  in a tight loop. v4.37 fixes that, but a handler still can't observe the disconnect, and a
  pending long-poll handler holds nothing open after its 25 s timeout.

  Usage:
    lake exe shief-dev [--port 8000] [--app Examples.Dashboard ...]

  Playground (`web/playground.html`): `POST /api/playground/compile` writes the request body
  to `Playground/User.lean`, builds it with Lake and links `dist/playground/user.wasm`
  (manifest `dist/Playground.User-manifest.js`). The reply is 200 if it built and 422 if
  not; its first line is a summary and the rest is the build log. `GET /api/playground/source`
  returns the last compiled source. Compiling runs arbitrary Lean code on this machine, so the server
  listens on 127.0.0.1 only, and these routes check the `Host` header (against DNS
  rebinding) and require `Content-Type: text/x-lean` (which other sites can't send without
  a CORS preflight, and this server answers none).
-/
import Std.Http
import ShiefTools.Build

open Std Async Http Server

namespace Shief.Dev

/-! ### Shared state between the watcher thread and pollers -/

structure Message where
  seq   : Nat
  event : String
  data  : String

structure State where
  seq       : Nat := 0
  /-- The last few messages, so a client that was between polls misses none. -/
  recent    : Array Message := #[]
  /-- The failed build's message, sent to clients that connect while it is current. -/
  lastError : Option Message := none

def publish (st : IO.Ref State) (event data : String) : IO Unit :=
  st.modify fun s =>
    let msg := { seq := s.seq + 1, event, data }
    let recent := (if s.recent.size ≥ 16 then s.recent.extract 1 s.recent.size else s.recent).push msg
    let lastError := if event == "build-error" then some msg
      else if event == "built" then none else s.lastError
    { seq := msg.seq, recent, lastError }

/-! ### File watching (mtime polling) -/

def sourceRoots : Array System.FilePath := #["Shief", "Examples", "Bench", "c/src"]
def webRoot : System.FilePath := "web"

/-- Path, mtime and size of every file under `roots` with one of `exts`. -/
def snapshot (roots : Array System.FilePath) (exts : Array String) : IO (Array String) := do
  let mut out := #[]
  for root in roots do
    unless ← root.isDir do continue
    for p in ← root.walkDir do
      if exts.any (p.extension == some ·) then
        let m ← p.metadata
        out := out.push s!"{p}:{m.modified.sec}.{m.modified.nsec}:{m.byteSize}"
  return out.qsort (· < ·)

def sourceSnapshot : IO (Array String) := snapshot sourceRoots #["lean", "c", "h"]
def webSnapshot : IO (Array String) := snapshot #[webRoot] #["html", "js", "mjs", "css"]

/-- Content hashes of the build outputs in `dist/`, to report which ones a build changed. -/
def distHashes : IO (Array (String × UInt64)) := do
  let dist : System.FilePath := "dist"
  unless ← dist.isDir do return #[]
  let mut out := #[]
  for e in ← dist.readDir do
    let name := e.fileName
    if name.endsWith ".wasm" || name.endsWith "-manifest.js" then
      out := out.push (s!"dist/{name}", hash (← IO.FS.readBinFile e.path))
  return out

/-! ### Rebuild loop (runs on its own thread) -/

/-- Prints and flushes, so the log stays live when stdout is a pipe or file. -/
def say (msg : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn msg
  out.flush

/-- Held by every build: the watcher's rebuilds and playground compiles share Lake's
    workspace and the C object cache. -/
initialize buildLock : Std.Mutex Unit ← Std.Mutex.new ()

def rebuild (st : IO.Ref State) (targets : Array Shief.Build.Target) : IO Unit := do
  publish st "building" ""
  say "shief-dev: rebuilding…"
  let before ← distHashes
  let t0 ← IO.monoMsNow
  try
    discard <| buildLock.atomically (m := IO) (Shief.Build.run targets Shief.Build.Options.devDefault)
    let after ← distHashes
    let changed := after.filterMap fun (p, h) =>
      if before.contains (p, h) then none else some p
    let ms := (← IO.monoMsNow) - t0
    say s!"shief-dev: built in {ms} ms, changed: {if changed.isEmpty then "nothing" else " ".intercalate changed.toList}"
    publish st "built" (" ".intercalate (toString ms :: changed.toList))
  catch e =>
    let msg := toString e
    say s!"shief-dev: build failed\n{msg}"
    publish st "build-error" msg

/-- Waits until a snapshot stops changing, so an editor's save burst triggers one build. -/
partial def settle (snap : Array String) : IO (Array String) := do
  IO.sleep 120
  let next ← sourceSnapshot
  if next == snap then return snap else settle next

def readToolchain : IO String := do
  try return (← IO.FS.readFile "lean-toolchain").trimAscii.toString catch _ => return ""

/-- This binary and the `lake` it runs belong to the toolchain it started with. Once
    `lean-toolchain` names another one, rebuilding would write `.olean`s for the old
    toolchain over the new one's, so the watcher stops and asks for a restart. -/
def toolchainChanged (st : IO.Ref State) (started : String) : IO Bool := do
  let now ← readToolchain
  if now == started then return false
  let msg := s!"lean-toolchain changed ({started} → {now}).\n\
    Stopped rebuilding: restart `lake exe shief-dev`."
  say s!"shief-dev: {msg}"
  publish st "build-error" msg
  return true

partial def watchLoop (st : IO.Ref State) (targets : Array Shief.Build.Target)
    (toolchain : String) (src web : Array String) : IO Unit := do
  IO.sleep 200
  let src' ← sourceSnapshot
  let web' ← webSnapshot
  if src' != src then
    let src'' ← settle src'
    if ← toolchainChanged st toolchain then return
    rebuild st targets
    watchLoop st targets toolchain src'' web'
  else
    if web' != web then
      say "shief-dev: web/ changed, reloading pages"
      publish st "reload" ""
    watchLoop st targets toolchain src web'

/-! ### HTTP -/

/-! ### Playground -/

def playgroundFile : System.FilePath := "Playground/User.lean"

def playgroundTarget : Shief.Build.Target :=
  { appMod := "Playground.User", outWasm := "dist/playground/user.wasm" }

/-- Lake's output without progress and `trace:` lines, with file paths shortened. -/
def cleanLog (log : String) : String :=
  let keep (l : String) : Bool :=
    !l.startsWith "trace:" && !l.startsWith "✔" && !l.startsWith "✖" && !l.startsWith "Build completed" &&
    !l.startsWith "Some required targets" && !l.startsWith "- " &&
    !l.startsWith "error: build failed" && !l.trimAscii.isEmpty
  let lines := (log.splitOn "\n").filter keep
  "\n".intercalate (lines.map fun l => l.replace "Playground/User.lean:" "")

/-- `1.5 KB`. -/
def fmtKB (bytes : Nat) : String :=
  let tenths := (bytes * 10 + 512) / 1024
  s!"{tenths / 10}.{tenths % 10} KB"

/-- Builds `src` as module `Playground.User`: whether it built, then the reply body (a
    summary line, then the build log). -/
def compilePlayground (src : String) : IO (Bool × String) := buildLock.atomically (m := IO) do
  let t0 ← IO.monoMsNow
  IO.FS.createDirAll "Playground"
  IO.FS.writeFile playgroundFile src
  let out ← IO.Process.output { cmd := "lake", args := #["build", "Playground.User"] }
  let log := cleanLog (out.stdout ++ out.stderr)
  if out.exitCode != 0 then
    return (false, s!"Build failed ({(← IO.monoMsNow) - t0} ms)\n{log}")
  try
    let r ← Shief.Build.buildTarget playgroundTarget Shief.Build.Options.devDefault
      (← Shief.Build.findLeanIncludeDir)
    let warn := if log.isEmpty then "" else " · see log"
    return (true, s!"Built in {(← IO.monoMsNow) - t0} ms · {fmtKB r.rawBytes}{warn}\n{log}")
  catch e =>
    return (false, s!"Link failed ({(← IO.monoMsNow) - t0} ms)\n{log}\n{e}")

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

def clientTag : String := "<script type=\"module\" src=\"/web/shief-dev-client.js\"></script>"

/-- Adds the dev client to a page, as the first script in `<head>` so it runs before the
    page's own module scripts. -/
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

/-- `/`: links to the pages in `web/`. -/
def indexPage : IO String := do
  let mut pages : Array String := #[]
  for e in ← webRoot.readDir do
    if e.fileName.endsWith ".html" then pages := pages.push e.fileName
  let items := (pages.qsort (· < ·)).toList.map fun f =>
    s!"<li><a href=\"/web/{f}\">{f}</a></li>"
  return s!"<!DOCTYPE html><html><head><meta charset=\"utf-8\"><title>shief-dev</title></head>\
    <body style=\"font:15px system-ui;margin:2rem\"><h1>shief-dev</h1><ul>{String.join items}</ul></body></html>"

def jsonString (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    out := match c with
      | '"' => out ++ "\\\""
      | '\\' => out ++ "\\\\"
      | '\n' => out ++ "\\n"
      | '\r' => out ++ "\\r"
      | '\t' => out ++ "\\t"
      | c => if c.toNat < 0x20 then out ++ "\\u00" ++ String.ofList [Nat.digitChar (c.toNat / 16), Nat.digitChar (c.toNat % 16)]
        else out.push c
  return out.push '"'

def pollReply (bootId : String) (seq : Nat) (msgs : Array Message) : ContextAsync (Response Body.Any) :=
  let events := msgs.toList.map fun m =>
    s!"\{\"event\":{jsonString m.event},\"data\":{jsonString m.data}}"
  let body := s!"\{\"boot\":{jsonString bootId},\"seq\":{seq},\"events\":[{",".intercalate events}]}"
  respond .ok "application/json" body.toUTF8

/-- `/__shief/poll?boot=B&since=N`: the events after `N`, waiting up to 25 s for one. Without
    `since`, or after a server restart (another boot id), answers at once with the current
    sequence number and the pending build error, if any. -/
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

/-- Parses `a=1&b=2` (no percent-decoding: the client only sends digits). -/
def parseQuery (target : String) : List (String × String) :=
  match target.splitOn "?" with
  | _ :: q :: _ => (q.splitOn "&").filterMap fun kv =>
    match kv.splitOn "=" with
    | [k, v] => some (k, v)
    | _ => none
  | _ => []

/-- Rejects empty, hidden and `..` segments, so only files under the root are served. -/
def safeSegments (segs : Array String) : Bool :=
  segs.all fun s => !s.isEmpty && !s.startsWith "."

def header? (req : Request Body.Stream) (name : String) : Option String :=
  (req.line.headers.get? (Header.Name.ofString! name)).map (·.value)

/-- `/api/playground/*`: only for this server's own pages (see the module doc). -/
def playgroundApi (port : Nat) (req : Request Body.Stream) (route : String)
    : ContextAsync (Response Body.Any) := do
  let text := "text/plain; charset=utf-8"
  let host := (header? req "host").getD ""
  unless host == s!"127.0.0.1:{port}" || host == s!"localhost:{port}" do
    return ← respond .forbidden text "bad Host header\n".toUTF8
  match route with
  | "source" =>
    let src ← if ← playgroundFile.pathExists then IO.FS.readFile playgroundFile else pure ""
    respond .ok text src.toUTF8
  | "compile" =>
    unless req.line.method == .post && header? req "content-type" == some "text/x-lean" do
      return ← respond .badRequest text "expected POST with Content-Type: text/x-lean\n".toUTF8
    let src : String ← req.body.readAll (maximumSize := some 1000000)
    let (built, reply) ← (compilePlayground src : IO (Bool × String))
    say s!"shief-dev: playground: {(reply.splitOn "\n").headD ""}"
    respond (if built then .ok else .unprocessableEntity) text reply.toUTF8
  | _ => notFound route

def handle (st : IO.Ref State) (bootId : String) (port : Nat) (req : Request Body.Stream)
    : ContextAsync (Response Body.Any) := do
  let path := req.line.uri.path
  let segs := path.toDecodedSegments.filter (· != "")
  if segs.isEmpty then
    return ← respond .ok "text/html; charset=utf-8" (← indexPage).toUTF8
  if segs == #["__shief", "poll"] then
    return ← poll st bootId (parseQuery (toString req.line.uri))
  if segs.size == 3 && segs[0]! == "api" && segs[1]! == "playground" then
    return ← playgroundApi port req segs[2]!
  unless safeSegments segs do
    return ← notFound (toString path)
  let mut file : System.FilePath := segs.foldl (fun (p : System.FilePath) (s : String) => p / s) "."
  if ← file.isDir then file := file / "index.html"
  unless ← file.pathExists do
    return ← notFound (toString path)
  let bytes ← IO.FS.readBinFile file
  if file.extension == some "html" then
    let html := String.fromUTF8? bytes |>.getD ""
    return ← respond .ok (contentType file) (injectClient html).toUTF8
  respond .ok (contentType file) bytes

end Shief.Dev

open Shief.Dev in
def main (args : List String) : IO UInt32 := do
  let rec parse (rest : List String) (port : Nat) (apps : Array String) : Except String (Nat × Array String) :=
    match rest with
    | [] => .ok (port, apps)
    | "--port" :: v :: tl => match v.toNat? with
      | some p => parse tl p apps
      | none => .error s!"bad port: {v}"
    | "--app" :: v :: tl => parse tl port (apps.push v)
    | flag :: _ => .error s!"Unknown or incomplete argument: {flag}"
  let (port, apps) ← match parse args 8000 #[] with
    | .ok r => pure r
    | .error msg =>
      IO.eprintln s!"Error: {msg}"
      IO.eprintln "Usage: lake exe shief-dev [--port <n>] [--app <Mod>]..."
      return 1
  let targets := Shief.Build.selectTargets apps none
  let st ← IO.mkRef ({} : State)
  let bootId := toString (← IO.monoNanosNow)

  -- Snapshot before the first build so edits made during it are picked up afterwards
  let toolchain ← readToolchain
  let src ← sourceSnapshot
  let web ← webSnapshot
  discard <| IO.asTask (prio := .dedicated) do
    rebuild st targets
    watchLoop st targets toolchain src web

  Async.block do
    let addr : Net.SocketAddress := .v4 ⟨.ofParts 127 0 0 1, port.toUInt16⟩
    let server ← Server.serve addr (Handler.ofFn (handle st bootId port))
    say s!"shief-dev: serving http://127.0.0.1:{port}/ (apps: {", ".intercalate (targets.map (·.appMod)).toList})"
    server.waitShutdown
  return 0
