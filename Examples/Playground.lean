import Shief.Html
import Shief.Std

/-! The playground's editor: edits are compiled by the dev server after a pause (or on Ctrl/Cmd+Enter),
one compile at a time, and the built app is reloaded in a frame. -/

namespace Examples.Playground
open Shief

def defaultSource : String := "import Shief.Html

namespace Playground
open Shief

structure Model where
  count : UInt32 := 0
  deriving Inhabited

inductive Msg where
  | inc | reset

def update : Msg → Model → Model
  | .inc, s => { s with count := s.count + 1 }
  | .reset, _ => {}

def view : View Model Msg := html! s =>
  <div class=\"demo\" class:big={s.count >= 5}>
    <h1>\"Hello from Lean\"</h1>
    <p>\"Clicked \" {s.count} \" times\"</p>
    <button type=\"button\" on:click={.inc}>\"+1\"</button>
    <button type=\"button\" on:click={.reset}>\"Reset\"</button>
  </div>

initialize App.run { init := fun _ => {}, update, view : App Model Msg }

end Playground
"

structure Model where
  source   : String := defaultSource
  status   : String := "Loading…"
  log      : String := ""
  build    : UInt32 := 0
  failed   : Bool := false
  busy     : Bool := false
  showLog  : Bool := false
  queued   : Bool := false
  /-- Counts compiles started: each new one sends a request. -/
  compiles : UInt32 := 0
  /-- Counts edits while one is waiting to be compiled: each restarts the pause. -/
  pending  : Option UInt32 := none
  deriving Inhabited

inductive Msg where
  | loaded (r : Response) | compiled (r : Response) | edit (s : String) | key (k : String) (ctrlOrMeta : Bool)
  | compile | toggleLog

def compileNow (s : Model) : Model :=
  let s := { s with pending := none }
  if s.busy then { s with queued := true }
  else { s with busy := true, status := "Compiling…", compiles := s.compiles + 1 }

def compiled (r : Response) (s : Model) : Model :=
  let built := r.status == 200
  let s := { s with busy := false, failed := !built, showLog := !built }
  -- The dev server's reply: a status line, then the log
  let (status, log) := match r.body.splitOn "\n" with
    | status :: log => (status, "\n".intercalate log)
    | [] => ("", "")
  let s :=
    if built then { s with build := s.build + 1, log, status }
    else if r.status == 422 then { s with log, status }
    else { s with log := r.body, status := s!"Server error {r.status}" }
  if s.queued then compileNow { s with queued := false } else s

def update : Msg → Model → Model
  | .loaded r, s => compileNow (if r.ok && !r.body.isEmpty then { s with source := r.body } else s)
  | .compiled r, s => compiled r s
  | .edit src, s => { s with source := src, pending := some ((s.pending.getD 0) + 1) }
  | .key k c, s => if c && k == "Enter" then compileNow s else s
  | .compile, s => compileNow s
  | .toggleLog, s => { s with showLog := !s.showLog }

def css : String := "
.pg { height: 100%; display: flex; flex-direction: column; }
.pg header { display: flex; align-items: center; gap: 12px; padding: 8px 14px; background: #111827; color: #f9fafb; }
.pg header button { font: inherit; padding: 3px 12px; border-radius: 6px; border: 1px solid #4b5563; background: #1f2937; color: inherit; cursor: pointer; }
.pg header button:disabled { opacity: .5; cursor: default; }
.pg header .tab.on { background: #f9fafb; color: #111827; }
.pg .status { flex: 1; color: #9ca3af; }
.pg .status.err { color: #fca5a5; }
.pg .status.busy { color: #fcd34d; }
.pg main { flex: 1; display: flex; min-height: 0; }
.pg textarea { flex: 1; resize: none; border: 0; border-right: 1px solid #d1d5db; padding: 14px; tab-size: 2;
font: 13px/1.5 ui-monospace, Menlo, monospace; background: #fff; outline: none; }
.pg .out { flex: 1; display: flex; min-width: 0; }
.pg iframe { flex: 1; border: 0; background: #fff; }
.pg .log { flex: 1; margin: 0; padding: 14px; overflow: auto; white-space: pre-wrap;
font: 12px/1.5 ui-monospace, Menlo, monospace; background: #1f2937; color: #e5e7eb; }
.pg .hidden { display: none !important; }"

def view : View Model Msg := html! s =>
  <div class="pg">
    <header>
      <strong>"Shief playground"</strong>
      <button type="button" on:click={.compile} prop:disabled={s.busy}>"Run"</button>
      <span class="status" class:err={s.failed} class:busy={s.busy}>{s.status}</span>
      <button type="button" class="tab" class:on={s.showLog} on:click={.toggleLog}>"Log"</button>
    </header>
    <main>
      <textarea spellcheck="false" prop:value={s.source} on:input={.edit ev.value} on:keydown={.key ev.key ev.ctrlOrMeta}></textarea>
      <div class="out">
        <iframe title="App" src={s!"/web/playground-run.html?v={s.build}"} class:hidden={s.showLog}></iframe>
        <pre class="log" class:hidden={!s.showLog}>{s.log}</pre>
      </div>
    </main>
  </div>

initialize App.run {
  init := fun _ => {}, update, view
  on := on! s =>
    | mount       => fetch (.get "/api/playground/source") .loaded
    | s.compiles  => fetch (.post "/api/playground/compile" s.source "text/x-lean") .compiled
    -- The pause after an edit: a new edit restarts it
    | while s.pending.isSome => (after 700 .compile).as s!"pause/{s.pending.getD 0}"
  : App Model Msg } (css := css)

end Examples.Playground
