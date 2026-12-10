import Shief.Compiler

namespace Examples.Playground

open Shief

def defaultSource : String := "import Shief.Compiler

namespace Playground.Main

shief_model where
  signal count : UInt32 := 0
  memo   big   : Bool   := count >= 5

def inc : ActionM Unit := count.modify (· + 1)
def reset : ActionM Unit := count.set 0

shief_app {
  <div class=\"demo\" class:big={big}>
    <h1>\"Hello from Lean\"</h1>
    <p>\"Clicked \" {count} \" times\"</p>
    <button type=\"button\" on:click={inc}>\"+1\"</button>
    <button type=\"button\" on:click={reset}>\"Reset\"</button>
  </div>
}

end Playground.Main
"

namespace Playground

shief_model where
  signal   source     : String := defaultSource
  signal   status     : String := "Loading…"
  signal   log        : String := ""
  signal   build      : UInt32 := 0
  signal   failed     : Bool   := false
  signal   busy       : Bool   := false
  signal   showLog    : Bool   := false
  var      timer      : Handle := {}
  var      queued     : Bool   := false
  callback onLoaded   : Response
  callback onCompiled : Response
  callback onCompile

def compileNow : ActionM Unit := do
  cancel (← timer.get)
  timer.set {}
  if (← busy.get) then
    queued.set true
  else
    busy.set true
    status.set "Compiling…"
    let req : Request := .post "/api/playground/compile" (← source.get) "text/x-lean"
    discard <| fetch req onCompiled

def loaded (r : Response) : ActionM Unit := do
  if r.ok && !r.body.isEmpty then source.set r.body
  compileNow

def compiled (r : Response) : ActionM Unit := do
  busy.set false
  let built := r.status == 200
  let summary := Shief.Runtime.firstLine r.body
  failed.set !built
  showLog.set !built
  if built then
    build.modify (· + 1)
    log.set (Shief.Runtime.afterFirstLine r.body)
    status.set summary
  else if r.status == 422 then
    log.set (Shief.Runtime.afterFirstLine r.body)
    status.set summary
  else
    log.set r.body
    status.set (Shief.Runtime.appendNum "Server error " r.status.toFloat)
  if (← queued.get) then
    queued.set false
    compileNow

def edit (s : String) : ActionM Unit := do
  source.set s
  cancel (← timer.get)
  timer.set (← after 700 onCompile)

def key (k : Key) : ActionM Unit := do
  if k.ctrlOrMeta && k.key == "Enter" then compileNow

def toggleLog : ActionM Unit := showLog.modify (!·)

shief_app where
  style "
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
  on onLoaded := loaded
  on onCompiled := compiled
  on onCompile := compileNow
  on mount := fetch (.get "/api/playground/source") onLoaded
  view {
    <div class="pg">
      <header>
        <strong>"Shief playground"</strong>
        <button type="button" on:click={compileNow} prop:disabled={busy}>"Run"</button>
        <span class="status" class:err={failed} class:busy={busy}>{status}</span>
        <button type="button" class="tab" class:on={showLog} on:click={toggleLog}>"Log"</button>
      </header>
      <main>
        <textarea spellcheck="false" prop:value={source} on:input={edit} on:keydown={key}></textarea>
        <div class="out">
          <iframe title="App" src={s!"/web/playground-run.html?v={build}"} class:hidden={showLog}></iframe>
          <pre class="log" class:hidden={!showLog}>{log}</pre>
        </div>
      </main>
    </div>
  }

end Playground

end Examples.Playground
