/-
  The playground (`web/playground.html`, served by `lake exe shief-dev`): edit a Shief app
  on the left; it is compiled on the dev server and runs in the frame on the right.

  Shows `fetch` and timers: typing schedules a compile 700 ms later (each keystroke cancels
  the previous timer), the compile is a `POST /api/playground/compile`, and the reply
  decides whether the frame reloads or the build log is shown.

  The server formats the summary line, so this app needs no number formatting or string
  splitting from the toolchain's library (which would add a few KB).
-/
import Shief.Compiler

namespace Examples.Playground

open Shief

def defaultSource : String := "import Shief.Compiler

namespace Playground

shief_app Main where
  signal count : UInt32 := 0
  memo   big   : Bool   := count >= 5

  action inc := count.modify (· + 1)
  action reset := count.set 0

  view {
    <div class=\"demo\" class:big={big}>
      <h1>\"Hello from Lean\"</h1>
      <p>\"Clicked \" {count} \" times\"</p>
      <button type=\"button\" on:click={inc}>\"+1\"</button>
      <button type=\"button\" on:click={reset}>\"Reset\"</button>
    </div>
  }
"

shief_app Playground where
  signal source  : String := defaultSource
  signal status  : String := "Loading…"
  signal log     : String := ""
  signal build   : UInt32 := 0
  signal failed  : Bool   := false
  signal busy    : Bool   := false
  signal showLog : Bool   := false
  var timer  : Handle := {}
  var queued : Bool   := false

  -- Restore the last compiled source, then compile it
  mount := do
    discard <| fetch (.get "/api/playground/source") loaded

  action loaded (r : Response) := do
    if r.ok && !r.body.isEmpty then source.set r.body
    compileNow

  action compileNow := do
    cancel (← timer.get)
    timer.set {}
    if (← busy.get) then
      queued.set true
    else
      busy.set true
      status.set "Compiling…"
      let req : Request := .post "/api/playground/compile" (← source.get) "text/x-lean"
      discard <| fetch req compiled

  -- Reply: 200 when it built, 422 when it didn't; the first line is the summary, then the log
  action compiled (r : Response) := do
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

  action edit (s : String) := do
    source.set s
    cancel (← timer.get)
    timer.set (← after 700 compileNow)

  action key (k : Key) := do
    if k.ctrlOrMeta && k.key == "Enter" then compileNow

  action toggleLog := showLog.modify (!·)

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

end Examples.Playground
