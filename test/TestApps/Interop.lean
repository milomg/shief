import Shief.Html
import Shief.Std
import Shief.Js

namespace TestApps.Interop
open Shief

structure Timer where
  id    : UInt32
  label : String
  ticks : UInt32 := 0
  deriving BEq, Inhabited

structure Item where
  id     : UInt32
  name   : String
  isOpen : Bool := false
  deriving BEq, Inhabited

structure Group where
  id     : UInt32
  name   : String
  items  : Array Item
  isOpen : Bool := false
  deriving BEq, Inhabited

def terms0 : Array Item := #[{ id := 1, name := "a" }, { id := 2, name := "b" }, { id := 3, name := "c" }]

structure Clash where
  id : UInt32
  deriving BEq
instance : Hashable Clash := ⟨fun _ => 7⟩

structure Fresh where
  n : UInt32
instance : BEq Fresh := ⟨fun _ _ => false⟩
instance : Value Fresh := ⟨(Value.write ·.n)⟩

structure Model where
  width   : Float := 0
  boxW    : Float := 0
  total   : UInt32 := 0
  focuses : UInt32 := 0
  timers  : Array Timer := #[]
  editing : Option UInt32 := none
  focused : String := ""
  said    : String := ""
  pings   : Array UInt32 := #[]
  pinged  : UInt32 := 0
  nextId  : UInt32 := 1
  files   : Array String := #[]
  pasted  : String := ""
  scrollY : Float := 0
  escapes : UInt32 := 0
  keyedId : UInt32 := 1
  clash   : Array UInt32 := #[1, 2, 3]
  pos     : String := ""
  stamp   : String := ""
  kept    : Ev := default
  keptNow : String := ""
  later   : String := ""
  shift   : UInt32 := 0
  terms   : Array Item := terms0
  groups  : Array Group := #[
    { id := 1, name := "g1", items := #[{ id := 1, name := "x" }, { id := 2, name := "y" }] },
    { id := 2, name := "g2", items := #[{ id := 3, name := "z" }] }]
  flag    : Bool := false
  mode    : UInt32 := 0
  fragKey : UInt32 := 1
  hit     : String := ""
  jsOut   : String := ""
  jsHeld  : JsRef := JsRef.null
  deriving Inhabited

inductive Msg where
  | enter (s : String) | escaped | focused | measure | measured (s : Size) | sized (s : Size) | removeFirst
  | tick (id : UInt32) | edit (id : UInt32) | rowFocused (id : UInt32) | widget (id : UInt32) (v : Float)
  | addPinger | ping | clearPings | nextKey | rotClash
  | dragOver | dropped (fs : Array FileInfo) | read (name text : String) | pasted (s : String) | scrolled (y : Float)
  | pos (x y : Float) | stamped (a : Array Arg) | keep (e : Ev) | showKept
  | hit (s : String) | revTerms | rotTerms | dropTerm | clearTerms | resetTerms | toggleFlag | setMode (m : UInt32) | nextFrag
  | revGroups | revItems (g : UInt32) | toggleGroup (g : UInt32) | toggleItem (g i : UInt32)
  | reshift
  | jsRun | jsDrop

def update : Msg → Model → Model
  | .enter v, s => { s with timers := s.timers.push { id := s.nextId, label := v }, nextId := s.nextId + 1 }
  | .escaped, s => { s with escapes := s.escapes + 1 }
  | .focused, s => { s with focuses := s.focuses + 1 }
  | .measure, s => s
  | .measured sz, s => { s with width := sz.w }
  | .sized sz, s => { s with boxW := sz.w }
  | .removeFirst, s => { s with timers := s.timers.extract 1 s.timers.size }
  | .tick id, s => { s with total := s.total + 1, timers := s.timers.map fun t => if t.id == id then { t with ticks := t.ticks + 1 } else t }
  | .edit id, s => { s with editing := some id }
  | .rowFocused id, s => { s with focused := toString id }
  | .widget id v, s => { s with said := s!"{id}:{v.toUInt32}" }
  | .addPinger, s => { s with pings := s.pings.push s.nextId, nextId := s.nextId + 1 }
  | .ping, s => { s with pinged := s.pinged + 1 }
  | .clearPings, s => { s with pings := #[] }
  | .nextKey, s => { s with keyedId := s.keyedId + 1 }
  | .rotClash, s => { s with clash := s.clash.extract (s.clash.size - 1) s.clash.size ++ s.clash.extract 0 (s.clash.size - 1) }
  | .dragOver, s => s
  | .dropped fs, s => { s with files := fs.map (·.name) }
  | .read name text, s => { s with files := s.files.map fun f => if f == name then s!"{name}: {text}" else f }
  | .pasted t, s => { s with pasted := t }
  | .scrolled y, s => { s with scrollY := y }
  | .pos x y, s => { s with pos := s!"{x.toUInt32},{y.toUInt32}" }
  | .stamped a, s => { s with stamp := s!"{Arg.strAt a 0}:{(Arg.numAt a 1).toUInt32}" }
  | .keep e, s => { s with kept := e, keptNow := e.value }
  | .hit h, s => { s with hit := h }
  | .revTerms, s => { s with terms := s.terms.reverse }
  | .rotTerms, s => { s with terms := s.terms.extract 1 s.terms.size ++ s.terms.extract 0 1 }
  | .dropTerm, s => { s with terms := s.terms.eraseIdxIfInBounds 1 }
  | .clearTerms, s => { s with terms := #[] }
  | .resetTerms, s => { s with terms := terms0 }
  | .toggleFlag, s => { s with flag := !s.flag }
  | .setMode m, s => { s with mode := m }
  | .nextFrag, s => { s with fragKey := s.fragKey + 1 }
  | .revGroups, s => { s with groups := s.groups.reverse }
  | .revItems g, s => { s with groups := s.groups.map fun x => if x.id == g then { x with items := x.items.reverse } else x }
  | .toggleGroup g, s => { s with groups := s.groups.map fun x => if x.id == g then { x with isOpen := !x.isOpen } else x }
  | .toggleItem g i, s => { s with groups := s.groups.map fun x => if x.id != g then x else
      { x with items := x.items.map fun y => if y.id == i then { y with isOpen := !y.isOpen } else y } }
  | .reshift, s => { s with shift := s.shift + 1 }
  | .jsRun, s => s
  | .jsDrop, s => { s with jsHeld := JsRef.null, jsOut := "dropped" }
  | .showKept, s => let e := s.kept
    { s with later := s!"[{e.value}|{e.checked}|{e.x.toUInt32}|{e.detail.size}|{e.read "stamp" |>.size}]" }

inductive PingMsg where
  | start | ping

def pinger : Component UInt32 Bool PingMsg Msg where
  init _ := false
  update
    | .start, _, _ => true
    | .ping, _, started => started
  emit
    | .ping, _, _ => some .ping
    | .start, _, _ => none
  view := html! (_, started) =>
    <li class="pinger" class:on={started}><button type="button" on:click={.start}>"start"</button></li>
  on := Wire.when (·.2) (every 500 .ping)

inductive BoxMsg where
  | go | hit

def focusBox : Component String UInt32 BoxMsg Msg where
  init _ := 0
  update
    | .go, _, n => n
    | .hit, _, n => n + 1
  on := Wire.onMsg fun | .go, _ => some (focus ".box-in") | _, _ => none
  view := html! (id, n) =>
    <div id={id} class="fbox">
      <input class="box-in" type="text" on:focus={.hit} />
      <button class="box-go" type="button" on:click={.go}>"focus"</button>
      <span class="box-n">{n}</span>
    </div>

inductive KeyedMsg where
  | inc

def keyedCounter : Component UInt32 UInt32 KeyedMsg Msg where
  init _ := 0
  update
    | .inc, _, n => n + 1
  view := html! (k, n) =>
    <div class="kbox">
      <span class="kkey">{k}</span>
      <span class="kval">{n}</span>
      <button class="kinc" type="button" on:click={.inc}>"+"</button>
    </div>

structure Ticks where
  n  : UInt32 := 0
  on : Bool := false
  deriving BEq, Inhabited

inductive TickMsg where
  | start | tick

def ticker : Component UInt32 Ticks TickMsg Msg where
  init _ := {}
  update
    | .start, _, t => { t with on := true }
    | .tick, _, t => { t with n := t.n + 1 }
  view := html! (_, t) =>
    "ticks " <span class="tk-n">{t.n}</span> <button class="tk-go" type="button" on:click={.start}>"go"</button>
  on := Wire.when (·.2.on) (every 100 .tick)

def keyedFrag : View Model Msg := html! s =>
  <span class="kf">{s.fragKey}</span> <span class="kf2" on:click={.hit s!"kf {s.fragKey}"}>"two"</span>

def frags : View Model Msg := html! s =>
  <h3 class="frags">"Fragments"</h3>
  <dl class="terms">
    <For each={s.terms} key={t.id} as=t>
      <dt on:click={.hit s!"dt {t.id}"}>{t.name}</dt>
      <dd on:click={.hit s!"dd {t.id}"}>"def of "{t.name}</dd>
    </For>
  </dl>
  <p class="plain1"><For each={s.terms} key={t.id} as=t>{t.name}</For></p>
  <p class="plain2"><For each={s.terms} key={t.id} as=t>{t.name}";"</For></p>
  <svg class="dots"><For each={s.terms} key={t.id} as=t><circle r="1"/><text>{t.name}</text></For></svg>
  <span class="maybe"><Show when={s.flag}>"yes"</Show></span>
  <div class="empty-show"><Show when={s.flag}></Show></div>
  <span class="both"><Show when={s.flag}><Show when={s.mode == 1}>"both"</Show></Show></span>
  <div class="nest">
    <For each={s.groups} key={g.id} as=g>
      <h4 on:click={.hit s!"group {g.id}"}>{g.name}</h4>
      <For each={g.items} key={i.id} as=i>
        <b class="it" on:click={.hit s!"item {g.id}.{i.id}"}>{i.name}</b>
        <Show when={i.isOpen}><i class="deep" on:click={.hit s!"deep {g.id}.{i.id}"}>"deep"</i></Show>
      </For>
      <Show when={g.isOpen}><u class="foot" on:click={.hit s!"foot {g.id}"}>"foot"</u></Show>
    </For>
  </div>
  <ul class="marked">
    <For each={s.groups} key={g.id} as=g><Show when={g.isOpen}><li class="mk" on:click={.hit s!"mk {g.id}"}>{g.name}</li></Show></For>
  </ul>
  <ol class="kinds">
    <For each={s.groups} key={g.id} as=g>
      <Match on={(g.isOpen, g.id)}>
        <Case pat={(true, 1)}><Mount component={ticker} props={g.id}/></Case>
        <Case pat={(true, _)}><b class="kd" on:click={.hit s!"kd {g.id}"}>{g.name}</b>"!"</Case>
        <Case pat={(false, 2)}><i class="kc" on:click={.hit s!"kc {g.id}"}>{g.name}</i></Case>
      </Match>
    </For>
  </ol>
  <Show when={s.flag}><For each={s.terms} key={t.id} as=t><a class="direct" on:click={.hit s!"direct {t.id}"}>{t.name}</a></For></Show>
  <Match on={s.mode}>
    <Case pat={0}><em class="m0" on:click={.hit "m0"}>"zero"</em>" and text"</Case>
    <Case pat={1}><Mount component={ticker} props={s.mode}/></Case>
  </Match>
  <Mount view={keyedFrag} key={s.fragKey}/>
  <span class="hit">{s.hit}</span>

def view : View Model Msg := html! s =>
  <div class="interop">
    <input class="name" type="text" on:keydown.enter={.enter ev.value} on:keydown.escape={.escaped} on:focus={.focused} />
    <span class="escapes">{s.escapes}</span>
    <details class="more" open={s.escapes != 0}><summary>"More"</summary></details>
    <div class="box" use:measure={()} on:size={.sized ev.size}>"box"</div>
    <button class="measure" type="button" on:click={.measure}>"Measure"</button>
    <button class="remove" type="button" on:click={.removeFirst}>"Remove first"</button>
    <p>"width "<span class="width">{s.width}</span>" · box "<span class="box-w">{s.boxW}</span>
      " · ticks "<span class="total">{s.total}</span>" · focus "<span class="focuses">{s.focuses}</span>
      " · row "<span class="row-focus">{s.focused}</span>" · widget "<span class="said">{s.said}</span></p>
    <ul class="timers">
      <For each={s.timers} key={t.id} as=t>
        <li class="ticker">
          <span class="label">{t.label}": "{t.ticks}</span>
          <b class="widget" use:widget={t.ticks} on:widget={.widget t.id (ev.num 0)}></b>
          <button class="edit" type="button" on:click={.edit t.id}>"edit"</button>
          <input class="field" type="text" use:focus={s.editing == some t.id} on:focus={.rowFocused t.id} />
        </li>
      </For>
    </ul>
    <button class="add-ping" type="button" on:click={.addPinger}>"Add pinger"</button>
    <button class="clear-pings" type="button" on:click={.clearPings}>"Clear pingers"</button>
    <span class="pinged">{s.pinged}</span>
    <button class="reshift" type="button" on:click={.reshift}>"reshift"</button>
    <ul class="pings">
      <For each={s.pings} key={p} as=p><Mount component={pinger} props={p}/></For>
    </ul>
    <div class="drop" on:dragover.prevent={.dragOver} on:drop.prevent={.dropped ev.files}>"Drop files"</div>
    <ul class="files"><For each={s.files} as=f><li>{f}</li></For></ul>
    <input class="paste" type="text" on:paste={.pasted ev.text} />
    <span class="pasted">{s.pasted}</span>
    <div class="scroller" on:scroll={.scrolled ev.scroll.top}><div class="tall">"scroll me"</div></div>
    <span class="scroll-y">{s.scrollY}</span>
    <div class="pos" on:pointerdown={.pos ev.x ev.y}>{s.pos}</div>
    <button class="stamp" type="button" on:click={.stamped (ev.read "stamp")}>{s.stamp}</button>
    <input class="keep" type="text" on:input={.keep ev} />
    <button class="show-kept" type="button" on:click={.showKept}>"show"</button>
    <span class="kept-now">{s.keptNow}</span><span class="kept-later">{s.later}</span>
    <Mount component={focusBox} props={"fbox-a"}/>
    <Mount component={focusBox} props={"fbox-b"}/>
    <button class="next-key" type="button" on:click={.nextKey}>"Next key"</button>
    <Mount component={keyedCounter} key={s.keyedId} props={s.keyedId}/>
    <Show when={s.keyedId % 2 == 0}><Mount component={focusBox} props={"fbox-c"}/></Show>
    <button class="rot-clash" type="button" on:click={.rotClash}>"rotate"</button>
    <ul class="clash"><For each={s.clash} key={Clash.mk x} as=x><li data-f={Fresh.mk (x + s.shift)}>{x}</li></For></ul>
    <div class="frag-ctl">
      <button class="rev-terms" type="button" on:click={.revTerms}>"reverse"</button>
      <button class="rot-terms" type="button" on:click={.rotTerms}>"rotate"</button>
      <button class="drop-term" type="button" on:click={.dropTerm}>"drop"</button>
      <button class="clear-terms" type="button" on:click={.clearTerms}>"clear"</button>
      <button class="reset-terms" type="button" on:click={.resetTerms}>"reset"</button>
      <button class="flag" type="button" on:click={.toggleFlag}>"flag"</button>
      <button class="mode0" type="button" on:click={.setMode 0}>"mode 0"</button>
      <button class="mode1" type="button" on:click={.setMode 1}>"mode 1"</button>
      <button class="next-frag" type="button" on:click={.nextFrag}>"next"</button>
      <button class="rev-groups" type="button" on:click={.revGroups}>"reverse groups"</button>
      <button class="rev-items" type="button" on:click={.revItems 1}>"reverse g1"</button>
      <button class="open-g1" type="button" on:click={.toggleGroup 1}>"g1"</button>
      <button class="open-g2" type="button" on:click={.toggleGroup 2}>"g2"</button>
      <button class="open-y" type="button" on:click={.toggleItem 1 2}>"y"</button>
    </div>
    <div class="js-box" prop:jsObj={s.jsHeld}>
      <span class="js-out">{s.jsOut}</span>
      <button class="js-run" type="button" on:click={.jsRun}>"js"</button>
      <button class="js-drop" type="button" on:click={.jsDrop}>"drop"</button>
    </div>
    <section class="frag-host"><Mount view={frags}/></section>
  </div>

def css : String := "
.interop .scroller { height: 80px; overflow: auto; border: 1px solid #ddd; }
.interop .tall { height: 400px; }
.interop .drop { padding: 16px; border: 2px dashed #bbb; }"

def jsWire : Wire Model Msg := Wire.before fun m _ s => do
  match m with
  | some .jsRun =>
    let g ← Js.global
    let math := (← g.get "Math").asRef
    let mx := (← math.call "max" #[(3 : Nat), (42 : Nat), (7 : Nat)]).asU32
    let jsonObj := (← g.get "JSON").asRef
    let o ← Js.newObject
    o.set "a" (1 : Nat)
    o.set "b" "hi"
    o.set "c" true
    let hasA ← o.has "a"
    let deleted ← match ← o.delete? "c" with | .ok b => pure b | .error _ => pure false
    let jsStr := (← jsonObj.call "stringify" #[o]).asStr
    let arr ← Js.newArray #[(10 : Nat), (20 : Nat), (30 : Nat)]
    let second := (← arr.getAt 1).asU32
    let mapCtor := (← g.get "Map").asRef
    let mp ← mapCtor.new #[]
    discard <| mp.call "set" #["k", (99 : Nat)]
    let mv := (← mp.call "get" #["k"]).asU32
    let isMap ← mp.instanceOf mapCtor
    let tp ← mp.typeOf
    let sameObj ← o.strictEq o
    let errTag ← match ← o.call? "noSuchMethod" #[] with
      | .ok _ => pure "noerr"
      | .error _ => pure "caught"
    let root ← Js.root
    let btn := (← root.call "querySelector" #[".js-run"]).asRef
    let btnTag := (← btn.get "tagName").asStr
    let evType ← match ← Js.currentEvent with
      | some ev => pure (← ev.get "type").asStr
      | none => pure "none"
    let curElSame ← match ← Js.currentElement with
      | some el => el.strictEq btn
      | none => pure false
    let held ← Js.newObject
    held.set "tag" "from-lean"
    let summary := s!"{mx}|{jsStr}|{hasA}/{deleted}|{second}|{mv}/{isMap}/{tp}/{sameObj}|{errTag}|{btnTag}/{evType}/{curElSame}"
    return { s with jsOut := summary, jsHeld := held }
  | _ => return s

initialize App.run {
  init := {}, update, view
  on := Wire.onMsg (fun
      | .enter _, _ => some (focus ".name")
      | .measure, _ => some (measure ".box" .measured)
      | _, _        => none)
    ++ Wire.onMsgs (fun | .dropped fs, _ => fs.map fun f => readText f (.read f.name) | _, _ => #[])
    ++ Wire.each (·.timers) (·.id) (fun t => every 1000 (.tick t.id))
    ++ jsWire
  : App Model Msg } (css := css)

end TestApps.Interop

