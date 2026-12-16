import Shief.Html
import Shief.Std

namespace TestApps.FullApp
open Shief

inductive Route where
  | home
  | item (id : UInt32) (title : String)
  | settings
  deriving BEq, Inhabited

def parseRoute (loc : Location) : Route :=
  match loc.segments.toList with
  | ["items", idStr] => .item (idStr.toNat?.getD 0).toUInt32 ((loc.queryParam? "t").getD "Untitled")
  | ["settings"] => .settings
  | _ => .home

structure Card where
  title : String
  color : String
  deriving BEq, Inhabited

structure Session where
  user  : String := "Ada"
  token : String := "tok-init"
  deriving BEq, Inhabited

initialize session : Context Session ← Context.new {}

structure Model where
  session     : Session := {}
  route       : Route := .home
  locked      : Bool := false
  lockEdges   : UInt32 := 0
  unlockEdges : UInt32 := 0
  role        : String := "viewer"
  savedPref   : String := ""
  outerHits   : UInt32 := 0
  innerHits   : UInt32 := 0
  linkHits    : UInt32 := 0
  docUrl      : String := "https://lean-lang.org"
  cards       : Array Card := #[{ title := "Alpha", color := "red" }, { title := "Beta", color := "blue" }]
  deriving Inhabited

inductive Msg where
  | located (loc : Location) | go (r : Route) (url : String) | signInBob | toggleLock
  | setRole (r : String) | storedRole (r : Option String) | hitOuter | hitInner | hitLink | recolor

def update : Msg → Model → Model
  | .located loc, s => { s with route := parseRoute loc }
  | .go r _, s => { s with route := r }
  | .signInBob, s => { s with session := { user := "Bob", token := "tok-bob" } }
  | .toggleLock, s =>
    if s.locked then { s with locked := false, unlockEdges := s.unlockEdges + 1 }
    else { s with locked := true, lockEdges := s.lockEdges + 1 }
  | .setRole r, s | .storedRole (some r), s => { s with role := r, savedPref := r }
  | .storedRole none, s => s
  | .hitOuter, s => { s with outerHits := s.outerHits + 1 }
  | .hitInner, s => { s with innerHits := s.innerHits + 1 }
  | .hitLink, s => { s with linkHits := s.linkHits + 1, docUrl := "https://example.com/docs" }
  | .recolor, s => { s with cards := s.cards.modify 0 ({ · with color := "gold" }) }

namespace Item

structure Model where
  token  : String := ""
  status : String := "loading"
  reqId  : String := ""
  body   : String := ""
  deriving Inhabited

inductive Msg where
  | loaded (r : Response) | back

def loaded (s : Model) (r : Response) : Model :=
  let s := { s with reqId := (r.header? "x-req-id").getD "" }
  if !r.ok then { s with body := r.body, status := "error" } else
  match r.json with
  | .ok j => { s with body := (j.fieldAs? (α := String) "summary").toOption.getD r.body, status := "ready" }
  | .error e => { s with body := e, status := "parse-err" }

def page : Component (UInt32 × String) Model Msg FullApp.Msg where
  init _ := {}
  update
    | .loaded r, _, s => loaded s r
    | .back, _, s => s
  emit
    | .back, _, _ => some (.go .home "/")
    | _, _, _ => none
  on := session.read (fun se s => { s with token := se.token })
    ++ Wire.before (fun _ o n => pure (if o.1.1 != n.1.1 then (n.1, { n.2 with status := "loading", reqId := "", body := "" }) else n))
    ++ Wire.onChange (·.1.1) (fun ((id, _), _) => storageSet "lastOpenedItem" (toString id)) (init := true)
    ++ Wire.watch (fun ((id, _), _) => some id) (fun id (_, s) => fetch ((Request.get s!"/api/items/{id}").withBearer s.token) .loaded)
    ++ Wire.onUnmount (fun ((id, _), _) => storageSet "lastClosedItem" (toString id))
  view := html! ((id, title), s) =>
    <section id="item-detail">
      <h2 id="item-title">{title}</h2>
      <span id="item-id">{id}</span>
      <span id="item-status">{s.status}</span>
      <span id="item-req">{s.reqId}</span>
      <p id="item-body">{s.body}</p>
      <button id="back-btn" type="button" on:click={.back}>"Back"</button>
    </section>

end Item

def colorBadge : View String Msg := html! c =>
  <span class="badge" data-color={c}>{c}</span>

def colorCard : View Card Msg := html! c =>
  <article class="card">
    <strong class="card-title">{c.title}</strong>
    <Mount view={colorBadge} state={c.color}/>
  </article>

def view : View Model Msg := html! s =>
  <main class="full-app">
    <div id="user-banner" data-user={s.session.user}>{"Hi, " ++ s.session.user}</div>
    <nav id="nav">
      <button id="nav-home" type="button" on:click={.go .home "/"}>"Home"</button>
      <button id="nav-item1" type="button" on:click={.go (.item 1 "One") "/items/1?t=One"}>"Item 1"</button>
      <button id="nav-item2" type="button" on:click={.go (.item 2 "Two") "/items/2?t=Two"}>"Item 2"</button>
      <button id="nav-settings" type="button" on:click={.go .settings "/settings"}>"Settings"</button>
      <button id="signin-bob" type="button" on:click={.signInBob}>"Sign in Bob"</button>
    </nav>
    <Match on={s.route}>
      <Case pat={Route.home}>
        <section id="page-home">
          <div id="bubble-box" on:click={.hitOuter}>
            <button id="stop-btn" type="button" on:click.stop={.hitInner}>"Stop"</button>
            <button id="bubble-btn" type="button" on:click={.hitInner}>"Bubble"</button>
          </div>
          <span id="outer-hits">{s.outerHits}</span>
          <span id="inner-hits">{s.innerHits}</span>
          <a id="doc-link" href={s.docUrl} on:click.prevent={.hitLink}>"Docs"</a>
          <span id="link-hits">{s.linkHits}</span>
          <button id="lock-toggle" type="button" on:click={.toggleLock}>"Toggle lock"</button>
          <button id="locked-btn" type="button" disabled={s.locked}>"Submit"</button>
          <span id="lock-edges">{s.lockEdges}</span>
          <span id="unlock-edges">{s.unlockEdges}</span>
          <button id="recolor-btn" type="button" on:click={.recolor}>"Recolor"</button>
          <div id="cards">
            <For each={s.cards} key={c.title} as=c>
              <Mount view={colorCard} state={c}/>
            </For>
          </div>
        </section>
      </Case>
      <Case pat={Route.item id title}>
        <Mount component={Item.page} props={(id, title)}/>
      </Case>
      <Case pat={Route.settings}>
        <section id="page-settings">
          <select id="role-select" prop:value={s.role} on:change={.setRole ev.value}>
            <option value="viewer">"Viewer"</option>
            <option value="editor">"Editor"</option>
            <option value="admin">"Admin"</option>
          </select>
          <span id="saved-pref">{s.savedPref}</span>
        </section>
      </Case>
    </Match>
  </main>

initialize App.run {
  init := {}, update, view
  on := session.provide (·.session)
    ++ Wire.onMount (fun _ => getLocation .located)
    ++ Wire.onMount (fun _ => storageGet "role" .storedRole)
    ++ Wire.onMsg (fun | .go _ url, _ => some (pushState url) | .setRole r, _ => some (storageSet "role" r) | _, _ => none)
    ++ Wire.keep (onPopState .located)
    ++ Wire.onChange (·.locked) (fun s => storageSet "locked" (if s.locked then "yes" else "no"))
  : App Model Msg } (css := ".full-app { display: grid; }\n.badge { font-weight: bold; }")

end TestApps.FullApp

