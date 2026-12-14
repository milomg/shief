import Shief.Html
import Shief.Std

/-! Routes with `<Match>`, components, host calls, event modifiers and app CSS. The app's
model holds what the whole app is about (the route, who is signed in); the item page is a component that
keeps what only it needs (its request and what came back), reads the session from a context, and says
with `on!` what its coming, changing and going set off. -/

namespace Examples.FullApp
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

/-- Who is signed in. -/
structure Session where
  user  : String := "Ada"
  token : String := "tok-init"
  deriving BEq, Inhabited

/-- The session, for whatever needs it: the app provides it and the item page reads it, with nothing in
between passing it on. -/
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

/-- What only the item page needs: the session's token, and what its request brought. -/
structure Model where
  token  : String := ""
  status : String := "loading"
  reqId  : String := ""
  body   : String := ""
  deriving Inhabited

inductive Msg where
  | loaded (r : Response) | reset | back

def loaded (s : Model) (r : Response) : Model :=
  let s := { s with reqId := (r.header? "x-req-id").getD "" }
  if !r.ok then { s with body := r.body, status := "error" } else
  match r.json with
  | .ok j => { s with body := (j.fieldAs? (α := String) "summary").toOption.getD r.body, status := "ready" }
  | .error e => { s with body := e, status := "parse-err" }

/-- An item's page, given the item's id and title. Its fetch runs while it shows that item, so another id
or leaving aborts it. Which item was opened is saved as the page comes and with each new id; a new id
also starts the page over; leaving saves which item it was. -/
def page : Component (UInt32 × String) Model Msg FullApp.Msg where
  init _ := {}
  update
    | .loaded r, _, s => loaded s r
    | .reset, _, s => { s with status := "loading", reqId := "", body := "" }
    | .back, _, s => s
  emit
    | .back, _, _ => some (.go .home "/")
    | _, _, _ => none
  on := session.read (fun se s => { s with token := se.token }) ++ on! ((id, _), s) =>
    | mount, id  => storageSet "lastOpenedItem" (toString id)
    | id         => send .reset
    | while true => (fetch ((Request.get s!"/api/items/{id}").withBearer s.token) .loaded).as s!"item/{id}"
    | unmount    => storageSet "lastClosedItem" (toString id)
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

/-- Passes the color on to the badge without using it. -/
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
  init := fun _ => {}, update, view
  -- The session for every page; where it starts, history as it navigates and is followed back and forward, the
  -- role saved, and the lock remembered as it turns on and off
  on := session.provide (·.session) ++ on! s =>
    | mount            => #[getLocation .located, storageGet "role" .storedRole]
    | msg (.go _ url)  => pushState url
    | msg (.setRole r) => storageSet "role" r
    | while true       => onPopState .located
    | posedge s.locked => storageSet "locked" "yes"
    | negedge s.locked => storageSet "locked" "no"
  : App Model Msg } (css := ".full-app { display: grid; }\n.badge { font-weight: bold; }")

end Examples.FullApp
