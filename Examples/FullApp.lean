import Shief.Compiler

namespace Examples.FullApp

open Shief Shief.Runtime

namespace Session

shief_shared where
  signal user     : String := "Ada"
  signal token    : String := "tok-init"
  memo   greeting : String := "Hi, " ++ user

def signIn (u t : String) : BaseIO Unit := do
  user.set u
  token.set t

end Session

def rowColor : Shief.Context String := ⟨"gray"⟩

namespace ColorBadge

shief_model where
  context rowColor

shief_view where
  style ".badge { font-weight: bold; }"
  view {
    <span class="badge" data-color={rowColor}>{rowColor}</span>
  }

end ColorBadge

-- Intermediate wrapper that never mentions `rowColor` — context threads transparently.
namespace ColorCard

shief_model where
  prop title : String

shief_view {
  <article class="card">
    <strong class="card-title">{title}</strong>
    <ColorBadge />
  </article>
}

end ColorCard

namespace UserBanner

shief_model where
  use Session (user, greeting)

shief_view {
  <div id="user-banner" data-user={user}>{greeting}</div>
}

end UserBanner

inductive Route where
  | home
  | item (id : UInt32) (title : String)
  | settings
  deriving BEq, Inhabited

def parseRoute (loc : Location) : Route :=
  match loc.segments.toList with
  | ["items", idStr] =>
    let id := (idStr.toNat?.getD 0).toUInt32
    let title := (loc.queryParam? "t").getD "Untitled"
    .item id title
  | ["settings"] => .settings
  | _ => .home

namespace ItemDetail

shief_model where
  prop     itemId   : UInt32
  prop     title    : String
  signal   status   : String := "loading"
  signal   reqId    : String := ""
  signal   body     : String := ""
  event    back
  callback onLoaded : Response

def loaded (r : Response) : ActionM Unit := do
  reqId.set ((r.header? "x-req-id").getD "")
  if r.ok then
    match r.json with
    | .ok j =>
      let summary := match j.fieldAs? (α := String) "summary" with
        | .ok s => s
        | .error _ => r.body
      body.set summary
      status.set "ready"
    | .error e =>
      body.set e
      status.set "parse-err"
  else
    body.set r.body
    status.set "error"

def goBack : ActionM Unit := back.emit

shief_view where
  on onLoaded := loaded
  on mount, itemId := do
    let id ← itemId.get
    status.set "loading"
    let tok ← Session.token.get
    let req := (Request.get s!"/api/items/{id}").withBearer tok
    fetch req onLoaded
  on unmount := do
    storageSet "lastClosedItem" (toString (← itemId.get))
  view {
    <section id="item-detail">
      <h2 id="item-title">{title}</h2>
      <span id="item-id">{itemId}</span>
      <span id="item-status">{status}</span>
      <span id="item-req">{reqId}</span>
      <p id="item-body">{body}</p>
      <button id="back-btn" type="button" on:click={goBack}>"Back"</button>
    </section>
  }

end ItemDetail

structure ColorRow where
  title : String
  color : String
  deriving BEq, Inhabited, Shief.Store

namespace FullApp

shief_model where
  signal   route       : Route := .home
  signal   locked      : Bool := false
  signal   lockEdges   : UInt32 := 0
  signal   unlockEdges : UInt32 := 0
  signal   role        : String := "viewer"
  signal   outerHits  : UInt32 := 0
  signal   innerHits  : UInt32 := 0
  signal   linkHits   : UInt32 := 0
  signal   docUrl     : String := "https://lean-lang.org"
  signal   savedPref  : String := ""
  signal   cards      : Array ColorRow := #[{ title := "Alpha", color := "red" }, { title := "Beta", color := "blue" }]
  callback onPopCb    : Location

def onPop (loc : Location) : ActionM Unit := route.set (parseRoute loc)

def goHome : ActionM Unit := do
  pushState "/"
  route.set .home

def goItem1 : ActionM Unit := do
  pushState "/items/1?t=One"
  route.set (.item 1 "One")

def goItem2 : ActionM Unit := do
  pushState "/items/2?t=Two"
  route.set (.item 2 "Two")

def goSettings : ActionM Unit := do
  pushState "/settings"
  route.set .settings

def toggleLock : ActionM Unit := locked.modify (!·)
def setRole (v : String) : ActionM Unit := role.set v
def hitOuter : ActionM Unit := outerHits.modify (· + 1)
def hitInner : ActionM Unit := innerHits.modify (· + 1)

def hitLink : ActionM Unit := do
  linkHits.modify (· + 1)
  docUrl.set "https://example.com/docs"

def signInBob : ActionM Unit := Session.signIn "Bob" "tok-bob"

def recolorFirst : ActionM Unit := do
  cards.modify fun cs =>
    if h : 0 < cs.size then cs.set 0 { cs[0] with color := "gold" } else cs

shief_app manifest:="dist/fullapp-manifest.js" where
  style ".full-app { display: grid; }"
  on onPopCb := onPop
  on mount := do
    let loc ← getLocation
    route.set (parseRoute loc)
    discard <| onPopState onPopCb
    let pref ← storageGet "role"
    if let some p := pref then
      role.set p
      savedPref.set p
  on role := do
    let r ← role.get
    storageSet "role" r
    savedPref.set r
  on posedge locked := lockEdges.modify (· + 1)
  on negedge locked := unlockEdges.modify (· + 1)
  view {
    <main class="full-app">
      <UserBanner />
      <nav id="nav">
        <button id="nav-home" type="button" on:click={goHome}>"Home"</button>
        <button id="nav-item1" type="button" on:click={goItem1}>"Item 1"</button>
        <button id="nav-item2" type="button" on:click={goItem2}>"Item 2"</button>
        <button id="nav-settings" type="button" on:click={goSettings}>"Settings"</button>
        <button id="signin-bob" type="button" on:click={signInBob}>"Sign in Bob"</button>
      </nav>

      <Match on={route}>
        <Case pat={Route.home}>
          <section id="page-home">
            <div id="bubble-box" on:click={hitOuter}>
              <button id="stop-btn" type="button" on:click.stop={hitInner}>"Stop"</button>
              <button id="bubble-btn" type="button" on:click={hitInner}>"Bubble"</button>
            </div>
            <span id="outer-hits">{outerHits}</span>
            <span id="inner-hits">{innerHits}</span>
            <a id="doc-link" href={docUrl} on:click.prevent={hitLink}>"Docs"</a>
            <span id="link-hits">{linkHits}</span>
            <button id="lock-toggle" type="button" on:click={toggleLock}>"Toggle lock"</button>
            <button id="locked-btn" type="button" disabled={locked}>"Submit"</button>
            <span id="lock-edges">{lockEdges}</span>
            <span id="unlock-edges">{unlockEdges}</span>
            <button id="recolor-btn" type="button" on:click={recolorFirst}>"Recolor"</button>
            <div id="cards">
              <For each={cards} key={c.title} as=(c, cs)>
                <Provide rowColor={c.color}>
                  <ColorCard title={c.title} />
                </Provide>
              </For>
            </div>
          </section>
        </Case>
        <Case pat={Route.item id title}>
          <ItemDetail itemId={id} title={title} on:back={goHome} />
        </Case>
        <Case pat={Route.settings}>
          <section id="page-settings">
            <select id="role-select" prop:value={role} on:change={setRole}>
              <option value="viewer">"Viewer"</option>
              <option value="editor">"Editor"</option>
              <option value="admin">"Admin"</option>
            </select>
            <span id="saved-pref">{savedPref}</span>
          </section>
        </Case>
      </Match>
    </main>
  }

end FullApp

end Examples.FullApp
