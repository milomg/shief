import Shief.Runtime

/-!
# Shief: apps, views and lists

A view, `View σ μ`, reads a state `σ` and its events send messages `μ`; `html!` (`Shief/Html.lean`)
builds one from HTML-like syntax, with its template laid out at compile time. An app (`App`, a `Machine`
with nothing above it) is `init`, `update : μ → σ → σ` and a view, as in Elm, plus `on` (`on!`, `Shief/On.lean`): the host calls each step
makes, given its message (if any) and what was seen before and after. A call with a key runs while `on`
keeps listing it; one without is made once. A `Component` is the same with state kept where it is
mounted, and an app is the outermost one; either reads a `Context` (`Shief/Context.lean`) for a value
from a component above without it being passed down. An element's directives (`use:d={v}`, `Sink.use`) are host code tied
to the element's life. Both report back as events, a call to the instance that made it and a directive
on its element, whose data handlers read by name (`Ev.read`, `Ev.detail`).

Everything mounted is a `Mount`: a template (mounted, an `Inst`), a component, a list of any one of
them, and a `Switch` (`<Show>`, `<Match>`, `key={…}`) of them. Its mounted state
is a plain value; a template's holes hold them as `Live`, their type hidden (`Erased`, which a `<Match>` of
arms of different types holds too). A template is any run of sibling nodes; the host knows an instance's
range from its first node, which is all Lean names to move or remove it. Mounting clones a template; an
update re-reads every hole against the previous state and patches what changed. An instance whose state
is the same object as before is skipped whole, so rows of an unchanged item cost one pointer comparison.
Keyed lists move only rows off a longest increasing subsequence; a list without keys shares their code,
its rows never moving. Only the loops over a list's rows are compiled for each list; what decides which rows
come, go and move is one copy for all of them. Slots are view parameters.
-/

namespace Shief
open Shief.Runtime

/-! ## Wire format (read by `web/shief-host.js`) -/

@[inline] private def op (code : UInt8) : BaseIO Unit := do
  OpBuf.wireReserve 1 0 0
  OpBuf.wireOp code
@[inline] private def u32 (v : UInt32) : BaseIO Unit := OpBuf.wireU32 v
@[inline] private def str (s : String) : BaseIO Unit := OpBuf.wireStrTagged s

/-- A value the host can put in a text node, an attribute or a property. -/
class Value (α : Type) where
  write : α → BaseIO Unit

instance : Value String := ⟨fun s => do u32 0; str s⟩
instance : Value UInt32 := ⟨fun v => do u32 1; u32 v⟩
instance : Value Bool := ⟨fun b => u32 (if b then 3 else 2)⟩
instance : Value Float := ⟨fun v => do u32 5; OpBuf.wireReserve 0 0 1; OpBuf.wireF64 v⟩
/-- `none` removes an attribute. -/
instance {α : Type} [Value α] : Value (Option α) := ⟨fun | none => u32 4 | some v => Value.write v⟩
/-- `null` on the host: a directive that needs no value (`use:measure={()}`). -/
instance : Value Unit := ⟨fun _ => u32 4⟩
/-- A JavaScript array. -/
instance {α : Type} [Value α] : Value (Array α) := ⟨fun xs => do u32 6; u32 xs.size.toUInt32; xs.forM Value.write⟩

/-- A host call's argument or a value read from an event: a string, a number (or boolean), or anything else. -/
inductive Arg where
  | str (s : String)
  | num (v : Float)
  | null
  deriving Inhabited

instance : Value Arg := ⟨fun | .str s => Value.write s | .num v => Value.write v | .null => u32 4⟩
instance : Coe String Arg := ⟨.str⟩

/-- The event being handled: a DOM event, what a directive or a custom element sent, or what a host call
reported. It carries nothing itself; its data is read from the host by name while it is being handled
(`Ev.read`), so a handler pays only for what it reads. Read once the event is over (kept in the state, say),
it reads nothing. -/
structure Ev where
  private mk ::
  /-- Which event: a small number, so passing it around allocates nothing. -/
  private tok : Nat
  deriving Inhabited

/-- What the host's reader `name` (one of its `reads`: `web/shief-std.js`'s, or an app's own through `mount`'s
`reads`) makes of the event: its values, none once the event is over. Every accessor below is this. -/
@[extern "shief_ev_read"] opaque Ev.read (e : Ev) (name : @& String) : Array Arg

/-- The `i`th of `xs` as a string (`""` if it is not one). -/
@[inline] def Arg.strAt (xs : Array Arg) (i : Nat) : String := match xs[i]? with | some (.str s) => s | _ => ""
/-- The `i`th of `xs` as a number (0 if it is not one). -/
@[inline] def Arg.numAt (xs : Array Arg) (i : Nat) : Float := match xs[i]? with | some (.num v) => v | _ => 0

namespace Ev
/-- Reader `name`'s first value as a string (`""` if it is not one). -/
@[noinline] def readStr (e : Ev) (name : @& String) : String := Arg.strAt (e.read name) 0
/-- Reader `name`'s first value as a number (0 if it is not one). -/
@[noinline] def readNum (e : Ev) (name : @& String) : Float := Arg.numAt (e.read name) 0

/-- The target's `value`. -/
def value (e : Ev) : String := e.readStr "value"
/-- The target's `checked`. -/
def checked (e : Ev) : Bool := e.readNum "checked" != 0
def key (e : Ev) : String := e.readStr "key"
/-- A pointer's or the wheel's position, relative to the element with the handler. -/
def x (e : Ev) : Float := e.readNum "x"
def y (e : Ev) : Float := e.readNum "y"
/-- The wheel's movement, in pixels. -/
def dx (e : Ev) : Float := e.readNum "dx"
def dy (e : Ev) : Float := e.readNum "dy"
def buttons (e : Ev) : UInt32 := (e.readNum "buttons").toUInt32
/-- Shift 1, Ctrl 2, Alt 4, Meta 8. -/
def mods (e : Ev) : UInt32 := (e.readNum "mods").toUInt32
def pointer (e : Ev) : UInt32 := (e.readNum "pointer").toUInt32
/-- The `data-id` of the nearest element from the target up to the one with the handler, or `""`: which item
of a list was hit, for a handler on the list's container. -/
def dataId (e : Ev) : String := e.readStr "dataId"
/-- What a host call reported, what a directive or a custom element sent, or a click's count. -/
def detail (e : Ev) : Array Arg := e.read "detail"
def shift (e : Ev) : Bool := e.mods &&& 1 != 0
def ctrlOrMeta (e : Ev) : Bool := e.mods &&& 10 != 0
/-- The `i`th detail value as a string (`""` if it is not one). -/
def str (e : Ev) (i : Nat) : String := Arg.strAt e.detail i
/-- The `i`th detail value as a number (0 if it is not one). -/
def num (e : Ev) (i : Nat) : Float := Arg.numAt e.detail i
end Ev

/-! ## Views -/

/-- How the host applies a bound value: as a text node's text, as all the text an element holds, or to the
element's attribute, property, style property or class `name` (a class is on while the value is true), or as
the value of the host's directive `name` on the element (`use:name`). -/
inductive Sink where
  | text
  | content
  | attr (name : String)
  | prop (name : String)
  | style (name : String)
  | cls (name : String)
  | use (name : String)

@[inline] def Sink.write : Sink → BaseIO Unit
  | .text => u32 0
  | .attr n => do u32 1; str n
  | .prop n => do u32 2; str n
  | .style n => do u32 3; str n
  | .cls n => do u32 4; str n
  | .use n => do u32 5; str n
  | .content => u32 6

/-- Rewrites node `n`'s value through `sink`. -/
@[inline] def Sink.set {α : Type} [Value α] (sink : Sink) (n : NodeId) (v : α) : BaseIO Unit := do
  op 5; u32 n.raw; sink.write; Value.write v

/-- Something mounted in a template's hole, its type hidden (a template's holes differ in type). `Live.of`
makes one of anything that can be mounted. -/
structure Live (σ μ : Type) where
  update   : σ → BaseIO Unit
  /-- Takes the slot the event's route named here; reads the rest of the route. -/
  dispatch : UInt32 → Ev → BaseIO (Option μ)
  /-- `detach` removes its nodes from the DOM; otherwise its parent's removal takes them. -/
  dispose  : Bool → BaseIO Unit

/-- Anything that can be mounted, its type hidden: mounted at a place with its tag, it is `Live`. A template's
holes are these, and so are the arms of a `<Match>` that differ in type. -/
def Erased (σ μ : Type) := NodeId → UInt32 → σ → BaseIO (Live σ μ)

/-- How to make what can be mounted where the state is `σ` and messages are `μ`. Whatever holds one makes it
once: a template its holes when it is compiled, a hole what it mounts when first mounted (`once`), so that a
template can contain itself (a tree). -/
def Spec (_σ _μ τ : Type) := BaseIO τ

/-- A view laid out as a template: its HTML and, by slot, what fills it. -/
structure View (σ μ : Type) where
  html     : String
  /-- The host parses the template inside an `<svg>`. -/
  svg      : Bool := false
  need     : Array UInt32
  events   : Array (UInt32 × String × UInt32)
  /-- Bound nodes, by slot, and how each is applied. -/
  binds    : Array (UInt32 × Sink)
  /-- Writes every bound value, in order (`html!` makes this one straight-line function). -/
  mount    : σ → BaseIO Unit
  /-- Rewrites the bound nodes whose value changed between two states. -/
  patch    : σ → σ → UInt32 → BaseIO Unit
  handlers : Array (σ → Ev → Option μ)
  lists    : Array (UInt32 × Spec σ μ (Erased σ μ))
  /-- Slots of the nodes with directives, once each, which the host stops when an instance goes. -/
  uses     : Array UInt32 := #[]

/-- Nothing: an empty template, which is a marker comment. -/
instance {σ μ : Type} : Inhabited (View σ μ) :=
  ⟨{ html := "<!---->", need := #[0], events := #[], binds := #[], mount := fun _ => pure ()
     patch := fun _ _ _ => pure (), handlers := #[], lists := #[] }⟩

/-! ## Templates -/

/-- A view sent to the host, with its holes set up. An instance is left alone while its state is the same object,
or while `eq` (if any) finds it unchanged. -/
structure Tpl (σ μ : Type) where
  id    : UInt32
  view  : View σ μ
  holes : Array (UInt32 × Erased σ μ)
  eq    : Option (σ → σ → Bool)

initialize nextTpl : IO.Ref UInt32 ← IO.mkRef 0

/-- Sends the template to the host. Runs once per view (a list's row view: once per list). -/
def compile {σ μ : Type} (v : View σ μ) (eq : Option (σ → σ → Bool) := none) : BaseIO (Tpl σ μ) := do
  let id ← nextTpl.modifyGet fun n => (n, n + 1)
  op 1; u32 id; str v.html; u32 (if v.svg then 1 else 0); u32 v.need.size.toUInt32
  for n in v.need do u32 n
  u32 v.events.size.toUInt32
  for (k, ev, hd) in v.events do u32 k; str ev; u32 hd
  u32 v.binds.size.toUInt32
  for (k, sink) in v.binds do
    u32 k
    sink.write
  let mut holes := Array.mkEmpty v.lists.size
  for (k, hole) in v.lists do holes := holes.push (k, ← show BaseIO _ from hole)
  return { id, view := v, holes, eq }

/-! ## Mounting -/

private unsafe def sameImpl {α : Type} (a b : α) : Bool := ptrAddrUnsafe a == ptrAddrUnsafe b
/-- The same object (so certainly equal). -/
@[implemented_by sameImpl] def same {α : Type} (_ _ : α) : Bool := false

/-- Equality used to skip updating a row, a mounted view or a component: pointer identity first, then `==`
when available, recursing into pairs so tuple props like `(id, item)` skip when unchanged. A derived `==` does
not look at identity, so for a tree (a type that contains itself) it walks whole unchanged subtrees: leave
`BEq` off such a type, or give it a `PropsEq` of its own. -/
class PropsEq (α : Type) where
  eq : α → α → Bool

instance (priority := low) {α : Type} : PropsEq α := ⟨same⟩
instance (priority := default) {α : Type} [BEq α] : PropsEq α := ⟨fun a b => same a b || a == b⟩
instance (priority := high) {α β : Type} [PropsEq α] [PropsEq β] : PropsEq (α × β) :=
  ⟨fun a b => same a b || (PropsEq.eq a.1 b.1 && PropsEq.eq a.2 b.2)⟩
instance (priority := high) {α : Type} [PropsEq α] : PropsEq (Option α) :=
  ⟨fun | some a, some b => PropsEq.eq a b | none, none => true | _, _ => false⟩
-- Numbers and the like are not objects (asking for one's address makes one), so they go by value alone
instance (priority := high) : PropsEq UInt8 := ⟨(· == ·)⟩
instance (priority := high) : PropsEq UInt16 := ⟨(· == ·)⟩
instance (priority := high) : PropsEq UInt32 := ⟨(· == ·)⟩
instance (priority := high) : PropsEq UInt64 := ⟨(· == ·)⟩
instance (priority := high) : PropsEq Bool := ⟨(· == ·)⟩
instance (priority := high) : PropsEq Char := ⟨(· == ·)⟩
instance (priority := high) : PropsEq Float := ⟨(· == ·)⟩

/-- Whether `f` gives equal props for two states. -/
@[inline] def PropsEq.on {α β : Type} [PropsEq β] (f : α → β) (o n : α) : Bool := PropsEq.eq (f o) (f n)

/-- A place's bits above its node. `PARENT`: the node is an element, and the place is its end (what is mounted
there is all it holds); otherwise the place is before the node, an anchor. `LINK`: the place is the anchor of a
region at the top level of a fragment, so what is mounted there is a sibling of the fragment's nodes rather than
inside one, and its events' route goes on from the anchor (which names the fragment). `SIB`: the place is the
first node of something mounted in such a region, and what is mounted links as that does. -/
def PARENT : UInt32 := 0x8000_0000
def LINK : UInt32 := 0x4000_0000
def SIB : UInt32 := 0x2000_0000

/-- Node `n` (the first node of something mounted at `place`) as a place, linking as `place` does. -/
@[inline] def Runtime.NodeId.like (n place : NodeId) : NodeId := ⟨n.raw ||| (((place.raw >>> 1) ||| place.raw) &&& SIB)⟩

/-- What can be mounted: `τ` describes it, and mounted it is a plain value `ρ` that shows a state `σ` and
turns the events in it into messages `μ`. A template is one (`Tpl`, mounted as an `Inst`), a component
another; lists, `<Show>`, `<Match>` and remounting on a key are made of them. -/
class Mount (τ : Type) (ρ : outParam Type) (σ μ : outParam Type) where
  /-- Mounts at `place` (before an anchor or, with `PARENT`, at the end of an element; see `LINK`). The host names
  its top-level nodes by `slot` and `tag`, the hole of the template it is in, to route events. -/
  mount    : τ → σ → (place : NodeId) → (slot tag : UInt32) → BaseIO ρ
  update   : τ → ρ → σ → BaseIO ρ
  /-- Given the slot the event's route named; reads the rest of the route. -/
  dispatch : τ → ρ → UInt32 → Ev → BaseIO (Option μ)
  /-- `detach` removes its nodes from the DOM; otherwise its parent's removal takes them. -/
  dispose  : τ → ρ → Bool → BaseIO Unit

/-- A mounted thing with a first node, so it can be a list's row: its first node (the host knows the range of
nodes it starts), its slot, and the state it last showed. -/
class Rooted (ρ : Type) (σ : outParam Type) where
  first : ρ → NodeId
  slot  : ρ → UInt32
  last  : ρ → σ

/-- A mounted template. In a list it is a row: `slot` names it for events, and its state is its item
and the part of the list's state it sees. -/
structure Inst (σ μ : Type) where
  base  : NodeId
  slot  : UInt32
  last  : σ
  lists : Array (Live σ μ)

/-- Stops the directives of an instance's nodes. Out of line: `dispose` is copied into every list. -/
@[noinline] private def unuse (uses : @& Array UInt32) (base : UInt32) : BaseIO Unit :=
  uses.forM fun k => do op 13; u32 (base + k)

namespace Inst
variable {σ μ : Type}

def mount (t : Tpl σ μ) (s : σ) (place : NodeId) (slot tag : UInt32) : BaseIO (Inst σ μ) := do
  let size := t.view.need.size.toUInt32
  let base ← OpBuf.allocNodesReuse size
  op 2; u32 t.id; u32 base; u32 place.raw; u32 slot; u32 tag
  t.view.mount s
  let mut lists := #[]
  -- A hole's place: its node in the template, under the bits (`PARENT`, `LINK`) the template gave it
  for (k, mountList) in t.holes do
    lists := lists.push (← mountList ⟨base + k⟩ lists.size.toUInt32 s)
  return { base := ⟨base⟩, slot, last := s, lists }

def update (t : Tpl σ μ) (i : Inst σ μ) (s : σ) : BaseIO (Inst σ μ) := do
  if (match t.eq with | some eq => eq i.last s | none => same i.last s) then return i
  t.view.patch i.last s i.base.raw
  for l in i.lists do l.update s
  return { i with last := s }

/-- `detach` removes its nodes from the DOM (inner instances go with them); otherwise a bulk op does. Nested
regions and directives stop first, while their nodes are still in the page; then the node ids are released. -/
def dispose (t : Tpl σ μ) (i : Inst σ μ) (detach : Bool) : BaseIO Unit := do
  for l in i.lists do l.dispose false
  unless t.view.uses.isEmpty do unuse t.view.uses i.base.raw
  if detach then op 3; u32 i.base.raw
  OpBuf.releaseNodesRaw i.base.raw t.view.need.size.toUInt32

/-- Follows the route the host wrote (hole tag, slot)* down to the handler. -/
def dispatch (t : Tpl σ μ) (i : Inst σ μ) (ev : Ev) : BaseIO (Option μ) := do
  let tag ← In.levelTag
  let slot ← In.routeNext
  if slot == INVALID_ID then
    return (t.view.handlers[tag.toNat]?).bind (· i.last ev)
  match i.lists[tag.toNat]? with
  | some l => l.dispatch slot ev
  | none => return none

end Inst

instance {σ μ : Type} : Mount (Tpl σ μ) (Inst σ μ) σ μ := ⟨Inst.mount, Inst.update, fun t i _ ev => Inst.dispatch t i ev, Inst.dispose⟩
instance {σ μ : Type} : Rooted (Inst σ μ) σ := ⟨Inst.base, Inst.slot, Inst.last⟩

@[inline] private unsafe def modifyRefImpl {α : Type} (r : IO.Ref α) (f : α → BaseIO α) : BaseIO Unit := do
  let a ← ST.Ref.take r
  ST.Ref.put r (← f a)

/-- Has `r` hold `f` of what it holds, taken out meanwhile so that `f` can change it in place. -/
@[implemented_by modifyRefImpl, inline] private def modifyRef {α : Type} (r : IO.Ref α) (f : α → BaseIO α) : BaseIO Unit := do
  r.set (← f (← r.get))

/-- `t` mounted in a template's hole, its type hidden: the one way anything that can be mounted becomes
`Live`. -/
@[inline] def Live.of {τ ρ σ μ : Type} [Mount τ ρ σ μ] (t : τ) (place : NodeId) (tag : UInt32) (s : σ) : BaseIO (Live σ μ) := do
  let ref ← IO.mkRef (← Mount.mount t s place 0 tag)
  return { update := fun s => modifyRef ref (Mount.update t · s)
           dispatch := fun slot ev => do Mount.dispatch t (← ref.get) slot ev
           dispose := fun detach => do Mount.dispose t (← ref.get) detach }

/-- `make`, run when first needed and kept. -/
private def once {α : Type} (make : BaseIO α) : BaseIO (BaseIO α) := do
  let made ← IO.mkRef none
  return do
    match ← made.get with
    | some a => pure a
    | none => do let a ← make; made.set (some a); pure a

/-- `d` mounted in a template's hole. (Specialised on the instance alone, as `d` is made once.) -/
def hole {σ μ τ ρ : Type} [Mount τ ρ σ μ] (d : Spec σ μ τ) : Spec σ μ (Erased σ μ) := show BaseIO _ from do
  let get ← once d
  return fun place tag s => do Live.of (← get) place tag s

instance {σ μ : Type} : Mount (Erased σ μ) (Live σ μ) σ μ where
  mount e s place _ tag := e place tag s
  update _ l s := do l.update s; return l
  dispatch _ l := l.dispatch
  dispose _ l := l.dispose

/-- The template of `v ()`, its instances left alone while `eq` finds the state unchanged (`<Mount view>`). -/
def Tpl.lazy {σ μ : Type} (v : Unit → View σ μ) (eq : Option (σ → σ → Bool) := none) : Spec σ μ (Tpl σ μ) :=
  compile (v ()) eq

/-! ## Composing: a view of part of the state, sending wrapped messages -/

private def mapHole {σ τ μ ν : Type} (f : τ → σ) (g : μ → ν) (hole : Spec σ μ (Erased σ μ)) : Spec τ ν (Erased τ ν) :=
  show BaseIO _ from do
  let mk ← show BaseIO _ from hole
  return fun anchor tag s => do
    let l ← mk anchor tag (f s)
    return { update := (l.update <| f ·), dispatch := fun k ev => return (← l.dispatch k ev).map g,
             dispose := l.dispose }

def View.map {σ τ μ ν : Type} (f : τ → σ) (g : μ → ν) (v : View σ μ) : View τ ν :=
  { v with mount := fun s => v.mount (f s)
           patch := fun o n base => v.patch (f o) (f n) base
           handlers := v.handlers.map fun h s ev => (h (f s) ev).map g
           lists := v.lists.map fun (k, p) => (k, mapHole f g p) }

/-- What `key s` picks: arm `pick key` of `arms` (none past the end), mounted afresh whenever the key changes
and updated while it stays. `<Show>` and `<Match>` pick by an arm's index (`pick` is `id`), `key={k}` on a
`<Mount>` by `k`, its one arm. -/
structure Switch (σ κ τ : Type) where
  key  : σ → κ
  pick : κ → Nat
  arms : Array τ

/-- A mounted switch: the key it showed, the arm that picked, what that mounted, and where. -/
structure Shown (κ ρ : Type) where
  key   : κ
  arm   : Nat
  inst  : Option ρ
  place : NodeId
  tag   : UInt32

-- Out of line, one copy for each type of arm: what a switch does is not worth a copy where each is used
namespace Switch
variable {σ μ κ τ ρ : Type} [BEq κ] [Mount τ ρ σ μ]

@[noinline] private def mountArm (w : Switch σ κ τ) (key : κ) (s : σ) (place : NodeId) (tag : UInt32) : BaseIO (Shown κ ρ) := do
  let arm := w.pick key
  return { key, arm, place, tag, inst := ← w.arms[arm]?.mapM fun t => Mount.mount t s place 0 tag }

/-- An arm is updated while the key stays, and replaced when it changes. -/
private def update (w : Switch σ κ τ) (sh : Shown κ ρ) (s : σ) : BaseIO (Shown κ ρ) := do
  let key := w.key s
  match sh.inst, w.arms[sh.arm]? with
  | some i, some t => if key == sh.key then return { sh with inst := some (← Mount.update t i s) } else Mount.dispose t i true
  | _, _ => if key == sh.key then return sh
  w.mountArm key s sh.place sh.tag

@[noinline] private def dispatch (w : Switch σ κ τ) (sh : Shown κ ρ) (slot : UInt32) (ev : Ev) : BaseIO (Option μ) := do
  match sh.inst, w.arms[sh.arm]? with | some i, some t => Mount.dispatch t i slot ev | _, _ => pure none

@[noinline] private def dispose (w : Switch σ κ τ) (sh : Shown κ ρ) (detach : Bool) : BaseIO Unit := do
  if let (some i, some t) := (sh.inst, w.arms[sh.arm]?) then Mount.dispose t i detach

end Switch

instance {σ μ κ τ ρ : Type} [BEq κ] [Mount τ ρ σ μ] : Mount (Switch σ κ τ) (Shown κ ρ) σ μ :=
  ⟨fun w s place _ tag => w.mountArm (w.key s) s place tag, Switch.update, Switch.dispatch, Switch.dispose⟩

/-- The arms are made when the switch is first mounted, so one can mount what it is in (a tree). -/
def switch {σ μ κ τ : Type} (key : σ → κ) (pick : κ → Nat) (arms : Array (Spec σ μ τ)) : Spec σ μ (Switch σ κ τ) :=
  show BaseIO _ from return { key, pick, arms := ← arms.mapM (show BaseIO τ from ·) }

/-- `body` while `cond` holds. -/
def showing {σ μ τ : Type} (cond : σ → Bool) (body : Spec σ μ τ) : Spec σ μ (Switch σ Nat τ) :=
  switch (fun s => if cond s then 0 else 1) id #[body]

/-! ## Lists

A list has little code of its own: the loops that run over its rows on every change, compiled for its rows and
its keys (`Runs`). The rest (which rows go, come and move, and the numbers behind that) is one copy for every
list an app has, reaching the rows through their `Mount`. -/

/-! ### The numbers of a change

Which rows keep which items, and which of those stay where they are, worked out on hashes and positions.
(Written as loops over machine words: a `for` over these would box each one.) -/

/-- `out` filled up to `n` entries with `v`. -/
private partial def fill (n v : UInt32) (out : UInt32Array) : UInt32Array :=
  if out.size < n then fill n v (out.push v) else out

private partial def allInvalid (src : @& UInt32Array) (i : UInt32 := 0) : Bool :=
  i ≥ src.size || (src.uget i == INVALID_ID && allInvalid src (i + 1))

/-- The first free slot of `tab` from `p` on. `tab` is open addressing over hashes: an entry is a position + 1,
or INVALID_ID once taken. -/
private partial def free (tab : @& UInt32Array) (mask p : UInt32) : UInt32 :=
  if tab.uget p == 0 then p else free tab mask ((p + 1) &&& mask)

/-- Enters the positions `i..` of `old` in `tab`, each by its hash. -/
private partial def enter (old : @& UInt32Array) (mask i : UInt32) (tab : UInt32Array) : UInt32Array :=
  if i < old.size then enter old mask (i + 1) (tab.uset (free tab mask (old.uget i &&& mask)) (i + 1)) else tab

/-- The slot from `p` on of an entry not yet taken that is `same` as `i`, which hashes to `h`; or else the free
slot after them. -/
private partial def find (old tab : @& UInt32Array) (same : Nat → Nat → Bool) (mask h : UInt32) (i : Nat) (p : UInt32) : UInt32 :=
  let v := tab.uget p
  if v == 0 || (v != INVALID_ID && old.uget (v - 1) == h && same (v - 1).toNat i) then p
  else find old tab same mask h i ((p + 1) &&& mask)

/-- Gives each of `new[i..]` the entry of `tab` that is `same` as it, taking it. -/
private partial def pair (old new : @& UInt32Array) (same : Nat → Nat → Bool) (mask i : UInt32) (tab src : UInt32Array) : UInt32Array :=
  if i < new.size then
    let p := find old tab same mask (new.uget i) i.toNat (new.uget i &&& mask)
    let v := tab.uget p
    if v == 0 then pair old new same mask (i + 1) tab (src.push INVALID_ID)
    else pair old new same mask (i + 1) (tab.uset p INVALID_ID) (src.push (v - 1))
  else src

private partial def tableSize (n : UInt32) (cap : UInt32 := 8) : UInt32 := if cap < 2 * n then tableSize n (cap * 2) else cap

/-- For each position in `new`, a position in `old` that is `same` as it and that no earlier one took, or none.
`old` and `new` are hashes, equal where `same` holds. -/
private def matchHashes (old new : @& UInt32Array) (same : Nat → Nat → Bool) : UInt32Array :=
  let cap := tableSize old.size
  pair old new same (cap - 1) 0 (enter old (cap - 1) 0 (fill cap 0 (.mkEmpty cap))) (.mkEmpty new.size)

/-- Marks in `out` the positions that `src[i..]` names. -/
private partial def named (src : @& UInt32Array) (i : UInt32) (out : UInt32Array) : UInt32Array :=
  if i < src.size then named src (i + 1) (if src.uget i == INVALID_ID then out else out.uset (src.uget i) 1) else out

/-- The first of `tails[lo, hi)` whose entry of `src` is not below `v`. -/
private partial def lower (src tails : @& UInt32Array) (v lo hi : UInt32) : UInt32 :=
  if lo < hi then
    let mid := (lo + hi) / 2
    if src.uget (tails.uget mid) < v then lower src tails v (mid + 1) hi else lower src tails v lo mid
  else lo

/-- Over `src[i..]`: `tails[k]` is the position that ends the lowest increasing run of length `k + 1`, and `prev`
has for each position the one before it in its run. -/
private partial def runs (src : @& UInt32Array) (i : UInt32) (tails prev : UInt32Array) : UInt32Array × UInt32Array :=
  if i < src.size then
    let v := src.uget i
    if v == INVALID_ID then runs src (i + 1) tails (prev.push INVALID_ID) else
    let k := lower src tails v 0 tails.size
    let prev := prev.push (if k > 0 then tails.uget (k - 1) else INVALID_ID)
    runs src (i + 1) (if k == tails.size then tails.push i else tails.uset k i) prev
  else (tails, prev)

/-- Marks in `keep` the run that ends at `j`. -/
private partial def mark (prev : @& UInt32Array) (j : UInt32) (keep : UInt32Array) : UInt32Array :=
  if j == INVALID_ID then keep else mark prev (prev.uget j) (keep.uset j 1)

/-- Which positions hold a longest increasing run of old positions: those rows stay put. -/
private def lis (src : @& UInt32Array) : UInt32Array :=
  let (tails, prev) := runs src 0 (.mkEmpty src.size) (.mkEmpty src.size)
  mark prev (if tails.size == 0 then INVALID_ID else tails.uget (tails.size - 1)) (fill src.size 0 (.mkEmpty src.size))

/-! ### A list's own loops -/

/-- The loops over a list's rows that run on every change, compiled for its rows and keys (`keyed` makes them,
from the functions below). They take the row and what the rows read from outside (`ω`) as they are when run. -/
structure Runs (ω α ρ τ : Type) where
  /-- Shows `items[i + k]` in `rows[o + k]` (`i - k`, `o - k` when `back`) in place while their keys match, for
  up to `n`; returns how many matched. A row is updated only when its item or its part changed; `still`: what
  the rows read from outside did not change, so only its item can have. -/
  shown   : τ → ω → (still : Bool) → (rows : Array ρ) → (items : Array α) → (o i : Nat) → (back : Bool) → (n : Nat) →
    BaseIO (Array ρ × Nat)
  /-- Mounts `items[lo, hi)` back to front before `before`, item `i` with slot `slot + i - lo`; the rows come
  out back to front. -/
  mounted : τ → ω → (items : Array α) → (lo hi : Nat) → (before : NodeId) → (slot tag : UInt32) → BaseIO (Array ρ)
  /-- Takes down `rows[lo, hi)`; `detach` removes each one's nodes from the DOM. -/
  gone    : τ → (rows : Array ρ) → (lo hi : Nat) → (detach : Bool) → BaseIO Unit
  /-- For each of `items[a, a + nl)`, the position from `a` of the row among `rows[a, a + ol)` with its key (each
  row once), or none. -/
  paired  : (rows : Array ρ) → (items : Array α) → (a ol nl : Nat) → UInt32Array

section
variable {α δ μ κ τ ρ : Type} [BEq κ] [Hashable κ] [PropsEq α] [PropsEq δ] [Mount τ ρ (α × δ) μ] [Rooted ρ (α × δ)]

/-- Whether a row last showed item `x` with its part (`part x`): each the same object, or equal where it has
`==` (as a number does). `still`: what rows read from outside is unchanged, so its part is. Borrows, so the check
costs no reference counting. -/
@[specialize] private def unchanged (part : α → δ) (still : Bool) (last : @& (α × δ)) (x : @& α) : Bool :=
  PropsEq.eq last.1 x && (still || PropsEq.eq last.2 (part x))

/-- How `rows[o]` stands to item `x`: 0 it has another key, 1 the same key but it changed, 2 it is unchanged. Out
of line and borrowing the rows: a row that is only looked at is not taken out of the array, which would count
references on it and on what it holds. -/
@[specialize] private def look (key : α → κ) (part : α → δ) (still : Bool) (rows : @& Array ρ) (o : Nat)
    (h : o < rows.size) (x : @& α) : UInt8 :=
  let last := Rooted.last rows[o]
  if key last.1 != key x then 0 else if unchanged part still last x then 2 else 1

@[specialize] private partial def showWhile (t : τ) (key : α → κ) (part : α → δ) (still : Bool) (rows : Array ρ)
    (items : @& Array α) (o i : Nat) (back : Bool) (n : Nat) (acc : Nat := 0) : BaseIO (Array ρ × Nat) := do
  if h : acc < n ∧ o < rows.size ∧ i < items.size then
    let x := items[i]
    let seen := look key part still rows o h.2.1 x
    if seen == 0 then return (rows, acc)
    let rows ← if seen == 2 then pure rows else rows.modifyM o (Mount.update t · (x, part x))
    if back then showWhile t key part still rows items (o - 1) (i - 1) back n (acc + 1)
    else showWhile t key part still rows items (o + 1) (i + 1) back n (acc + 1)
  else return (rows, acc)

@[specialize] private partial def mountRun (t : τ) (part : α → δ) (items : @& Array α) (lo hi : Nat)
    (before : NodeId) (slot tag : UInt32) (out : Array ρ) : BaseIO (Array ρ) := do
  if h : lo < hi ∧ hi - 1 < items.size then
    let x := items[hi - 1]
    let r ← Mount.mount t (x, part x) before (slot + (hi - 1 - lo).toUInt32) tag
    mountRun t part items lo (hi - 1) ((Rooted.first r).like before) slot tag (out.push r)
  else return out

@[specialize] private partial def disposeRun (t : τ) (old : @& Array ρ) (lo hi : Nat) (detach : Bool) : BaseIO Unit := do
  if h : lo < hi ∧ lo < old.size then Mount.dispose t old[lo] detach; disposeRun t old (lo + 1) hi detach

/-- The hashes of the keys (`f`) of `xs[lo, hi)`. -/
@[specialize] private partial def hashes {β : Type} (f : β → κ) (xs : @& Array β) (lo hi : Nat) (out : UInt32Array) : UInt32Array :=
  if h : lo < hi ∧ lo < xs.size then hashes f xs (lo + 1) hi (out.push (hash (f xs[lo])).toUInt32) else out

@[specialize] private def pairKeys (key : α → κ) (rows : @& Array ρ) (items : @& Array α) (a ol nl : Nat) : UInt32Array :=
  matchHashes (hashes (fun r => key (Rooted.last r).1) rows a (a + ol) (.mkEmpty ol.toUInt32))
    (hashes key items a (a + nl) (.mkEmpty nl.toUInt32))
    fun j i => match rows[a + j]?, items[a + i]? with
      | some r, some x => key (Rooted.last r).1 == key x
      | _, _ => false

end

/-! ### Rows that come, go and move -/

/-- Moves what is mounted from `node` on before `before`. -/
private def move (node before : NodeId) : BaseIO Unit := do op 4; u32 node.raw; u32 before.raw

/-- `rows` without `rows[lo, hi)`, shifting the rest down in place. -/
@[extern "shief_array_erase_range"] private opaque eraseRange {β : Type} (rows : Array β) (lo hi : UInt32) : Array β

/-- `rows` with `mid`, which is back to front, in place of `rows[a, a + ol)`. -/
private def splice {β : Type} (rows : Array β) (a ol : Nat) (mid : Array β) : Array β :=
  -- At the end (appending is the common case) the rows are pushed in place
  if a + ol ≥ rows.size then rows.shrink a ++ mid.reverse
  else rows.extract 0 a ++ mid.reverse ++ rows.extract (a + ol) rows.size

section
variable {ω α δ μ τ ρ : Type} [PropsEq α] [PropsEq δ] [Mount τ ρ (α × δ) μ] [Rooted ρ (α × δ)]

/-- Takes down `old` while in the page, then clears its rows' DOM nodes in one op. -/
@[nospecialize] private def clearRun (runs : Runs ω α ρ τ) (t : τ) (old : Array ρ) (anchor : NodeId) : BaseIO Unit := do
  let first := old[0]?.map Rooted.first
  runs.gone t old 0 old.size false
  if let some first := first then op 8; u32 first.raw; u32 anchor.raw

/-- `rows` without `rows[a, a + ol)`, taken down; with one op when they are all the rows. -/
@[nospecialize] private def removeRun (runs : Runs ω α ρ τ) (t : τ) (rows : Array ρ) (a ol : Nat) (anchor : NodeId) : BaseIO (Array ρ) := do
  if ol == rows.size then
    clearRun runs t rows anchor
    return #[]
  runs.gone t rows a (a + ol) true
  return eraseRange rows a.toUInt32 (a + ol).toUInt32

/-- Takes down the rows from `old[a + k]` on that `taken` does not mark. -/
@[nospecialize] private partial def dropRest (t : τ) (old : @& Array ρ) (a : Nat) (taken : @& UInt32Array) (k : UInt32) : BaseIO Unit := do
  if k < taken.size then
    if taken.uget k == 0 then
      if let some r := old[a + k.toNat]? then Mount.dispose t r true
    dropRest t old a taken (k + 1)

/-- Places `items[a, a + p)` back to front before `before`: each in the row `src` gives it, moved unless `keep`
marks it, or in a new one. The rows come out back to front. -/
@[nospecialize] private partial def place (t : τ) (part : α → δ) (still : Bool) (tag : UInt32) (src keep : @& UInt32Array)
    (old : @& Array ρ) (items : @& Array α) (a : Nat) (p : UInt32) (before : NodeId) (slot : UInt32) (out : Array ρ)
    : BaseIO (Array ρ × UInt32) := do
  if p == 0 then return (out, slot)
  let p := p - 1
  let some x := items[a + p.toNat]? | return (out, slot)
  match old[a + (src.uget p).toNat]? with
  | some r =>
    let r ← if unchanged part still (Rooted.last r) x then pure r else Mount.update t r (x, part x)
    if keep.uget p == 0 then move (Rooted.first r) before
    place t part still tag src keep old items a p ((Rooted.first r).like before) slot (out.push r)
  | none =>
    let r ← Mount.mount t (x, part x) before slot tag
    place t part still tag src keep old items a p ((Rooted.first r).like before) (slot + 1) (out.push r)

/-- The general case: `items[a, a + nl)` take the rows of `old[a, a + ol)` that `src` pairs them with. Takes
down the rows left over and places the others back to front, moving only those off a longest increasing run. -/
@[nospecialize] private def placeMiddle (t : τ) (part : α → δ) (still : Bool) (tag : UInt32) (src : UInt32Array)
    (old : Array ρ) (items : @& Array α) (a ol nl : Nat) (before : NodeId) (slot : UInt32)
    : BaseIO (Array ρ × UInt32) := do
  dropRest t old a (named src 0 (fill ol.toUInt32 0 (.mkEmpty ol.toUInt32))) 0
  let (out, slot) ← place t part still tag src (lis src) old items a nl.toUInt32 before slot (.mkEmpty nl)
  return (splice old a ol out, slot)

end

/-- A list: `items s` shown by `row`, an item `x` with `part (outer s) x`, the part of what its rows read from
outside (`outer s`) that its row sees (such as whether it is selected). Rows are matched to items by key, which
its loops (`runs`) know; a row is updated only when its item or its part changed (`PropsEq`), and the list does
nothing while its items are the same array and what its rows read from outside is unchanged. -/
structure Each (σ ω α δ τ ρ : Type) where
  items : σ → Array α
  outer : σ → ω
  part  : ω → α → δ
  row   : BaseIO τ
  runs  : Runs ω α ρ τ

/-- A mounted list: its row, where it is, the state, items and outer values it last showed, its rows and the
slot of the next one mounted. -/
structure Rows (σ ω α ρ τ : Type) where
  row   : τ
  place : NodeId
  tag   : UInt32
  last  : σ
  seen  : Array α
  outer : ω
  rows  : Array ρ
  next  : UInt32

/-- `st` having shown `s`, which changes nothing it shows. Out of line: the list's own code only calls it. -/
@[noinline] private def Rows.saw {σ ω α ρ τ : Type} (st : Rows σ ω α ρ τ) (s : σ) : Rows σ ω α ρ τ := { st with last := s }

/-- Has the list `st` show `items` and `v`, which are `l.items s` and `l.outer s` (`still`: `v` is unchanged). Rows
that keep their place at either end are shown where they are; the rest are mounted or removed, or, when some go
and some come, matched by key. -/
@[nospecialize] private def Rows.update {σ ω α δ μ τ ρ : Type} [PropsEq α] [PropsEq δ] [Mount τ ρ (α × δ) μ]
    [Rooted ρ (α × δ)] (l : Each σ ω α δ τ ρ) (st : Rows σ ω α ρ τ) (s : σ) (items : Array α) (v : ω) (still : Bool) :
    BaseIO (Rows σ ω α ρ τ) := do
  let ⟨t, anchor, tag, _, _, _, old, next⟩ := st
  let runs := l.runs
  let done (rows : Array ρ) (next : UInt32) : Rows σ ω α ρ τ :=
    { row := t, place := anchor, tag, last := s, seen := items, outer := v, rows, next }
  let n := items.size
  let m := old.size
  -- From the front, then from the back; most changes end here, with every row shown in place
  let ends := min n m
  let (rows, a) ← if ends == 0 then pure (old, 0) else runs.shown t v still old items 0 0 false ends
  if a == n && a == m then return done rows next
  let (rows, e) ← if a == ends then pure (rows, 0) else runs.shown t v still rows items (m - 1) (n - 1) true (ends - a)
  let (ol, nl) := (m - e - a, n - e - a)
  let before := if e > 0 then (rows[m - e]?.map (Rooted.first · |>.like anchor)).getD anchor else anchor
  if ol == 0 then
    return done (splice rows a 0 (← runs.mounted t v items a (a + nl) before next tag)) (next + nl.toUInt32)
  -- Everything goes: one op takes the rows' nodes out.
  if nl == 0 then return done (← removeRun runs t rows a ol anchor) (if n == 0 then 0 else next)
  -- Two ends that swapped are swapped back.
  let z := a + ol - 1
  let mut rows := rows
  if ol == nl && ol ≥ 2 then
    let (rs, k) ← runs.shown t v still (rows.swapIfInBounds a z) items a a false ol
    if k == ol then
      if let (some ra, some rz) := (rs[a]?, rs[z]?) then
        move (Rooted.first ra) (Rooted.first rz)
        move (Rooted.first rz) before
      return done rs next
    rows := rs.swapIfInBounds a z
  -- Some go and some come, or they moved: paired by key
  let src := runs.paired rows items a ol nl
  -- Nothing kept and nothing around: one op clears the old rows.
  if ol == m && allInvalid src then
    clearRun runs t rows before
    return done (← runs.mounted t v items 0 n before next tag).reverse (next + n.toUInt32)
  let (placed, next) ← placeMiddle t (l.part v) still tag src rows items a ol nl before next
  return done placed next

/-- The row with slot `slot`, when it is not where the first row's slot puts it: rows after any that went or
came keep their distance to the last, so it is likely this far from the last; failing that, looked for from the
first. -/
@[nospecialize] private def findSlot {ρ σ : Type} [Rooted ρ σ] (rows : @& Array ρ) (slot : UInt32) : Option ρ :=
  let n := rows.size.toUInt32
  match rows[(n - 1 - (rows.back?.map Rooted.slot |>.getD 0) + slot).toNat]?.filter (Rooted.slot · == slot) with
  | some r => some r
  | none => rows.find? (Rooted.slot · == slot)

/-- What a list does for every one of its rows, or whenever its state changes, is compiled here, for the list
(so it calls its loops as they are, not through `l.runs`); the rest is `Rows.update`. -/
instance {σ ω α δ τ ρ μ : Type} [PropsEq ω] [PropsEq α] [PropsEq δ] [Mount τ ρ (α × δ) μ] [Rooted ρ (α × δ)] :
    Mount (Each σ ω α δ τ ρ) (Rows σ ω α ρ τ) σ μ where
  mount l s place _ tag := do
    let row ← l.row
    let (xs, v) := (l.items s, l.outer s)
    let rows ← mountRun row (l.part v) xs 0 xs.size place 0 tag #[]
    return { row, place, tag, last := s, seen := xs, outer := v, rows := rows.reverse, next := xs.size.toUInt32 }
  update l st s :=
    if same st.last s then pure st else
    let (xs, v) := (l.items s, l.outer s)
    let still := PropsEq.eq st.outer v
    if still && same st.seen xs then pure (Rows.saw st s) else Rows.update l st s xs v still
  dispatch _ st slot ev := do
    let rows := st.rows
    -- Rows mounted together have consecutive slots, so the row is likely this far from the first
    let i := match rows[0]? with | some r => (slot - Rooted.slot r).toNat | none => 0
    let r := match rows[i]? with
      | some r => if Rooted.slot r == slot then some r else findSlot rows slot
      | none => findSlot rows slot
    match r with
    | some r => Mount.dispatch st.row r slot ev
    | none => return none
  dispose l st detach :=
    if detach && st.rows.size > 0 then clearRun l.runs st.row st.rows st.place
    else disposeRun st.row st.rows 0 st.rows.size false

/-- A list of `row`s in a template's hole; see `Each`. Its row is made when the list is first mounted, so a
row can mount the view the list is in (a tree). Without keys (`key` gives `()`), row `i` shows item `i` and
rows never move. -/
@[specialize items key outer part] def keyed {σ μ ω α δ κ τ ρ : Type} [BEq κ] [Hashable κ] [PropsEq ω] [PropsEq α]
    [PropsEq δ] [Mount τ ρ (α × δ) μ] [Rooted ρ (α × δ)] (items : σ → Array α) (key : α → κ) (outer : σ → ω)
    (part : ω → α → δ) (row : Spec (α × δ) μ τ) : Spec σ μ (Erased σ μ) := show BaseIO _ from do
  let l : Each σ ω α δ τ ρ := { items, outer, part, row := ← once row, runs := {
    shown := fun t v still rows xs o i back n => showWhile t key (part v) still rows xs o i back n
    mounted := fun t v xs lo hi before slot tag => mountRun t (part v) xs lo hi before slot tag #[]
    gone := fun t rows lo hi detach => disposeRun t rows lo hi detach
    paired := fun rows xs a ol nl => pairKeys key rows xs a ol nl } }
  return fun place tag s => Live.of l place tag s

/-! ## Running -/

/-- A call to the host function `fn` (one of the host's `fns`) with arguments `args`. What it reports back
arrives as an event on the instance that made it, the values in its `Ev.detail`, and becomes a message
through `reply`. Without a `key` it is made once and reports at most once; with one it runs while `on`
keeps listing that key, made when the key appears and cancelled when it goes, and reports any number of
times. -/
structure Call (μ : Type) where
  fn    : String
  args  : Array Arg := #[]
  reply : Option (Ev → Option μ) := none
  key   : String := ""

/-- `c` kept running under `key`: a new key restarts it. -/
def Call.as {μ : Type} (c : Call μ) (key : String) : Call μ := { c with key }

/-- The next id, for a host call or a context: a `Nat`, which costs nothing to keep or pass (a `UInt32` held in
a structure or passed to a closure is a heap object on wasm32). -/
initialize nextCall : IO.Ref Nat ← IO.mkRef 1

/-- What is offered to whatever is being mounted or updated, innermost last: an id (`nextCall`) for what is
offered, and an action by which the one offering it hands it over (how is between the two). -/
abbrev Env := Array (Nat × BaseIO Unit)

initialize ambient : IO.Ref Env ← IO.mkRef #[]

/-- The calls a machine has out: those without a key that wait for their one reply, the newest first (replies
come mostly in the order the calls were made, so from the end), and those running under a key. -/
structure Out (ν : Type) where
  once : Array (Nat × (Ev → Option ν)) := #[]
  kept : Array (Nat × Call ν) := #[]

/-- What runs beside a mounted machine's view at a point of its life. Its hooks run in the order they were added:
- `pull`, for something it follows: `f` before a step that came from outside it (what its parent gives changed,
  or it was woken) takes what it sees to what it sees with that taken in, and `stop` runs as it goes (it lets go
  of whatever it holds there, such as how to wake the machine);
- `around`, before its nodes are patched for a step (given what it is about to show), and after;
- `calls`, its host calls, kept in `out`: `settle` makes them as it is mounted, after each step and as it goes
  (given the step's message, if any, what it saw before, `none` as it is mounted, and what it sees now, `none` as
  it goes), and `answer` makes a reply to one of them a message. The machine's first node and a call's id are
  passed as `Nat`s, which a closure takes without an allocation. (Both come from `on!`, so that an app that makes
  no calls has no code for them.) -/
inductive Hook (χ ν : Type) where
  | pull (f : χ → BaseIO χ) (stop : BaseIO Unit)
  | around (before : χ → BaseIO Unit) (after : BaseIO Unit)
  | calls (out : IO.Ref (Out ν)) (settle : IO.Ref (Out ν) → Nat → Option ν → Option χ → Option χ → BaseIO Unit)
    (answer : IO.Ref (Out ν) → Nat → Ev → BaseIO (Option ν))

/-- What a machine runs beside its view (`on!`, and a context's `read`, `take` and `provide` in
`Shief/Context.lean`), joined with `++`: each is started as the machine is mounted, given what is offered above
it and how to wake it (it runs its `pull` hooks and is shown again if what it sees changed); it takes what the
machine sees to what it sees with that, and adds its hooks. Whatever keeps the waker drops it in `stop`, so as
not to keep the machine. -/
abbrev Wire (χ ν : Type) := Array (Env → BaseIO Unit → χ × Array (Hook χ ν) → BaseIO (χ × Array (Hook χ ν)))

/-! ### Host calls -/

/-- A host reply's tag: the call's id with this bit set. -/
def REPLY : UInt32 := 0x8000_0000

/-- Makes the call for the instance at `base`, and gives its id: the host sends what it reports to that node, so
a reply takes an event's route (flags: 1 it reports at most once, 2 its reports are read). -/
@[noinline] private def call {ν : Type} (base : Nat) (c : Call ν) (flags : UInt32) : BaseIO Nat := do
  let id ← nextCall.modifyGet fun n => (n, n + 1)
  op 9; u32 id.toUInt32; u32 base.toUInt32; u32 flags; str c.fn; Value.write c.args
  return id

/-- Cancels the calls `xs[i..]`. -/
private partial def cancel {α : Type} (xs : @& Array (Nat × α)) (i : Nat) : BaseIO Unit := do
  if let some (id, _) := xs[i]? then op 10; u32 id.toUInt32; cancel xs (i + 1)

/-- Makes the calls without a key, cancels the running ones whose key `calls` no longer lists and starts
those it lists that are not running. As the instance goes (`gone`), every call still out is cancelled,
and what the last calls report is not heard: no one is left to hear it. -/
@[noinline] def settle {ν : Type} (out : IO.Ref (Out ν)) (base : Nat) (calls : Array (Call ν)) (gone : Bool) :
    BaseIO Unit := do
  -- Nothing to make, and nothing out that this could cancel
  if calls.isEmpty then
    let o ← out.get
    if o.kept.isEmpty && (!gone || o.once.isEmpty) then return
  modifyRef out fun o => do
    let mut once := #[]
    for c in calls do
      if c.key.isEmpty then
        match c.reply, gone with
        | some r, false => once := once.push (← call base c 3, r)
        | _, _ => discard <| call base c 1
    if gone then
      cancel o.once 0
      cancel o.kept 0
      return {}
    let mut kept ← o.kept.filterM fun (id, k) => do
      if calls.any (·.key == k.key) then return true
      op 10; u32 id.toUInt32
      return false
    for c in calls do
      unless c.key.isEmpty || kept.any (·.2.key == c.key) do
        kept := kept.push (← call base c (if c.reply.isSome then 2 else 0), c)
    return { once := if once.isEmpty then o.once else once.reverse ++ o.once, kept }

/-- Where in `xs[0, i)` the call `id` is, looked for from the end. -/
private partial def indexOf {α : Type} (xs : @& Array (Nat × α)) (id : Nat) : Nat → Option Nat
  | 0 => none
  | i + 1 => match xs[i]? with | some (j, _) => if j == id then some i else indexOf xs id i | none => none

/-- What the reply to call `id` in `out` says, if it is still out: one without a key is no longer out. -/
@[noinline] def answer {ν : Type} (out : IO.Ref (Out ν)) (id : Nat) (ev : Ev) : BaseIO (Option ν) := do
  let o ← out.get
  if let some i := indexOf o.once id o.once.size then
    let r := o.once[i]?
    out.modify fun o => { o with once := (o.once.swapIfInBounds i (o.once.size - 1)).pop }
    return match r with | some (_, r) => r ev | none => none
  match indexOf o.kept id o.kept.size >>= (o.kept[·]?) with
  | some (_, c) => return match c.reply with | some r => r ev | none => none
  | none => return none

/-- The hook that makes the calls `settle` works out. -/
@[noinline] def On.callsAt {χ ν : Type}
    (settle : IO.Ref (Out ν) → Nat → Option ν → Option χ → Option χ → BaseIO Unit) (_ : Env) (_ : BaseIO Unit)
    (xh : χ × Array (Hook χ ν)) : BaseIO (χ × Array (Hook χ ν)) := do
  return (xh.1, xh.2.push (.calls (← IO.mkRef {}) settle answer))

/-- The host calls `f` says each step makes and keeps running, given the message that caused it (if any),
what was seen before (`none` as it is mounted) and what is seen now (`none` as it goes). Written with `on!`;
inlined there, so that `f` is inlined into the one closure that settles every instance's calls. -/
@[inline] def On.calls {χ ν : Type} (f : Option ν → Option χ → Option χ → Array (Call ν)) : Wire χ ν :=
  #[On.callsAt fun out base m o n => settle out base (f m o n) n.isNone]

/-! What else `on!` (`Shief/On.lean`) is made of. -/
namespace On
variable {χ α μ : Type}

/-- `f` differs between what was seen before and now. -/
@[inline] def changed [BEq α] (o n : Option χ) (f : χ → α) : Bool :=
  match o, n with
  | some o, some n => f o != f n
  | _, _ => false

/-- `f` holds now and did not before. -/
@[inline] def rose (o n : Option χ) (f : χ → Bool) : Bool :=
  match o, n with
  | some o, some n => !f o && f n
  | _, _ => false

/-- `acc` with `calls` after it. -/
@[noinline] def append (acc calls : Array (Call μ)) : Array (Call μ) := if acc.isEmpty then calls else acc ++ calls

/-- `c` kept under `tag`, unless it has its own key: how a `while` arm keeps its calls. -/
@[noinline] def auto (tag : String) (c : Call μ) : Call μ := if c.key.isEmpty then { c with key := tag } else c

/-- `calls`, each kept under `tag` and its position unless it has its own key. -/
def autoAll (tag : String) (calls : Array (Call μ)) : Array (Call μ) :=
  calls.mapIdx fun i c => auto (tag.push (Char.ofNat (48 + i))) c

end On

/-! ### Components -/

/-- A component: a view with state of its own, kept where it is mounted (`<Mount component={c}/>`), so a
row's component keeps its state as the row moves and loses it when the row goes. `π` is what the parent
gives it and `σ` its own state: its view sees both, and `update` works out the next state from them. Its
messages `ν` stay with it; `emit` says what one sends on to the parent, as a `μ`. A message it keeps to
itself updates only this instance. Its calls report back to it, and stop when it goes. -/
structure Component (π σ ν μ : Type) where
  init   : π → σ
  update : ν → π → σ → σ := fun _ _ s => s
  /-- What a message sends on to the parent, given the state before it. -/
  emit   : ν → π → σ → Option μ := fun _ _ _ => none
  view   : View (π × σ) ν
  /-- What it follows beside its view, joined with `++`: its host calls (`on!`), the contexts it reads into its
  state (`k.read`, `k.take`) and those it provides to everything in its view (`k.provide`). -/
  on     : Wire (π × σ) ν := #[]

instance {π σ ν μ : Type} [Inhabited σ] : Inhabited (Component π σ ν μ) :=
  ⟨{ init := fun _ => default, view := default }⟩

/-- What runs where a component or the app is mounted. `χ` is all its view sees: `init` makes it from what
the parent gives, `given` takes in a change to that (the same if that changes nothing), `update` a message.
-/
structure Machine (π χ ν μ : Type) where
  init    : π → χ
  given   : π → χ → χ := fun _ x => x
  update  : ν → χ → χ
  emit    : ν → χ → Option μ := fun _ _ => none
  view    : View χ ν
  /-- What it follows beside its view (`on!`, `k.read`, `k.take`, `k.provide`), joined with `++`. -/
  on      : Wire χ ν := #[]

/-- An app (`App.run`): the state it starts with, how a message changes it, its view, and what it runs beside
its view. -/
structure App (σ μ : Type) where
  init   : σ
  update : μ → σ → σ
  view   : View σ μ
  on     : Wire σ μ := #[]

/-- `c` given `props s` where the parent's state is `s`, what it emits wrapped by `msg`. -/
def Component.machine {ρ π σ ν μ μ' : Type} [PropsEq π] (c : Component π σ ν μ) (props : ρ → π) (msg : μ → μ') :
    Machine ρ (π × σ) ν μ' where
  view := c.view
  init s := let p := props s; (p, c.init p)
  given s x := let p := props s; if PropsEq.eq x.1 p then x else (p, x.2)
  update m x := let s := c.update m x.1 x.2; if same s x.2 then x else (x.1, s)
  emit m x := (c.emit m x.1 x.2).map msg
  on := c.on

/-- A machine with its template. -/
structure Comp (π χ ν μ : Type) where
  k : Machine π χ ν μ
  t : Tpl χ ν

/-- What a mounted machine keeps: its instance, its hooks, and what is offered to what it mounts (what is
offered above it and what it offers). -/
structure Cell (χ ν : Type) where
  inst  : Inst χ ν
  hooks : Array (Hook χ ν) := #[]
  env   : Env := #[]

/-- A mounted component: its first node and slot, the parent's state it last saw, and what it keeps, which its
calls and the contexts it reads change as well. -/
structure Running (π χ ν : Type) where
  base : NodeId
  slot : UInt32
  last : π
  cell : IO.Ref (Cell χ ν)

namespace Cell
variable {π χ ν μ : Type} (cell : IO.Ref (Cell χ ν))

/-- The instance now sees `new` instead of `old`, after message `m` if any: its hooks before its nodes are
patched, its nodes, and its hooks after, with what it offers in force. -/
@[noinline] private def step (t : Tpl χ ν) (m : Option ν) (old new : χ) : BaseIO Unit := do
  let st ← cell.get
  let hooks := st.hooks
  let base := st.inst.base.raw.toNat
  let outer ← ambient.swap st.env
  for h in hooks do if let .around before _ := h then before new
  -- Taken out of the cell meanwhile, so that it and its instance are changed in place
  modifyRef cell fun st => return { st with inst := ← st.inst.update t new }
  for h in hooks do
    match h with
    | .around _ after => after
    | .calls out settle _ => settle out base m (some old) (some new)
    | _ => pure ()
  ambient.set outer

/-- Takes in what the instance is given, if anything, and what its `pull` hooks take in. -/
@[noinline] private def refresh (k : Machine π χ ν μ) (t : Tpl χ ν) (p : Option π) : BaseIO Unit := do
  let st ← cell.get
  let old := st.inst.last
  let mut x := match p with | some p => k.given p old | none => old
  for h in st.hooks do if let .pull f _ := h then x ← f x
  if same x old then return
  step cell t none old x

/-- An event or a reply for this instance becomes its message: the instance is updated and patched on its
own, and only what it emits goes on up. -/
@[noinline] private def dispatch (k : Machine π χ ν μ) (t : Tpl χ ν) (ev : Ev) : BaseIO (Option μ) := do
  let st ← cell.get
  -- Past the end of the route the tag is the event's own: a handler here, or a reply to a call from here
  let tag ← In.levelTag
  let m ← if tag &&& REPLY == 0 then st.inst.dispatch t ev else st.hooks.findSomeM? fun | .calls out _ answer => answer out (tag ^^^ REPLY).toNat ev | _ => pure none
  let some msg := m | return none
  let old := st.inst.last
  step cell t m old (k.update msg old)
  return k.emit msg old

/-- Has the hooks see the instance go, then takes it down. -/
@[noinline] private def dispose (t : Tpl χ ν) (detach : Bool) : BaseIO Unit := do
  let st ← cell.get
  for h in st.hooks do
    match h with
    | .pull _ stop => stop
    | .calls out settle _ => settle out st.inst.base.raw.toNat none (some st.inst.last) none
    | _ => pure ()
  st.inst.dispose t detach

/-- Mounts the machine: its wires start, given what is offered above it and how to wake it, and what it sees
is what they make of it; what it mounts sees what they offer. -/
@[noinline] private def mount (k : Machine π χ ν μ) (t : Tpl χ ν) (p : π) (place : NodeId) (slot tag : UInt32) :
    BaseIO (Running π χ ν) := do
  let x := k.init p
  let cell ← IO.mkRef { inst := ⟨NodeId.none, slot, x, #[]⟩ : Cell χ ν }
  let outer ← ambient.get
  let (x, hooks) ← if k.on.isEmpty then pure (x, #[]) else
    let wake := refresh cell k t none
    k.on.foldlM (fun a w => w outer wake a) (x, .mkEmpty k.on.size)
  let env ← ambient.get
  let inst ← Inst.mount t x place slot tag
  cell.set { inst, hooks, env }
  ambient.set outer
  for h in hooks do if let .calls out settle _ := h then settle out inst.base.raw.toNat none none (some x)
  return { base := inst.base, slot, last := p, cell }

end Cell

instance {π χ ν μ : Type} : Mount (Comp π χ ν μ) (Running π χ ν) π μ where
  mount c := Cell.mount c.k c.t
  update c r p := do Cell.refresh r.cell c.k c.t (some p); return { r with last := p }
  dispatch c r _ ev := Cell.dispatch r.cell c.k c.t ev
  dispose c r := Cell.dispose r.cell c.t

instance {π χ ν : Type} : Rooted (Running π χ ν) π := ⟨Running.base, Running.slot, Running.last⟩

/-- `c ()` mounted with its own state (`<Mount component={c}/>`), given `props s` and what it emits wrapped by
`msg`. It is made when first mounted, so a component can contain itself (a tree). -/
def Component.mount {ρ π σ ν μ μ' : Type} [PropsEq π] (props : ρ → π) (msg : μ → μ') (c : Unit → Component π σ ν μ) :
    Spec ρ μ' (Comp ρ (π × σ) ν μ') :=
  show BaseIO _ from do let k := (c ()).machine props msg; return { k, t := ← compile k.view }

initialize onInit : IO.Ref (NodeId → BaseIO Unit) ← IO.mkRef fun _ => pure ()
initialize onEvent : IO.Ref (Ev → Bool → BaseIO Unit) ← IO.mkRef fun _ _ => pure ()

/-- Makes `app` the page's app, with the stylesheet `css` added to the page while it runs. Call it from an
`initialize`. -/
def App.run {σ μ : Type} (app : App σ μ) (css : String := "") : BaseIO Unit :=
  onInit.set fun root => do
    unless css.isEmpty do op 12; str css
    let k : Machine Unit σ μ Empty := { init := fun _ => app.init, update := app.update, view := app.view, on := app.on }
    let c : Comp Unit σ μ Empty := { k, t := ← compile app.view }
    let r ← Mount.mount c () ⟨root.raw ||| PARENT⟩ 0 0
    OpBuf.flush
    -- `more`: more replies follow at once, so the flush waits for them
    onEvent.set fun ev more => do
      -- The route starts at the app's own instance
      discard In.routeNext
      discard <| Mount.dispatch c r 0 ev
      unless more do OpBuf.flush

@[export shief_lean_init]
def leanInit (root : UInt32) : BaseIO Unit := do (← onInit.get) ⟨root⟩

@[export shief_lean_dispatch_event]
def leanDispatch (ev : Ev) (more : Bool) : BaseIO Unit := do (← onEvent.get) ev more

end Shief
