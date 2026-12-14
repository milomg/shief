import Lean
import Shief.Syntax
import Shief.Template
import Shief.App
import Shief.On
import Shief.Context

/-!
# `html!`: views laid out at compile time

`html! s => <div …>…</div>` is a `View σ μ` whose template (HTML, slots, events) is computed by the
macro, so nothing is laid out at start-up. Inside, `s` names the state; every `{e}` reads it.

A view, a row, a `<Show>` body or a `<Case>` arm is any run of nodes: one element, text, several siblings
(`<dt>…</dt><dd>…</dd>`) or nothing, with nothing put around them. One that is a single region
(`<Mount>`, `<For>`, `<Show>`, `<Match>`) is mounted where it stands, with no node of its own; only a
`<For>` row needs a first node, so a row that is a region other than a `<Mount>` without `key` starts with a
marker comment.

* `{e}` in child position is text; `class={e}` the class name; `prop:p={e}` a DOM property;
  `k={e}` an attribute; `on:ev={m}` sends `m` (`ev` names the event: `on:input={.draft ev.value}`).
* `<Show when={c}>…</Show>` mounts its children while `c` holds.
* `<Match on={e}><Case pat={p}>…</Case>…</Match>` mounts the first arm whose pattern matches `e`;
  its holes can use the names the pattern binds.
* `class:c={b}` turns class `c` on while `b` holds; `style:p={v}` sets style property `p`.
  `on:click.stop`, `.prevent` stop the event or its default action; on a key event, any other modifier
  names the only key that fires it (`on:keydown.enter`). Anything else is an error. A handler reads the
  event's data by name while it runs (`ev.value`, `ev.x`, `ev.files`, `ev.read "mine"`), paying only for
  what it reads.
* `use:d={e}` runs the host's directive `d` on the element with the value `e`: started once the element
  is in the page, updated when `e` changes, stopped when the element goes. It reports back by sending the
  element events, which `on:` handles (`use:measure={()} on:size={.sized ev.size}`).
* `<Mount view={v} state={e} msg={f}/>` mounts view `v` of the state `e` (by default the same state),
  its messages wrapped by `f`.
* `<Mount component={c} props={e} msg={f}/>` mounts a `Component`, which keeps state of its own there: it
  is given `e` (by default the same state), and what it emits is wrapped by `f`.
* `key={k}` on either mounts it again fresh whenever `k` changes.
* `<For each={xs} key={k} as=r>…</For>` is a keyed list of rows named `r` (without `key`, rows go by
  position and never move). A row sees only its item
  and the values it reads from outside: `{if r.id == s.selected then "danger" else ""}` is worked out
  per row by the list, and a row is updated only when its item or one of those values changed. Those values
  are made of the outer names the rows mention (`s.selected`, each dotted name whole), which the list reads
  as they change: while they are unchanged and the items are the same array, the list does nothing.
-/

namespace Shief.Macro
open Lean Template

/-- How a scope sees its state: `w x b` is `b` with the scope's names bound from the state `x`. -/
abbrev Wrap := Term → Term → MacroM Term

/-- `b` as a function of the scope's state. -/
def Wrap.fn (w : Wrap) (b : Term) : MacroM Term := do
  let st : Ident := ⟨(← `(st)).raw⟩
  `(fun $st => $(← w st b))

/-- A hole as syntax. `make` makes its term, given how its scope sees the state. -/
structure H where
  kind : Kind
  make : Wrap → MacroM Term
  /-- For a bind, how the host applies it, and the value it shows. -/
  sink : MacroM Term := `(Shief.Sink.text)
  body : Term := ⟨.missing⟩
  /-- A bind that runs a directive. -/
  use  : Bool := false
  /-- For a `<Mount>` without `key`, which has a first node, what it mounts (a `Spec`) in a scope, as a list's row or not: a
  list or a `<Show>` that holds only this mounts it, with nothing around it. -/
  row   : Option (Bool → Wrap → MacroM Term) := none

instance : Inhabited H := ⟨{ kind := .bind, make := fun _ => Macro.throwUnsupported }⟩

structure Scope where
  /-- The names this scope binds: the state at the top, the row in a list. -/
  vars  : Array Name
  /-- Names of the enclosing scopes, which a row reads through its part. -/
  outer : Array Name := #[]
  /-- Whether we are inside an `<svg>` element (and not inside a `<foreignObject>`). -/
  inSvg : Bool := false

/-- What a row reads from outside, worked out by its list: the outer names it mentions (each an identifier,
`s.running` whole), which its list reads as they change (`outer`), and the values made of them that its row
sees (its part). -/
structure Lifts where
  outs  : Array Term := #[]
  parts : Array Term := #[]

abbrev M := StateT Lifts MacroM

/-- The names a pattern binds (a tuple's parenthesis carries a nameless identifier, which is not one). -/
partial def patVars (p : Syntax) (acc : Array Name := #[]) : Array Name :=
  if p.isIdent then (if p.getId.isAtomic && !p.getId.isAnonymous then acc.push p.getId else acc)
  else p.getArgs.foldl (fun acc a => patVars a acc) acc

def mentions (names : Array Name) (e : Syntax) : Bool :=
  (e.find? fun s => s.isIdent && names.contains s.getId.getRoot).isSome

def partName (k : Nat) : Ident := mkIdent (Name.mkSimple s!"part✝{k}")
def outName (k : Nat) : Ident := mkIdent (Name.mkSimple s!"out✝{k}")

/-- `e` with each outer name it mentions replaced, by `f` of where the name is in `outs` (added if new). -/
def replaceOuts (sc : Scope) (e : Term) (f : Nat → M Ident) : M Term := do
  let e' ← e.raw.replaceM fun s => do
    unless s.isIdent && sc.outer.contains s.getId.getRoot do return none
    let lf ← get
    let j ← match lf.outs.findIdx? (·.raw.getId == s.getId) with
      | some j => pure j
      | none => do set { lf with outs := lf.outs.push ⟨s⟩ }; pure lf.outs.size
    return some (← f j).raw
  return ⟨e'⟩

/-- A part of the row: `e`, made of its outer names. -/
def addPart (e : Term) : M Ident := do
  let lf ← get
  match lf.parts.findIdx? (·.raw == e.raw) with
  | some k => return partName k
  | none => set { lf with parts := lf.parts.push e }; return partName lf.parts.size

/-- `e` with the whole of it read from outside when it mentions an outer name. -/
def liftWhole (sc : Scope) (e : Term) : M Term := do
  if !mentions sc.outer e then return e
  addPart (← replaceOuts sc e fun j => pure (outName j))

/-- `e` with each outer name it mentions read from outside. -/
def liftNames (sc : Scope) (e : Term) : M Term := do
  if !mentions sc.outer e then return e
  replaceOuts sc e fun j => addPart (outName j)

def tagName : TSyntax `shiefTagName → MacroM String
  | `(shiefTagName| $a:ident) => return a.getId.toString
  | stx =>
    if stx.raw.getNumArgs == 1 && stx.raw[0].isAtom then return stx.raw[0].getAtomVal
    else Macro.throwErrorAt stx "html!: unsupported tag"

def attrName : TSyntax `shiefAttrName → MacroM String
  | `(shiefAttrName| $a:ident) => return a.getId.toString
  | `(shiefAttrName| $a:ident - $b:ident) => return s!"{a.getId}-{b.getId}"
  | `(shiefAttrName| $a:ident - $b:ident - $c:ident) => return s!"{a.getId}-{b.getId}-{c.getId}"
  | `(shiefAttrName| $a:ident - $b:ident - $c:ident - $d:ident) => return s!"{a.getId}-{b.getId}-{c.getId}-{d.getId}"
  | stx =>
    if stx.raw.getNumArgs == 1 && stx.raw[0].isAtom then return stx.raw[0].getAtomVal
    else Macro.throwErrorAt stx "html!: unsupported attribute name"

/-- An event's modifiers: `stop`, `prevent` and, on a key event, the one key that fires it. -/
def checkMods (stx : Syntax) (name : String) : MacroM Unit := do
  let type :: mods := name.splitOn "." | return
  let keys := mods.filter fun m => m != "stop" && m != "prevent"
  if keys.isEmpty then return
  unless type == "keydown" || type == "keyup" || type == "keypress" do
    Macro.throwErrorAt stx s!"html!: unknown modifier .{keys.head!} on on:{type}: modifiers are stop, prevent and, \
      on a key event, its key; event data is read by name in the handler (ev.read \"{keys.head!}\")"
  if keys.length > 1 then
    Macro.throwErrorAt stx s!"html!: on:{name} names keys {keys}; a handler fires on one key"

/-- `(a, b, c)`, `a` or `()`. -/
def tuple (ts : Array Term) : MacroM Term :=
  if ts.isEmpty then `(()) else ts.pop.foldrM (fun t acc => `(($t, $acc))) ts.back!

/-- A hole that writes `e`, through `sink`, as the state changes. -/
def bind (sink : MacroM Term) (e : Term) : H := { kind := .bind, sink, body := e, make := fun _ => `(()) }

/-- A bound value as a key and how to make the value from it. An `s!` string's key is the values it
interpolates, so an unchanged hole compares those instead of building two strings. -/
def keyed (e : Term) : MacroM (Term × Option Term) := do
  if e.raw.getKind == `termS!_ then
    let str := e.raw[1]
    let parts := str.getArgs.filter (·.getKind != interpolatedStrLitKind)
    if !parts.isEmpty then
      let xs := (List.range parts.size).toArray.map fun i => mkIdent (Name.mkSimple s!"x{i}")
      let mut k := 0
      let mut args := #[]
      for a in str.getArgs do
        if a.getKind == interpolatedStrLitKind then args := args.push a
        else
          args := args.push xs[k]!.raw
          k := k + 1
      let render : Term := ⟨e.raw.setArg 1 (str.setArgs args)⟩
      return (← tuple (parts.map (⟨·⟩)), some (← `(fun $(← tuple xs) => $render)))
  return (e, none)

/-- `a; b; …; pure ()`. -/
def seq (ts : Array Term) : MacroM Term := do
  ts.foldrM (fun t acc => `(do $t:term; $acc:term)) (← `(pure ()))

/-- The region (`<For>`, `<Show>`, `<Match>`, `<Mount>`) that is all of `kids`, if one is: a `<Show>` or `<Match>`
arm made of one mounts it at its own place, with no node around it. -/
def lone (kids : Array (Node H)) : Option H :=
  match kids.filter (fun | .str s => !s.isEmpty | _ => true) with
  | #[.hole h@{ kind := .list, .. }] => some h
  | _ => none

/-- The view term of a template made of `kids`, its holes made in scope `wrap`. -/
def emit (kids : Array (Node H)) (wrap : Wrap) (inSvg : Bool := false) : MacroM Term := do
  let sh := Node.shape H.kind kids inSvg
  let mut binds : Array Term := #[]
  let mut mounts : Array Term := #[]
  let mut patches : Array Term := #[]
  let mut handlers : Array Term := #[]
  let mut lists : Array Term := #[]
  let mut uses : Array Nat := #[]
  for (kNat, h) in sh.holes do
    if h.use && uses.back? != some kNat.toNat then uses := uses.push kNat.toNat
    let k := Syntax.mkNumLit (toString kNat)
    match h.kind with
    | .bind =>
      let sk ← h.sink
      binds := binds.push (← `(($k, $sk)))
      -- Each read is the hole's function applied to a state where it is used, so it compiles inline
      -- (shared between mount and patch, it would become a closure). Typed by the state, so the body
      -- is elaborated knowing it (`s.count * 2` is not a `Nat`).
      -- A read binds the scope's names from that state, so no lambda is left for the compiler to share
      -- between reads (shared, it is hoisted out and called as a closure).
      let (key, render) ← keyed h.body
      let read (x : Term) : MacroM Term := wrap x key
      let make (v : Term) : MacroM Term := match render with | some r => `($r $v) | none => pure v
      mounts := mounts.push (← `(Shief.Value.write $(← make (← read (← `(s))))))
      let (new, old, v) := (← read (← `(n)), ← read (← `(o)), ← make (← `(v)))
      patches := patches.push (← `(do let v := $new; if $old != v then Shief.Sink.set $sk ⟨base + $k⟩ $v))
    | .on _ => handlers := handlers.push (← h.make wrap)
    | .list =>
      let t ← h.make wrap
      -- A list that is its element's only child mounts into it; one at the top level of a fragment links what
      -- it mounts to its anchor
      let k := if sh.parents.contains kNat then kNat ||| PARENT
        else if sh.links.contains kNat then kNat ||| LINK else kNat
      lists := lists.push (← `(($(Syntax.mkNumLit (toString k)), $t)))
  let need := sh.need.map fun n => (Syntax.mkNumLit (toString n) : Term)
  let mut events : Array Term := #[]
  for (k, ev, hd) in sh.events do
    events := events.push (← `(($(Syntax.mkNumLit (toString k)), $(quote ev), $(Syntax.mkNumLit (toString hd)))))
  -- The constructor, not `{ … }`: its state type then comes from where the view is used, before the holes
  -- are elaborated.
  let useSlots := uses.map fun n => (Syntax.mkNumLit (toString n) : Term)
  `(Shief.View.mk $(quote sh.html) $(quote sh.svg) #[$need,*] #[$events,*] #[$binds,*]
      (fun s => $(← seq mounts)) (fun o n base => $(← seq patches)) #[$handlers,*] #[$lists,*] #[$useSlots,*])

/-- An element. Text that is all it holds is written as the element's own text, with no text node in the
template: one node fewer to clone and to find in each instance. -/
def element (tag : String) (statics : Array (String × String)) (holes : Array H) (kids : Array (Node H)) : Node H :=
  match kids with
  | #[.hole x@{ kind := .bind, .. }] => .el tag statics (holes.push { x with sink := `(Shief.Sink.content) }) #[]
  | _ => .el tag statics holes kids

mutual

partial def node (sc : Scope) (stx : TSyntax `shiefViewNode) : M (Node H) := do
  match stx with
  | `(shiefViewNode| $s:str) => return .str s.getString
  | `(shiefViewNode| { $e:term }) =>
    let e ← liftWhole sc e
    return .hole (bind `(Shief.Sink.text) e)
  | `(shiefViewNode| < Show when = { $c:term } > $kids:shiefViewNode* </ Show >) =>
    let c ← liftNames sc c
    -- The body sees the same state, so it is walked (and lifts) in this scope. A body that is one region is
    -- mounted at the `<Show>`'s place (a `<Mount>` as it is, another region type-erased); otherwise a template.
    let kids ← kids.mapM (node sc)
    let body (w : Wrap) : MacroM Term := match lone kids with
      | some { row := some mk, .. } => mk false w
      | some h => do h.make w
      | none => do `(Shief.Tpl.lazy fun _ => $(← emit kids w sc.inSvg))
    return .hole { kind := .list, make := fun w => do `(Shief.hole (Shief.showing $(← w.fn c) $(← body w))) }
  | `(shiefViewNode| < For each = { $xs:term } $[key = { $key? }]? as = $r:ident > $kids:shiefViewNode* </ For >) =>
    let xs ← liftNames sc xs
    let rowScope : Scope := { vars := #[r.getId], outer := sc.outer ++ sc.vars, inSvg := sc.inSvg }
    let (kids, lf) ← (kids.mapM (node rowScope)).run {}
    let names (n : Nat) (f : Nat → Ident) : MacroM Term :=
      if n == 0 then `(_) else tuple ((List.range n).toArray.map fun k => (f k : Term))
    let pat ← names lf.parts.size partName
    let rowWrap : Wrap := fun x b => `(match $x:term with | ($r, $pat) => $b)
    -- A row that is a `<Mount>` is what that mounts; otherwise a template (a row that is another region is one
    -- with a marker comment as its first node)
    let row ← match lone kids with
      | some { row := some mk, .. } => mk true rowWrap
      | _ => do `(Shief.Tpl.lazy fun _ => $(← emit kids rowWrap sc.inSvg))
    -- What the rows read from outside, read in this scope, and a row's part as a function of that and its item
    let outer ← tuple (← lf.outs.mapM (liftNames sc))
    let part ← `(fun $(← names lf.outs.size outName) $r => $(← tuple lf.parts))
    let key ← match key? with | some k => `(fun $r => $k) | none => `(fun _ => ())
    return .hole { kind := .list, make := fun w => do `(Shief.keyed $(← w.fn xs) $key $(← w.fn outer) $part $row) }
  | `(shiefViewNode| < Match on = { $e:term } > $cases:shiefViewNode* </ Match >) =>
    let e ← liftNames sc e
    let mut found := #[]
    for c in cases do
      match c with
      | `(shiefViewNode| < Case pat = { $p:term } > $body:shiefViewNode* </ Case >) =>
        let pvs := patVars p
        let caseScope : Scope := { sc with vars := sc.vars ++ pvs, outer := sc.outer.filter (!pvs.contains ·) }
        found := found.push (p, ← body.mapM (node caseScope))
      | _ => Macro.throwErrorAt c "html!: <Match> holds only <Case pat={…}>…</Case>"
    let arms := found
    -- Arms that are all templates are one type. When some arm is one region, it is mounted at the `<Match>`'s
    -- place, and every arm is type-erased.
    let erase := arms.any fun (_, body) => (lone body).isSome
    return .hole { kind := .list, make := fun w => do
      let mut views := #[]
      for (p, body) in arms do
        -- An arm's holes see the state through its pattern: the names it binds are in scope.
        let aw : Wrap := fun x b => do w x (← `(match $e:term with | $p => $b | _ => default))
        let view ← match lone body, erase with
          | some h, _ => do h.make aw
          | none, true => do `(Shief.hole (Shief.Tpl.lazy fun _ => $(← emit body aw sc.inSvg)))
          | none, false => do `(Shief.Tpl.lazy fun _ => $(← emit body aw sc.inSvg))
        views := views.push view
      -- The first arm that matches; one two-way match per arm, so none is redundant.
      let pick ← (arms.zipIdx).foldrM (fun ((p, _), k) rest => `(match $e:term with | $p => $(Syntax.mkNumLit (toString k)) | _ => $rest))
        (← `($(Syntax.mkNumLit (toString arms.size))))
      `(Shief.hole (Shief.switch $(← w.fn pick) id #[$views,*])) }
  | `(shiefViewNode| < Mount $attrs:shiefViewAttr* />) =>
    let mut view? := none
    let mut comp? := none
    let mut state? := none
    let mut key? := none
    let mut msg? := none
    for a in attrs do
      match a with
      | `(shiefViewAttr| view = { $e:term }) => view? := some e
      | `(shiefViewAttr| component = { $e:term }) => comp? := some e
      | `(shiefViewAttr| state = { $e:term }) => state? := some (← liftWhole sc e)
      | `(shiefViewAttr| props = { $e:term }) => state? := some (← liftNames sc e)
      | `(shiefViewAttr| key = { $e:term }) => key? := some (← liftNames sc e)
      | `(shiefViewAttr| msg = { $e:term }) => msg? := some e
      | _ => Macro.throwErrorAt a "html!: <Mount> takes view={…} with state={…}, or component={…} with props={…}; and key={…}, msg={…}"
    -- What it mounts, seeing the state through `state` and its messages wrapped by `msg`. A view is left
    -- alone while what it sees is unchanged, except as a row: its list checks that already.
    let spec (row : Bool) (w : Wrap) : MacroM Term := do
      let f? ← state?.mapM w.fn
      let g := msg?.getD (← `(id))
      let spec ← match view?, comp? with
        | some v, none =>
          let v ← if state?.isNone && msg?.isNone then pure v else `(Shief.View.map $(f?.getD (← `(id))) $g $v)
          if row then `(Shief.Tpl.lazy fun _ => $v)
          else `(Shief.Tpl.lazy (eq := some $(← match f? with | some f => `(Shief.PropsEq.on $f) | none => `(Shief.PropsEq.eq))) fun _ => $v)
        | none, some c => `(Shief.Component.mount $(f?.getD (← `(id))) $g fun _ => $c)
        | _, _ => Macro.throwErrorAt stx "html!: <Mount> needs view={…} or component={…}"
      match key? with
      | some k => `(Shief.switch $(← w.fn k) (fun _ => 0) #[$spec])
      | none => pure spec
    -- Remounted on a key, it is a switch: as a row, a template with a first node holds it
    return .hole { kind := .list, row := if key?.isSome then none else some spec, make := fun w => do `(Shief.hole $(← spec false w)) }
  | `(shiefViewNode| < $t:shiefTagName $attrs:shiefViewAttr* />) => el sc t attrs #[]
  | `(shiefViewNode| < $t:shiefTagName $attrs:shiefViewAttr* > $kids:shiefViewNode* </ $t':shiefTagName >) => do
    if (← tagName t) != (← tagName t') then Macro.throwErrorAt t' s!"html!: </{← tagName t'}> closes <{← tagName t}>"
    el sc t attrs kids
  | _ => Macro.throwErrorAt stx "html!: unsupported node"

partial def el (sc : Scope) (t : TSyntax `shiefTagName) (attrs : Array (TSyntax `shiefViewAttr))
    (kids : Array (TSyntax `shiefViewNode)) : M (Node H) := do
  let mut statics := #[]
  let mut holes := #[]
  for a in attrs do
    match a with
    | `(shiefViewAttr| $k:shiefAttrName = $v:str) => statics := statics.push (← attrName k, v.getString)
    | `(shiefViewAttr| $k:shiefAttrName = { $e:term }) =>
      let n ← attrName k
      let sink := if n == "class" then `(Shief.Sink.prop "className") else `(Shief.Sink.attr $(quote n))
      holes := holes.push (bind sink (← liftWhole sc e))
    | `(shiefViewAttr| $ns:shiefAttrName : $k:shiefAttrName = { $e:term }) =>
      let (n, space) := (← attrName k, ← attrName ns)
      if space == "on" then
        checkMods k n
        let e ← liftNames sc e
        holes := holes.push { kind := .on n, make := fun w => do w.fn (← `(fun $(mkIdent `ev) => some $e)) }
        continue
      let some sink := (match space with
        | "prop" => some `(Shief.Sink.prop $(quote n))
        | "class" => some `(Shief.Sink.cls $(quote n))
        | "style" => some `(Shief.Sink.style $(quote n))
        | "use" => some `(Shief.Sink.use $(quote n))
        | _ => none : Option (MacroM Term)) | Macro.throwErrorAt ns s!"html!: unsupported namespace {space}:"
      let e ← liftWhole sc e
      let e ← if space == "class" then `(($e : Bool)) else pure e
      holes := holes.push { bind sink e with use := space == "use" }
    | _ => Macro.throwErrorAt a "html!: unsupported attribute"
  let tag ← tagName t
  let kidScope := if tag == "svg" then { sc with inSvg := true }
    else if tag == "foreignObject" then { sc with inSvg := false }
    else sc
  return element tag statics holes (← kids.mapM (node kidScope))

end

end Shief.Macro

open Lean in
/-- A view laid out at compile time; see `Shief.Html`. The state is named by a pattern: `html! s => …`, or
`html! (p, s) => …` for a component's view of what it is given and its own state. -/
macro "html!" s:term " => " ns:shiefViewNode+ : term => do
  let (r, _) ← (ns.mapM (Shief.Macro.node { vars := Shief.Macro.patVars s })).run {}
  Shief.Macro.emit r fun x b => `(match $x:term with | $s => $b)
