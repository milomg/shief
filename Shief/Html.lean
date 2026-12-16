import Shief.Syntax
import Shief.Template
import Shief.App
import Shief.Effect
import Shief.Context

namespace Shief.Macro
open Lean Template

abbrev Wrap := Term → Term → MacroM Term

def Wrap.fn (w : Wrap) (b : Term) : MacroM Term := do
  let st : Ident := ⟨(← `(st)).raw⟩
  `(fun $st => $(← w st b))

structure H where
  kind : Kind
  make : Wrap → MacroM Term
  sinkKind : Nat := 0
  sinkName : String := ""
  body : Term := ⟨.missing⟩
  row   : Option (Option Name → Wrap → MacroM (Term × Bool)) := none
  rooted : Option (Option Name → Wrap → MacroM Term) := none

instance : Inhabited H := ⟨{ kind := .bind, make := fun _ => Macro.throwUnsupported }⟩

structure Scope where
  vars  : Array Name
  outer : Array Name := #[]
  inSvg : Bool := false

structure Lifts where
  outs  : Array Term := #[]
  parts : Array Term := #[]

abbrev M := StateT Lifts MacroM

private def isAtomicIdent : Name → Bool
  | .str .anonymous _ => true
  | _ => false

private partial def replaceSyntaxM {m : Type → Type} [Monad m] (f : Syntax → m (Option Syntax)) (s : Syntax) : m Syntax := do
  if let some s' ← f s then return s'
  match s with
  | .node info k args => return .node info k (← args.mapM (replaceSyntaxM f))
  | _ => return s

partial def patVars (p : Syntax) (acc : Array Name := #[]) : Array Name :=
  if p.isIdent then (if isAtomicIdent p.getId then acc.push p.getId else acc)
  else p.getArgs.foldl (fun acc a => patVars a acc) acc

def mentions (names : Array Name) (e : Syntax) : Bool :=
  (e.find? fun s => s.isIdent && names.contains s.getId.getRoot).isSome

def partName (k : Nat) : Ident := mkIdent (Name.mkSimple s!"part✝{k}")
def outName (k : Nat) : Ident := mkIdent (Name.mkSimple s!"out✝{k}")

def replaceOuts (sc : Scope) (e : Term) (f : Nat → M Ident) : M Term := do
  let e' ← replaceSyntaxM (fun s => do
    unless s.isIdent && sc.outer.contains s.getId.getRoot do return none
    let lf ← get
    let j ← match lf.outs.findIdx? (·.raw.getId == s.getId) with
      | some j => pure j
      | none => do set { lf with outs := lf.outs.push ⟨s⟩ }; pure lf.outs.size
    return some (← f j).raw) e.raw
  return ⟨e'⟩

def addPart (e : Term) : M Ident := do
  let lf ← get
  match lf.parts.findIdx? (·.raw == e.raw) with
  | some k => return partName k
  | none => set { lf with parts := lf.parts.push e }; return partName lf.parts.size

def liftWhole (sc : Scope) (e : Term) : M Term := do
  if !mentions sc.outer e then return e
  addPart (← replaceOuts sc e fun j => pure (outName j))

def liftNames (sc : Scope) (e : Term) : M Term := do
  if !mentions sc.outer e then return e
  replaceOuts sc e fun j => addPart (outName j)

private def atomVal? : Syntax → Option String
  | .atom _ v => some v
  | _ => none

def tagName : TSyntax `shiefTagName → MacroM String
  | `(shiefTagName| $a:ident) => return a.getId.toString
  | stx => do
    if stx.raw.getNumArgs == 1 then
      if let some v := atomVal? stx.raw[0] then return v
    Macro.throwErrorAt stx "html!: unsupported tag"

def segName : TSyntax `shiefAttrSeg → MacroM String
  | `(shiefAttrSeg| $a:ident) => return a.getId.toString
  | stx => do
    if stx.raw.getNumArgs == 1 then
      if let some v := atomVal? stx.raw[0] then return v
    Macro.throwErrorAt stx "html!: unsupported attribute name"

def attrName : TSyntax `shiefAttrName → MacroM String
  | `(shiefAttrName| $segs:shiefAttrSeg-*) => return "-".intercalate (← segs.getElems.toList.mapM segName)
  | stx => Macro.throwErrorAt stx "html!: unsupported attribute name"

def checkMods (stx : Syntax) (name : String) : MacroM Unit := do
  let type :: mods := name.splitOn "." | return
  let keys := mods.filter fun m => m != "stop" && m != "prevent"
  if keys.isEmpty then return
  unless type == "keydown" || type == "keyup" || type == "keypress" do
    Macro.throwErrorAt stx s!"html!: unknown modifier .{keys.head!} on on:{type}: modifiers are stop, prevent and, \
      on a key event, its key; event data is read by name in the handler (ev.read \"{keys.head!}\")"
  if keys.length > 1 then
    Macro.throwErrorAt stx s!"html!: on:{name} names keys {keys}; a handler fires on one key"

def tuple (ts : Array Term) : MacroM Term :=
  if ts.isEmpty then `(()) else ts.pop.foldrM (fun t acc => `(($t, $acc))) ts.back!

def bind (sinkKind : Nat) (sinkName : String) (e : Term) : H :=
  { kind := .bind, sinkKind, sinkName, body := e, make := fun _ => `(()) }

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

def seq (ts : Array Term) : MacroM Term := do
  ts.foldrM (fun t acc => `(do $t:term; $acc:term)) (← `(pure ()))

def lone (kids : Array (Node H)) : Option H :=
  match kids.filter (fun | .str s => !s.isEmpty | _ => true) with
  | #[.hole h@{ kind := .list, .. }] => some h
  | _ => none

def emit (kids : Array (Node H)) (wrap : Wrap) (inSvg : Bool := false) : MacroM Term := do
  let sh := Node.shape H.kind kids inSvg
  let mut binds : Array String := #[]
  let mut mounts : Array Term := #[]
  let mut patches : Array Term := #[]
  let mut handlers : Array Term := #[]
  let mut lists : Array Term := #[]
  let mut hasUses := false
  for (kNat, h) in sh.holes do
    match h.kind with
    | .bind =>
      if h.sinkKind == 5 then hasUses := true
      let bi := Syntax.mkNumLit (toString binds.size)
      binds := binds.push s!"{kNat},{h.sinkKind},{h.sinkName}"
      let (key, render) ← keyed h.body
      let read (x : Term) : MacroM Term := wrap x key
      let make (v : Term) : MacroM Term := match render with | some r => `($r $v) | none => pure v
      mounts := mounts.push (← `(Shief.Value.write $(← make key)))
      let (new, old, v) := (← read (← `(n)), ← read (← `(o)), ← make (← `(v)))
      patches := patches.push (← `(do let v := $new; if !Shief.PropsEq.eq $old v then Shief.patchBind tid base $bi $v))
    | .on _ => handlers := handlers.push (← h.make wrap)
    | .list =>
      let t ← h.make wrap
      let k := if sh.parents.contains kNat then kNat.toNat ||| PARENT
        else if sh.links.contains kNat then kNat.toNat ||| LINK else kNat.toNat
      lists := lists.push (← `(($(Syntax.mkNumLit (toString k)), $t)))
  let svgStr := if sh.svg then "1" else "0"
  let needStr := ",".intercalate (sh.need.toList.map toString)
  let evStr := "\x1e".intercalate (sh.events.toList.map fun (k, ev, hd) => s!"{k},{ev},{hd}")
  let bindStr := "\x1e".intercalate binds.toList
  let spec := s!"{svgStr}\x1f{needStr}\x1f{evStr}\x1f{bindStr}\x1f{sh.html}"
  let nodes := Syntax.mkNumLit (toString sh.need.size)
  let mountFn ← if mounts.isEmpty then `(fun _ => pure ()) else `(fun s => $(← wrap (← `(s)) (← seq mounts)))
  let patchFn ← if patches.isEmpty then `(fun _ _ _ _ => pure ()) else `(fun o n tid base => $(← seq patches))
  `(Shief.View.mk $(quote spec) $nodes $(quote hasUses) $(quote (!mounts.isEmpty)) $mountFn $patchFn #[$handlers,*] #[$lists,*])

def rootedArm (kids : Array (Node H)) (plainVar : Option Name) (w : Wrap) (inSvg : Bool) : MacroM (Term × Bool) := do
  match lone kids with
  | some { row := some mk, .. } => mk plainVar w
  | _ => return (← `(Shief.Tpl.lazy fun _ => $(← emit kids w inSvg)), true)

def rowSwitch (key pick : Term) (arms : Array (Term × Bool)) : MacroM Term := do
  if arms.all (·.2) then
    let views := arms.map (·.1)
    `(Shief.rowSwitch $key $pick #[$views,*] Shief.Tpl.blank)
  else
    let views ← arms.mapM fun (a, _) => `(Shief.rootedHole $a)
    `(Shief.rowSwitch $key $pick #[$views,*] (Shief.rootedHole Shief.Tpl.blank))

def element (tag : String) (statics : Array (String × String)) (holes : Array H) (kids : Array (Node H)) : Node H :=
  match kids with
  | #[.hole x@{ kind := .bind, .. }] => .el tag statics (holes.push { x with sinkKind := 6, sinkName := "" }) #[]
  | _ => .el tag statics holes kids

mutual

partial def node (sc : Scope) (stx : TSyntax `shiefViewNode) : M (Node H) := do
  match stx with
  | `(shiefViewNode| $s:str) => return .str s.getString
  | `(shiefViewNode| { $e:term }) =>
    let e ← liftWhole sc e
    return .hole (bind 0 "" e)
  | `(shiefViewNode| < Show when = { $c:term } > $kids:shiefViewNode* </ Show >) =>
    let c ← liftNames sc c
    let kids ← kids.mapM (node sc)
    let body (w : Wrap) : MacroM Term := match lone kids with
      | some { row := some mk, .. } => do pure (← mk none w).1
      | some h => do h.make w
      | none => do `(Shief.Tpl.lazy fun _ => $(← emit kids w sc.inSvg))
    let rooted (plainVar : Option Name) (w : Wrap) : MacroM Term := do
      rowSwitch (← w.fn (← `(if $c then 0 else 1))) (← `(id)) #[← rootedArm kids plainVar w sc.inSvg]
    return .hole { kind := .list, rooted := some rooted, make := fun w => do `(Shief.hole (Shief.showing $(← w.fn c) $(← body w))) }
  | `(shiefViewNode| < For each = { $xs:term } $[key = { $key? }]? as = $r:ident > $kids:shiefViewNode* </ For >) =>
    let xs ← liftNames sc xs
    let rowScope : Scope := { vars := #[r.getId], outer := sc.outer ++ sc.vars, inSvg := sc.inSvg }
    let (kids, lf) ← (kids.mapM (node rowScope)).run {}
    let keyArg ← match key? with
      | some k => `(some (Shief.keyBy fun $r => $k))
      | none => `(none)
    if lf.parts.isEmpty then
      let rowWrap : Wrap := fun x b => `(let $r := $x; $b)
      let row ← match lone kids with
        | some { row := some mk, .. } => pure (← mk (some r.getId) rowWrap).1
        | some { rooted := some mk, .. } => mk (some r.getId) rowWrap
        | _ => do `(Shief.Tpl.lazy fun _ => $(← emit kids rowWrap sc.inSvg))
      return .hole { kind := .list, make := fun w => do `(Shief.hole (Shief.list $(← w.fn xs) $keyArg $row)) }
    else
      let names (n : Nat) (f : Nat → Ident) : MacroM Term :=
        if n == 0 then `(_) else tuple ((List.range n).toArray.map fun k => (f k : Term))
      let pat ← names lf.parts.size partName
      let rowWrap : Wrap := fun x b => `(match $x:term with | ($r, $pat) => $b)
      let row ← match lone kids with
        | some { row := some mk, .. } => pure (← mk none rowWrap).1
        | some { rooted := some mk, .. } => mk none rowWrap
        | _ => do `(Shief.Tpl.lazy fun _ => $(← emit kids rowWrap sc.inSvg))
      let outer ← tuple (← lf.outs.mapM (liftNames sc))
      let outPat ← names lf.outs.size outName
      let out2Name (k : Nat) : Ident := mkIdent (Name.mkSimple s!"out2✝{k}")
      let outPat2 ← names lf.outs.size out2Name
      let r2 : Ident := mkIdent (Name.mkSimple "row2✝")
      let partBody ← tuple lf.parts
      let subst2 (t : Term) : Term := ⟨replaceSyntaxM (m := Id) (fun s =>
        if !s.isIdent then none
        else if s.getId == r.getId then some r2.raw
        else if s.getId.getRoot == r.getId then
          some (mkIdent (s.getId.replacePrefix r.getId r2.getId)).raw
        else
          let id := s.getId
          match (List.range lf.outs.size).find? fun k => (outName k).getId == id with
          | some k => some (out2Name k).raw
          | none => none) t.raw⟩
      let partBody2 := subst2 partBody
      let make ← `(fun $outPat $r => ($r, $partBody))
      let samePart ← `(fun $outPat $outPat2 $r $r2 => Shief.PropsEq.eq $partBody $partBody2)
      return .hole { kind := .list, make := fun w => do `(Shief.hole (Shief.listWith $(← w.fn xs) $keyArg $(← w.fn outer) $make $samePart $row)) }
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
    let erase := arms.any fun (_, body) => (lone body).isSome
    let pick ← (arms.zipIdx).foldrM (fun ((p, _), k) rest => `(match $e:term with | $p => $(Syntax.mkNumLit (toString k)) | _ => $rest))
      (← `($(Syntax.mkNumLit (toString arms.size))))
    let rooted (plainVar : Option Name) (w : Wrap) : MacroM Term := do
      let mut views := #[]
      for (p, body) in arms do
        let pv := plainVar.filter fun v => !(patVars p).contains v
        let aw : Wrap := fun x b => do w x (← `(match $e:term with | $p => $b | _ => default))
        views := views.push (← rootedArm body pv aw sc.inSvg)
      rowSwitch (← w.fn pick) (← `(id)) views
    return .hole { kind := .list, rooted := some rooted, make := fun w => do
      let mut views := #[]
      for (p, body) in arms do
        let aw : Wrap := fun x b => do w x (← `(match $e:term with | $p => $b | _ => default))
        let view ← match lone body, erase with
          | some h, _ => do h.make aw
          | none, true => do `(Shief.hole (Shief.Tpl.lazy fun _ => $(← emit body aw sc.inSvg)))
          | none, false => do `(Shief.Tpl.lazy fun _ => $(← emit body aw sc.inSvg))
        views := views.push view
      `(Shief.hole (Shief.switch $(← w.fn pick) id #[$views,*])) }
  | `(shiefViewNode| < Mount $attrs:shiefViewAttr* />) =>
    let mut view? := none
    let mut comp? := none
    let mut mach? := none
    let mut state? := none
    let mut key? := none
    let mut msg? := none
    for a in attrs do
      match a with
      | `(shiefViewAttr| view = { $e:term }) => view? := some e
      | `(shiefViewAttr| component = { $e:term }) => comp? := some e
      | `(shiefViewAttr| machine = { $e:term }) => mach? := some e
      | `(shiefViewAttr| state = { $e:term }) => state? := some (← liftWhole sc e)
      | `(shiefViewAttr| props = { $e:term }) => state? := some (← liftNames sc e)
      | `(shiefViewAttr| key = { $e:term }) => key? := some (← liftNames sc e)
      | `(shiefViewAttr| msg = { $e:term }) => msg? := some e
      | _ => Macro.throwErrorAt a "html!: <Mount> takes view={…} with state={…}, or component={…}/machine={…} with props={…}; and key={…}, msg={…}"
    let unkeyed (plainVar : Option Name) (w : Wrap) : MacroM (Term × Bool) := do
      let isIdentityState := match plainVar, state? with
        | some v, some e => e.raw.isIdent && e.raw.getId == v
        | _, none => true
        | _, _ => false
      let f? ← state?.mapM w.fn
      let g := msg?.getD (← `(id))
      let base ← match view?, comp?, mach? with
        | some v, none, none => `(Shief.Tpl.lazy fun _ => $v)
        | none, some c, none => `(Shief.Component.spec fun _ => $c)
        | none, none, some m => `(Shief.Machine.spec fun _ => $m)
        | _, _, _ => Macro.throwErrorAt stx "html!: <Mount> needs one of view={…}, component={…} or machine={…}"
      let isPlain := view?.isSome && isIdentityState && msg?.isNone && key?.isNone
      let spec ← if isIdentityState && msg?.isNone then pure base
        else `(Shief.mapped $(f?.getD (← `(id))) $g $base)
      return (spec, isPlain)
    let rooted (plainVar : Option Name) (w : Wrap) : MacroM Term := do
      match key? with
      | some k =>
        let (sp, isPlain) ← unkeyed plainVar w
        rowSwitch (← w.fn k) (← `(fun _ => 0)) #[(sp, isPlain)]
      | none => pure (← unkeyed plainVar w).1
    let make (w : Wrap) : MacroM Term := do
      let (sp, _) ← unkeyed none w
      let sp ← match key? with
        | some k => `(Shief.switch $(← w.fn k) (fun _ => 0) #[$sp])
        | none => pure sp
      `(Shief.hole $sp)
    return .hole { kind := .list, row := if key?.isSome then none else some unkeyed, rooted := if key?.isSome then some rooted else none, make }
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
      let (sk, sn) := if n == "class" then (2, "className") else (1, n)
      holes := holes.push (bind sk sn (← liftWhole sc e))
    | `(shiefViewAttr| $ns:shiefAttrName : $k:shiefAttrName = { $e:term }) =>
      let (n, space) := (← attrName k, ← attrName ns)
      if space == "on" then
        checkMods k n
        let e ← liftNames sc e
        holes := holes.push { kind := .on n, make := fun w => do w.fn (← `(fun $(mkIdent `ev) => some $e)) }
        continue
      let some sk := (match space with
        | "prop" => some 2
        | "class" => some 4
        | "style" => some 3
        | "use" => some 5
        | _ => none : Option Nat) | Macro.throwErrorAt ns s!"html!: unsupported namespace {space}:"
      let e ← liftWhole sc e
      let e ← if space == "class" then `(($e : Bool)) else pure e
      holes := holes.push (bind sk n e)
    | _ => Macro.throwErrorAt a "html!: unsupported attribute"
  let tag ← tagName t
  let kidScope := if tag == "svg" then { sc with inSvg := true }
    else if tag == "foreignObject" then { sc with inSvg := false }
    else sc
  return element tag statics holes (← kids.mapM (node kidScope))

end

end Shief.Macro

open Lean in
macro "html!" s:term " => " ns:shiefViewNode+ : term => do
  let (r, _) ← (ns.mapM (Shief.Macro.node { vars := Shief.Macro.patVars s })).run {}
  Shief.Macro.emit r fun x b => `(match $x:term with | $s => $b)

