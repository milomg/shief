import Shief.Syntax
import Shief.Template
import Shief.App
import Shief.Effect
import Shief.Context

namespace Shief.Macro
open Lean Template

structure Wrap where
  vars  : Array Name
  apply : Term → Term → MacroM Term

def Wrap.fn (w : Wrap) (b : Term) : MacroM Term := do
  let st : Ident := ⟨(← `(st)).raw⟩
  `(fun $st => $(← w.apply st b))

structure H where
  kind : Kind
  make : Wrap → MacroM Term := fun _ => Macro.throwUnsupported
  sinkKind : Nat := 0
  sinkName : String := ""
  body : Term := ⟨.missing⟩
  row   : Option (Option Term → Wrap → MacroM (Term × Bool)) := none
  rooted : Option (Option Term → Wrap → MacroM Term) := none

instance : Inhabited H := ⟨{ kind := .bind }⟩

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

private partial def sameSyntax (a b : Syntax) : Bool :=
  match a, b with
  | .ident _ _ na _, .ident _ _ nb _ => na == nb
  | .atom _ va, .atom _ vb => va == vb
  | .node _ ka as, .node _ kb bs =>
    ka == kb && as.size == bs.size && (as.zip bs).all fun (x, y) => sameSyntax x y
  | .missing, .missing => true
  | _, _ => false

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

partial def liftWhole (sc : Scope) (e : Term) : M Term := do
  if !mentions sc.outer e then return e
  match e with
  | `(($a, $b)) => `(($(← liftWhole sc a), $(← liftWhole sc b)))
  | _ => addPart (← replaceOuts sc e fun j => pure (outName j))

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
  { kind := .bind, sinkKind, sinkName, body := e }

private partial def isCheap (e : Term) : Bool :=
  if e.raw.isIdent then true
  else match e with
  | `($_:num) | `($_:scientific) | `($_:str) | `($_:char) => true
  | `(($a)) | `(($a : $_)) => isCheap a
  | `(!$a) | `(-$a) => isCheap a
  | `($a + $b) | `($a - $b) | `($a * $b) | `($a / $b) | `($a % $b)
  | `($a == $b) | `($a != $b) | `($a < $b) | `($a <= $b) | `($a > $b) | `($a >= $b)
  | `($a && $b) | `($a || $b) => isCheap a && isCheap b
  | `(if $c then $t else $f) => isCheap c && isCheap t && isCheap f
  | `(some $a) => isCheap a
  | _ => false

def keyed (e : Term) : MacroM (Term × Option Term) := do
  if e.raw.getKind == `termS!_ then
    let str := e.raw[1]
    let parts := str.getArgs.filter (·.getKind != interpolatedStrLitKind)
    if !parts.isEmpty && parts.all (fun p => isCheap ⟨p⟩) then
      let xs := (List.range parts.size).toArray.map fun i => mkIdent (Name.mkSimple s!"x✝{i}")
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

def lone (kids : Array (Node H)) : Option H :=
  match kids.filter (fun | .str s => !s.isEmpty | _ => true) with
  | #[.hole h@{ kind := .list, .. }] => some h
  | _ => none

private structure BindPlan where
  idx     : Term
  key     : Term
  render  : Option Term
  dynamic : Bool
  cached  : Bool

private def specTokens : Array (String × Char) := #[
  ("<button type=\"button\" class=\"", Char.ofNat 1),
  ("<div class=\"", Char.ofNat 2),
  ("<span class=\"", Char.ofNat 3),
  (" class=\"", Char.ofNat 4),
  ("</div>", Char.ofNat 5),
  ("</span>", Char.ofNat 6),
  ("</button>", Char.ofNat 7),
  ("<!---->", Char.ofNat 8),
  ("aria-label=\"", Char.ofNat 11),
  ("aria-", Char.ofNat 12),
  ("keydown.", Char.ofNat 14),
  ("click.stop", Char.ofNat 15),
  ("click", Char.ofNat 16),
  ("disabled", Char.ofNat 17),
  ("type=\"text\"", Char.ofNat 18),
  ("placeholder=\"", Char.ofNat 19),
  ("style=\"", Char.ofNat 20),
  ("data-", Char.ofNat 21),
  ("role=\"", Char.ofNat 22),
  ("tabindex=\"", Char.ofNat 23),
  ("title=\"", Char.ofNat 24),
  ("prevent", Char.ofNat 25),
  ("<span>", Char.ofNat 26),
  (",2,className", Char.ofNat 27),
  ("keydown", Char.ofNat 28),
  ("<input ", Char.ofNat 29)
]

private def encodeSpec (s : String) : String :=
  if s.any (fun (c : Char) => let n := c.toNat; (n >= 1 && n <= 8) || n == 11 || n == 12 || (n >= 14 && n <= 29)) then s
  else specTokens.foldl (fun acc (tok, ch) => acc.replace tok (String.singleton ch)) s

def emit (kids : Array (Node H)) (wrap : Wrap) (inSvg : Bool := false) : MacroM Term := do
  let sh := Node.shape H.kind kids inSvg
  let mut binds : Array String := #[]
  let mut plans : Array BindPlan := #[]
  let mut handlers : Array Term := #[]
  let mut lists : Array (Term × Term) := #[]
  let mut hasUses := false
  for (kNat, h) in sh.holes do
    match h.kind with
    | .bind =>
      if h.sinkKind == 5 then hasUses := true
      let bi := Syntax.mkNumLit (toString binds.size)
      binds := binds.push s!"{kNat},{h.sinkKind},{h.sinkName}"
      let dynamic := mentions wrap.vars h.body
      let (key, render) ← if dynamic then keyed h.body else pure (h.body, none)
      let cached := dynamic && render.isNone && !isCheap key
      plans := plans.push { idx := bi, key, render, dynamic, cached }
    | .on _ => handlers := handlers.push h.body
    | .list =>
      let t ← h.make wrap
      let k := if sh.parents.contains kNat then kNat.toNat ||| PARENT
        else if sh.links.contains kNat then kNat.toNat ||| LINK else kNat.toNat
      lists := lists.push (Syntax.mkNumLit (toString k), t)
  let svgStr := if sh.svg then "1" else "0"
  let needStr := ",".intercalate (sh.need.toList.map toString)
  let evStr := "\x1e".intercalate (sh.events.toList.map fun (k, ev) => s!"{k},{ev}")
  let bindStr := "\x1e".intercalate binds.toList
  let spec := encodeSpec s!"{svgStr}\x1f{needStr}\x1f{evStr}\x1f{bindStr}\x1f{sh.html}"
  let nodes := Syntax.mkNumLit (toString sh.need.size)
  let doBlock (es : Array (TSyntax `doElem)) : MacroM Term := do
    let items : TSyntaxArray `Lean.Parser.Term.doSeqItem :=
      es.map fun e => ⟨mkNode `Lean.Parser.Term.doSeqItem #[e.raw, mkNullNode]⟩
    `(do $items*)
  let onEventArg ← if handlers.isEmpty then `(none) else do
    let tagId := mkIdent (Name.mkSimple "tag✝")
    let stId := mkIdent (Name.mkSimple "st✝")
    let evId := mkIdent `ev
    if handlers.size == 1 then
      `(some fun (_ : UInt32) $stId $evId => $(← wrap.apply stId (← `(some $(handlers[0]!)))))
    else
      let body ← (handlers.zipIdx).foldrM (fun (b, i) rest =>
        `(if $tagId:ident == ($(Syntax.mkNumLit (toString i)) : UInt32) then some $b else $rest)) (← `(none))
      `(some fun ($tagId : UInt32) $stId $evId => $(← wrap.apply stId body))
  let holesArg ← if lists.isEmpty then `(none) else do
    let hsId := mkIdent (Name.mkSimple "hs✝")
    let mut elems : Array (TSyntax `doElem) := #[← `(doElem| let mut $hsId:ident := Array.mkEmpty $(Syntax.mkNumLit (toString lists.size)))]
    for (kLit, holeExpr) in lists do
      elems := elems.push (← `(doElem| $hsId:ident ← Shief.pushHole $hsId $kLit $holeExpr))
    elems := elems.push (← `(doElem| pure $hsId))
    `(some $(← doBlock elems))
  if plans.isEmpty then
    return ← `(Shief.View.make (γ := Unit) $(quote spec) $nodes $(quote hasUses) none none $onEventArg $holesArg)
  let cachedCount := plans.foldl (fun n p => if p.cached then n + 1 else n) 0
  let hasDynamic := plans.any (·.dynamic)
  let cacheId := mkIdent (Name.mkSimple "cache✝")
  let chgId := mkIdent (Name.mkSimple "chg✝")
  let mut mountElems : Array (TSyntax `doElem) := #[]
  let mut patchElems : Array (TSyntax `doElem) := #[]
  let mut oldKeys : Array (Ident × Term) := #[]
  let mut cachedVals : Array Term := #[]
  let mut cachedOlds : Array Term := #[]
  if cachedCount ≥ 2 then
    patchElems := patchElems.push (← `(doElem| let mut $chgId:ident := false))
  for p in plans do
    if p.cached then
      let k := cachedVals.size
      let ci := mkIdent (Name.mkSimple s!"val✝{k}")
      let oi := mkIdent (Name.mkSimple s!"oldc✝{k}")
      cachedVals := cachedVals.push ci
      cachedOlds := cachedOlds.push oi
      mountElems := mountElems.push (← `(doElem| let $ci := $(p.key)))
      mountElems := mountElems.push (← `(doElem| Shief.Value.write $ci))
      patchElems := patchElems.push (← `(doElem| let $ci := $(p.key)))
      if cachedCount == 1 then
        patchElems := patchElems.push (← `(doElem| let $ci ← Shief.patchCache $(p.idx) $oi $ci))
      else
        patchElems := patchElems.push (← `(doElem| if ← Shief.patchIfC $(p.idx) $oi $ci then $chgId:ident := true))
    else
      let val ← match p.render with | some r => `($r $(p.key)) | none => pure p.key
      mountElems := mountElems.push (← `(doElem| Shief.Value.write $val))
      if p.dynamic then
        let oi := mkIdent (Name.mkSimple s!"old✝{oldKeys.size}")
        oldKeys := oldKeys.push (oi, p.key)
        match p.render with
        | some r =>
          patchElems := patchElems.push (← `(doElem| let v := $(p.key)))
          patchElems := patchElems.push (← `(doElem| if !Shief.PropsEq.eq $oi v then Shief.patchBind $(p.idx) ($r v)))
        | none =>
          patchElems := patchElems.push (← `(doElem| Shief.patchIf $(p.idx) $oi $(p.key)))
  let cachedTup ← tuple cachedVals
  let mountRet ← if cachedCount == 0 then `(pure ()) else `(pure $cachedTup)
  mountElems := mountElems.push (← `(doElem| $mountRet:term))
  let mountFn ← if hasDynamic then `(some fun s => $(← wrap.apply (← `(s)) (← doBlock mountElems)))
    else `(some fun _ => $(← doBlock mountElems))
  if !hasDynamic then
    return ← `(Shief.View.make (γ := Unit) $(quote spec) $nodes $(quote hasUses) $mountFn none $onEventArg $holesArg)
  let patchRet ← if cachedCount == 0 then `(pure ())
    else if cachedCount == 1 then `(pure $(cachedVals[0]!))
    else `(pure (if $chgId then $cachedTup else $cacheId))
  patchElems := patchElems.push (← `(doElem| $patchRet:term))
  let newBody ← wrap.apply (← `(n)) (← doBlock patchElems)
  let patchBody ← if oldKeys.isEmpty then pure newBody else
    let fullBody ← oldKeys.foldrM (fun (oi, key) acc => `(let $oi := $key; $acc)) newBody
    wrap.apply (← `(o)) fullBody
  let patchFn ← if cachedCount == 0 then
    `(some fun (_ : Unit) o n => $patchBody)
  else
    let oldPat ← tuple cachedOlds
    let oParam ← if oldKeys.isEmpty then `(_) else `(o)
    `(some fun $cacheId $oParam n => match $cacheId:ident with | $oldPat => $patchBody)
  `(Shief.View.make $(quote spec) $nodes $(quote hasUses) $mountFn $patchFn $onEventArg $holesArg)

def rootedArm (kids : Array (Node H)) (plainPat : Option Term) (w : Wrap) (inSvg : Bool) : MacroM (Term × Bool) := do
  match lone kids with
  | some { row := some mk, .. } => mk plainPat w
  | _ => return (← `(Shief.Tpl.lazy fun _ => $(← emit kids w inSvg)), true)

def rowSwitch (key pick : Term) (arms : Array (Term × Bool)) : MacroM Term := do
  if arms.all (·.2) then
    let views := arms.map (·.1)
    `(Shief.switchRooted $key $pick #[$views,*] Shief.Tpl.blank)
  else
    let views ← arms.mapM fun (a, _) => `(Shief.rootedHole $a)
    `(Shief.switchRooted $key $pick #[$views,*] (Shief.rootedHole Shief.Tpl.blank))

private inductive MountKind where
  | view | comp | spec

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
    let make (w : Wrap) : MacroM Term := match lone kids with
      | some { row := some mk, .. } => do
        let (sp, _) ← mk none w
        `(Shief.showHole $(← w.fn c) $sp)
      | some h => do `(Shief.showHole $(← w.fn c) $(← h.make w))
      | none => do `(Shief.showView $(← w.fn c) fun _ => $(← emit kids w sc.inSvg))
    let rooted (plainPat : Option Term) (w : Wrap) : MacroM Term := do
      rowSwitch (← w.fn (← `(if $c then 0 else 1))) (← `(id)) #[← rootedArm kids plainPat w sc.inSvg]
    return .hole { kind := .list, rooted := some rooted, make }
  | `(shiefViewNode| < For each = { $xs:term } $[key = { $key? }]? as = $r:ident > $kids:shiefViewNode* </ For >) =>
    let xs ← liftNames sc xs
    let rowScope : Scope := { vars := #[r.getId], outer := sc.outer ++ sc.vars, inSvg := sc.inSvg }
    let (kids, lf) ← (kids.mapM (node rowScope)).run {}
    let keyArg ← match key? with
      | some k => `(some (Shief.keyBy fun $r => $k))
      | none => `(none)
    if lf.parts.isEmpty then
      let rowWrap : Wrap := { vars := #[r.getId], apply := fun x b => `(let $r := $x; $b) }
      let rowPat : Term := r
      match lone kids with
      | some { row := some mk, .. } =>
        let row := (← mk (some rowPat) rowWrap).1
        return .hole { kind := .list, make := fun w => do `(Shief.listHole $(← w.fn xs) $keyArg $row) }
      | some { rooted := some mk, .. } =>
        let row ← mk (some rowPat) rowWrap
        return .hole { kind := .list, make := fun w => do `(Shief.listHole $(← w.fn xs) $keyArg $row) }
      | _ =>
        let rowView ← `(fun _ => $(← emit kids rowWrap sc.inSvg))
        return .hole { kind := .list, make := fun w => do `(Shief.listViewHole $(← w.fn xs) $keyArg $rowView) }
    else
      let names (n : Nat) (f : Nat → Ident) : MacroM Term :=
        if n == 0 then `(_) else tuple ((List.range n).toArray.map fun k => (f k : Term))
      let pat ← names lf.parts.size partName
      let partVars := (List.range lf.parts.size).toArray.map fun k => (partName k).getId
      let rowWrap : Wrap := { vars := #[r.getId] ++ partVars, apply := fun x b => `(match $x:term with | ($r, $pat) => $b) }
      let rowPat ← `(($r, $pat))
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
      match lone kids with
      | some { row := some mk, .. } =>
        let row := (← mk (some rowPat) rowWrap).1
        return .hole { kind := .list, make := fun w => do `(Shief.listWithHole $(← w.fn xs) $keyArg $(← w.fn outer) $make $samePart $row) }
      | some { rooted := some mk, .. } =>
        let row ← mk (some rowPat) rowWrap
        return .hole { kind := .list, make := fun w => do `(Shief.listWithHole $(← w.fn xs) $keyArg $(← w.fn outer) $make $samePart $row) }
      | _ =>
        let rowView ← `(fun _ => $(← emit kids rowWrap sc.inSvg))
        return .hole { kind := .list, make := fun w => do `(Shief.listWithViewHole $(← w.fn xs) $keyArg $(← w.fn outer) $make $samePart $rowView) }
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
    let rooted (plainPat : Option Term) (w : Wrap) : MacroM Term := do
      let mut views := #[]
      for (p, body) in arms do
        let pv := plainPat.filter fun t => !mentions (patVars p) t.raw
        let aw : Wrap := { vars := w.vars ++ patVars p, apply := fun x b => do w.apply x (← `(match $e:term with | $p => $b | _ => default)) }
        views := views.push (← rootedArm body pv aw sc.inSvg)
      rowSwitch (← w.fn pick) (← `(id)) views
    return .hole { kind := .list, rooted := some rooted, make := fun w => do
      let mut views := #[]
      for (p, body) in arms do
        let aw : Wrap := { vars := w.vars ++ patVars p, apply := fun x b => do w.apply x (← `(match $e:term with | $p => $b | _ => default)) }
        let view ← match lone body, erase with
          | some h, _ => do h.make aw
          | none, true => do `(Shief.viewDirect fun _ => $(← emit body aw sc.inSvg))
          | none, false => do `(fun _ => $(← emit body aw sc.inSvg))
        views := views.push view
      if erase then `(Shief.switchErasedHole $(← w.fn pick) #[$views,*])
      else `(Shief.switchViewHole $(← w.fn pick) #[$views,*]) }
  | `(shiefViewNode| < Mount $attrs:shiefViewAttr* />) =>
    let mut target? : Option (Term × MountKind) := none
    let mut state? := none
    let mut key? := none
    let mut msg? := none
    for a in attrs do
      match a with
      | `(shiefViewAttr| view = { $e:term }) =>
        if target?.isSome then Macro.throwErrorAt e "html!: <Mount> takes only one of view={…}, component={…} or spec={…}"
        target? := some (e, .view)
      | `(shiefViewAttr| component = { $e:term }) =>
        if target?.isSome then Macro.throwErrorAt e "html!: <Mount> takes only one of view={…}, component={…} or spec={…}"
        target? := some (e, .comp)
      | `(shiefViewAttr| spec = { $e:term }) =>
        if target?.isSome then Macro.throwErrorAt e "html!: <Mount> takes only one of view={…}, component={…} or spec={…}"
        target? := some (e, .spec)
      | `(shiefViewAttr| state = { $e:term }) | `(shiefViewAttr| props = { $e:term }) => state? := some (← liftWhole sc e)
      | `(shiefViewAttr| key = { $e:term }) => key? := some (← liftNames sc e)
      | `(shiefViewAttr| msg = { $e:term }) => msg? := some e
      | _ => Macro.throwErrorAt a "html!: <Mount> takes view={…}, component={…} or spec={…}; with state={…}/props={…}, key={…}, msg={…}"
    let some (target, kind) := target?
      | Macro.throwErrorAt stx "html!: <Mount> needs one of view={…}, component={…} or spec={…}"
    let isView := match kind with | .view => true | _ => false
    let isUnitState := match state? with
      | some e => match e with | `(()) => true | _ => false
      | none => false
    let unkeyed (plainPat : Option Term) (w : Wrap) : MacroM (Term × Bool) := do
      let isIdentityState := match plainPat, state? with
        | some pat, some e => sameSyntax e.raw pat.raw
        | _, none => true
        | _, _ => false
      let isPlain := isView && isIdentityState && msg?.isNone && key?.isNone
      if isIdentityState && msg?.isNone then
        let sp ← match kind with
          | .view => `(Shief.Tpl.lazy fun _ => $target)
          | .comp => `(Shief.Component.spec fun _ => $target)
          | .spec => `(Shief.IntoSpec.toSpec fun _ => $target)
        return (sp, isPlain)
      if isUnitState && msg?.isNone then
        let sp ← match kind with
          | .view => `(Shief.viewUnitSpec fun _ => $target)
          | .comp => `(Shief.compUnitSpec fun _ => $target)
          | .spec => `(Shief.mountUnitSpec fun _ => $target)
        return (sp, false)
      let f ← match state? with | some st => w.fn st | none => `(id)
      match kind, msg? with
      | .view, none   => return (← `(Shief.viewMappedId $f fun _ => $target), false)
      | .view, some g => return (← `(Shief.viewMapped $f $g fun _ => $target), false)
      | .comp, none   => return (← `(Shief.compMappedId $f fun _ => $target), false)
      | .comp, some g => return (← `(Shief.compMapped $f $g fun _ => $target), false)
      | .spec, _      => return (← `(Shief.mountMapped $f $(msg?.getD (← `(id))) fun _ => $target), false)
    let rooted (plainPat : Option Term) (w : Wrap) : MacroM Term := do
      match key? with
      | some k =>
        let (sp, isPlain) ← unkeyed plainPat w
        rowSwitch (← w.fn k) (← `(fun _ => 0)) #[(sp, isPlain)]
      | none => pure (← unkeyed plainPat w).1
    let make (w : Wrap) : MacroM Term := do
      match key? with
      | some k =>
        let (sp, _) ← unkeyed none w
        `(Shief.keyedHole $(← w.fn k) $sp)
      | none =>
        if state?.isNone && msg?.isNone then
          match kind with
          | .view => `(Shief.viewDirect fun _ => $target)
          | .comp => `(Shief.compDirect fun _ => $target)
          | .spec => `(Shief.mountDirect fun _ => $target)
        else if isUnitState && msg?.isNone then
          match kind with
          | .view => `(Shief.viewUnit fun _ => $target)
          | .comp => `(Shief.compUnit fun _ => $target)
          | .spec => `(Shief.mountUnit fun _ => $target)
        else
          let f ← match state? with | some st => w.fn st | none => `(id)
          match kind, msg? with
          | .view, none   => `(Shief.viewHoleId $f fun _ => $target)
          | .view, some g => `(Shief.viewHole $f $g fun _ => $target)
          | .comp, none   => `(Shief.compHoleId $f fun _ => $target)
          | .comp, some g => `(Shief.compHole $f $g fun _ => $target)
          | .spec, _      => `(Shief.mountHole $f $(msg?.getD (← `(id))) fun _ => $target)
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
        holes := holes.push { kind := .on n, body := e }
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
  let pvs := Shief.Macro.patVars s
  let (r, _) ← (ns.mapM (Shief.Macro.node { vars := pvs })).run {}
  Shief.Macro.emit r { vars := pvs, apply := fun x b => `(match $x:term with | $s => $b) }

