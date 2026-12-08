/- Shief.Compiler.ViewAst: HTML view syntax, parser, compile-time `href` guard (`isSafeUrl`),
   and the lowering IR (templates, walks, bindings, `<For>`, slots). -/
import Lean
import Shief.Compiler.Store

namespace Shief.Compiler

open Lean Elab Command Meta

declare_syntax_cat shiefTagName
syntax ident : shiefTagName
syntax "table" : shiefTagName

declare_syntax_cat shiefAttrName
syntax ident : shiefAttrName
syntax ident "-" ident : shiefAttrName
syntax ident "-" ident "-" ident : shiefAttrName
syntax "class" : shiefAttrName
syntax "for" : shiefAttrName
syntax "action" : shiefAttrName

declare_syntax_cat shiefViewAttr
syntax shiefAttrName "=" str : shiefViewAttr
syntax shiefAttrName "=" "{" term "}" : shiefViewAttr
syntax shiefAttrName ":" shiefAttrName "=" "{" term "}" : shiefViewAttr

declare_syntax_cat shiefViewNode
syntax str : shiefViewNode
syntax "{" term "}" : shiefViewNode
syntax "<" &"Show" &"when" "=" "{" term "}" ">" shiefViewNode* "</" &"Show" ">" : shiefViewNode
syntax "<" &"For" &"each" "=" "{" term "}" (&"key" "=" "{" term "}")? &"as" "=" "(" ident "," ident ")" ">" shiefViewNode* "</" &"For" ">" : shiefViewNode
syntax "<" shiefTagName shiefViewAttr* "/>" : shiefViewNode
syntax "<" shiefTagName shiefViewAttr* ">" shiefViewNode* "</" shiefTagName ">" : shiefViewNode

/-! ### Parsed view AST -/

inductive ViewAttr where
  | staticAttr  (name : String) (val : String) (stx : Syntax)
  | dynAttr     (name : String) (expr : Term) (stx : Syntax)
  | dynClass    (expr : Term) (stx : Syntax)
  | toggleClass (cls : String) (expr : Term) (stx : Syntax)
  | dynProp     (propName : String) (expr : Term) (stx : Syntax)
  | styleProp   (prop : String) (expr : Term) (stx : Syntax)
  | event       (evt : String) (expr : Term) (stx : Syntax)
  deriving Inhabited

inductive ViewNode where
  | text      (val : String) (stx : Syntax)
  | splice    (expr : Term) (stx : Syntax)
  | elem      (tag : String) (attrs : Array ViewAttr) (children : Array ViewNode) (stx : Syntax)
  | showNode  (cond : Term) (children : Array ViewNode) (stx : Syntax)
  /-- `<For each={e} key={k} as=(row, slot)>` -/
  | forNode   (each : Term) (key? : Option Term) (rowVar : Name) (slotVar : Name) (children : Array ViewNode) (stx : Syntax)
  | slot      (name : String) (stx : Syntax)
  /-- `<Slot name="n" x={e} …/>` -/
  | scopedSlot (name : String) (args : Array (String × Term)) (stx : Syntax)
  | fill      (name : String) (children : Array ViewNode) (stx : Syntax)
  deriving Inhabited

def ViewNode.stx : ViewNode → Syntax
  | .text _ s | .splice _ s | .elem _ _ _ s | .showNode _ _ s | .forNode _ _ _ _ _ s | .slot _ s | .scopedSlot _ _ s | .fill _ _ s => s

def defaultSlot : String := "default"

def slotProp (n : String) : Name := Name.mkSimple s!"slot✝{n}"

def isSlotProp (p : Name) : Bool := match p with
  | .str .anonymous s => s.startsWith "slot✝"
  | _ => false

def forTable (each : Term) : Name := if each.raw.isIdent then each.raw.getId else .anonymous

def parseTagName (stx : TSyntax `shiefTagName) : CommandElabM String := do
  match stx with
  | `(shiefTagName| table) => return "table"
  | `(shiefTagName| $a:ident) => return a.getId.toString
  | _ => throwErrorAt stx "Shief: invalid HTML tag name"

def parseAttrName (stx : TSyntax `shiefAttrName) : CommandElabM String := do
  match stx with
  | `(shiefAttrName| class) => return "class"
  | `(shiefAttrName| for) => return "for"
  | `(shiefAttrName| action) => return "action"
  | `(shiefAttrName| $a:ident) => return a.getId.toString
  | `(shiefAttrName| $a:ident - $b:ident) => return s!"{a.getId}-{b.getId}"
  | `(shiefAttrName| $a:ident - $b:ident - $c:ident) => return s!"{a.getId}-{b.getId}-{c.getId}"
  | _ => throwErrorAt stx "Shief: invalid HTML attribute name"

private def asciiLowerChar (c : Char) : Char :=
  let n := c.toNat
  if 65 ≤ n && n ≤ 90 then Char.ofNat (n + 32) else c

private def listStartsWith (cs pfx : List Char) : Bool :=
  match pfx, cs with
  | [], _ => true
  | _, [] => false
  | p :: ps, c :: rest => p == c && listStartsWith rest ps

private def dropLeadingSpaces : List Char → List Char
  | ' ' :: rest => dropLeadingSpaces rest
  | cs          => cs

private def scanRelativeSafe : List Char → Bool
  | []        => true
  | ':' :: _  => false
  | '/' :: _  => true
  | '?' :: _  => true
  | '#' :: _  => true
  | _ :: rest => scanRelativeSafe rest

/-- Strict allowlist URL validator (pure `List Char` for kernel `decide` reduction) -/
def isSafeUrl (s : String) : Bool :=
  let chars := s.toList
  if chars.any (fun c => c.toNat < 0x20 || c.toNat == 0x7F) then
    false
  else
    let trimmed := dropLeadingSpaces chars
    let lower := trimmed.map asciiLowerChar
    if listStartsWith trimmed "//".toList then
      false
    else if listStartsWith lower "https://".toList ||
       listStartsWith lower "http://".toList ||
       listStartsWith lower "mailto:".toList ||
       listStartsWith lower "tel:".toList then
      true
    else if listStartsWith trimmed "/".toList then
      true
    else if listStartsWith trimmed "#".toList ||
            listStartsWith trimmed "?".toList ||
            listStartsWith trimmed "./".toList ||
            listStartsWith trimmed "../".toList then
      true
    else
      scanRelativeSafe trimmed

def isCompTag (tag : String) : Bool := tag.front.isUpper || tag.contains '.'

def tagName (tag : String) : Name :=
  (tag.splitOn ".").foldl Name.mkStr .anonymous

/-- Elements that only exist in the SVG namespace -/
def isSvgOnlyTag (t : String) : Bool :=
  ["g", "path", "rect", "circle", "ellipse", "line", "polyline", "polygon", "text", "tspan",
   "defs", "use", "marker", "foreignObject", "clipPath", "linearGradient", "radialGradient",
   "stop", "pattern", "mask", "symbol", "image"].contains t

def parseViewAttr (stx : TSyntax `shiefViewAttr) : CommandElabM ViewAttr := do
  match stx with
  | `(shiefViewAttr| $k:shiefAttrName = $v:str) =>
    let name ← parseAttrName k
    let val := v.getString
    if name == "href" then
      if !isSafeUrl val then
        throwErrorAt v s!"Shief XSS guard: unsafe static href URL rejected at compile time: \"{val}\""
    return .staticAttr name val stx
  | `(shiefViewAttr| $k:shiefAttrName = { $e:term }) =>
    let name ← parseAttrName k
    if name == "class" then
      return .dynClass e stx
    else if name == "href" then
      throwErrorAt stx "Shief XSS guard: dynamic raw href is disallowed; use a validated SafeUrl or static safe href"
    else
      return .dynAttr name e stx
  | `(shiefViewAttr| $ns:shiefAttrName : $sub:shiefAttrName = { $e:term }) =>
    let pfx ← parseAttrName ns
    let subName ← parseAttrName sub
    match pfx with
    | "class" => return .toggleClass subName e stx
    | "prop"  => return .dynProp subName e stx
    | "style" => return .styleProp subName e stx
    | "on"    => return .event subName e stx
    | other   =>
      throwErrorAt ns s!"Shief: unknown attribute namespace '{other}:' (expected class:, prop:, style: or on:)"
  | _ => throwErrorAt stx "Shief: invalid HTML attribute syntax"

partial def parseViewNode (stx : TSyntax `shiefViewNode) : CommandElabM ViewNode := do
  match stx with
  | `(shiefViewNode| $s:str) =>
    return .text s.getString stx
  | `(shiefViewNode| { $e:term }) =>
    return .splice e stx
  | `(shiefViewNode| < Show when = { $cond:term } > $children:shiefViewNode* </ Show >) =>
    let mut chs : Array ViewNode := #[]
    for c in children do
      chs := chs.push (← parseViewNode c)
    return .showNode cond chs stx
  | `(shiefViewNode| < For each = { $e:term } $[key = { $k?:term }]? as = ( $rv:ident , $sv:ident ) > $children:shiefViewNode* </ For >) =>
    let mut chs : Array ViewNode := #[]
    for c in children do
      chs := chs.push (← parseViewNode c)
    return .forNode e k? rv.getId sv.getId chs stx
  | `(shiefViewNode| < $tag:shiefTagName $attrs:shiefViewAttr* />) =>
    let tagName ← parseTagName tag
    let mut attrArr : Array ViewAttr := #[]
    for a in attrs do
      attrArr := attrArr.push (← parseViewAttr a)
    if tagName == "Slot" then
      let args := attrArr.filterMap fun | .dynAttr k e _ => some (k, e) | _ => none
      let rest := attrArr.filter fun | .dynAttr .. => false | _ => true
      let n ← slotName rest stx
      return if args.isEmpty then .slot n stx else .scopedSlot n args stx
    if tagName == "Fill" then return .fill (← slotName attrArr stx) #[] stx
    return .elem tagName attrArr #[] stx
  | `(shiefViewNode| < $openTag:shiefTagName $attrs:shiefViewAttr* > $children:shiefViewNode* </ $closeTag:shiefTagName >) =>
    let oName ← parseTagName openTag
    let cName ← parseTagName closeTag
    if oName != cName then
      throwErrorAt closeTag s!"Shief: mismatched closing tag </{cName}> for <{oName}>"
    let mut attrArr : Array ViewAttr := #[]
    for a in attrs do
      attrArr := attrArr.push (← parseViewAttr a)
    let mut chs : Array ViewNode := #[]
    for c in children do
      chs := chs.push (← parseViewNode c)
    if oName == "Slot" then
      throwErrorAt stx "Shief: <Slot> takes no children (write <Slot/>)"
    if oName == "Fill" then return .fill (← slotName attrArr stx) chs stx
    return .elem oName attrArr chs stx
  | _ => throwErrorAt stx "Shief: invalid HTML node syntax"
where
  slotName (attrs : Array ViewAttr) (stx : Syntax) : CommandElabM String := do
    match attrs with
    | #[] => return defaultSlot
    | #[.staticAttr "name" v _] => return v
    | _ => throwErrorAt stx "Shief: <Slot> and <Fill> take only name=\"…\""

/-! ### Lowered IR -/

def isVoidHtmlTag (tag : String) : Bool :=
  let t := tag.toLower
  t == "area" || t == "base" || t == "br" || t == "col" || t == "embed" ||
  t == "hr" || t == "img" || t == "input" || t == "link" || t == "meta" ||
  t == "param" || t == "source" || t == "track" || t == "wbr"

def escapeHtmlText (s : String) : String :=
  s.foldl (fun acc c =>
    match c with
    | '&' => acc ++ "&amp;"
    | '<' => acc ++ "&lt;"
    | '>' => acc ++ "&gt;"
    | _   => acc.push c
  ) ""

def escapeHtmlAttr (s : String) : String :=
  s.foldl (fun acc c =>
    match c with
    | '&' => acc ++ "&amp;"
    | '"' => acc ++ "&quot;"
    | '<' => acc ++ "&lt;"
    | '>' => acc ++ "&gt;"
    | _   => acc.push c
  ) ""

structure WalkNode where
  nodeId     : Nat
  childPos   : Nat
  slotOffset : Option Nat
  events     : Array (Nat × Nat)
  children   : Array WalkNode
  deriving Inhabited

def WalkNode.isNeeded (w : WalkNode) : Bool :=
  w.slotOffset.isSome || !w.events.isEmpty || !w.children.isEmpty

inductive Sink where
  | text
  | attr (name : String)
  | className
  | prop (name : String)
  | style (name : String)
  | classToggle (cls : String)
  /-- `<Slot/>` -/
  | slot
  deriving Inhabited, BEq, Repr

/-- How a binding's value is made from its expressions -/
inductive ValuePlan where
  | val
  | pick (t f : Option String)
  | fmt (chunks : Array String)
  deriving Inhabited, BEq, Repr

/-- A reactive DOM binding of a component's view -/
structure ShellBinding where
  tmpl       : Nat := 0
  slotOffset : Nat
  sink       : Sink
  plan       : ValuePlan
  exprs      : Array Term
  stx        : Syntax
  deriving Inhabited

partial def matchIfStrLit? (t : Term) : Option (Term × String × String) :=
  match t with
  | `(if $cond then $a:str else $b:str) => some (cond, a.getString, b.getString)
  | `(($t)) => matchIfStrLit? t
  | _ => none

def interpParts? (e : Term) : Option (Array String × Array Term) := Id.run do
  unless e.raw.getKind == `termS!_ do return none
  let mut chunks : Array String := #[]
  let mut holes : Array Term := #[]
  let mut cur := ""
  for a in e.raw[1].getArgs do
    match a.isInterpolatedStrLit? with
    | some lit => cur := cur ++ lit
    | none =>
      chunks := chunks.push cur
      cur := ""
      holes := holes.push ⟨a⟩
  return some (chunks.push cur, holes)

def planOf (e : Term) : ValuePlan × Array Term :=
  match matchIfStrLit? e with
  | some (c, a, b) => (.pick (some a) (some b), #[c])
  | none => match interpParts? e with
    | some (chunks, holes) => (.fmt chunks, holes)
    | none => (.val, #[e])

structure HandlerBinding where
  tag        : Nat
  event      : Name
  expr       : Term
  stx        : Syntax
  deriving Inhabited

structure CtxRef where
  fullName : Name
  ty       : Name
  id       : String
  deriving Inhabited, BEq

structure CompSig where
  fullName     : Name
  props        : Array Name
  events       : Array (Name × Option Name)
  /-- Handler tags used by one instance -/
  handlerCount : Nat
  /-- Contexts the instance must be given -/
  ctxNeeds     : Array CtxRef := #[]
  /-- Contexts the instance or its subtree may write (`c.set` / `c.modify`) and that it does not provide itself -/
  ctxWrites    : Array CtxRef := #[]
  /-- Only props and contexts (at most 32), no state, children, lists or mount hook -/
  stateless    : Bool := false
  /-- Where its functions and `State` are, when not in `fullName`'s namespace -/
  api          : Name := .anonymous
  deriving Inhabited

def CompSig.apiNs (s : CompSig) : Name := if s.api.isAnonymous then s.fullName else s.api

structure ChildBinding where
  sig        : CompSig
  slotOffset : Nat
  props      : Array (Name × Term)
  events     : Array (Nat × Term)
  stx        : Syntax
  deriving Inhabited

structure CompListBinding where
  tableName        : Name
  rowSchema        : StoreSchema
  rowVar           : Name
  slotVar          : Name
  parentSlotOffset : Nat
  anchorSlotOffset : Option Nat := none
  sig              : CompSig
  /-- Any expression, in `sig.props` order -/
  props            : Array (Name × Term)
  events           : Array (Nat × Term)
  stx              : Syntax
  deriving Inhabited

structure CompiledTemplate where
  id     : Nat
  html   : String
  stride : Nat
  root   : WalkNode
  svg    : Bool := false
  up?    : Option Nat := none
  deriving Inhabited

structure CompiledView where
  events          : Array Name
  refs            : Array (Name × Nat)
  handlers        : Array HandlerBinding
  shellTmpl       : CompiledTemplate
  shellBindings   : Array ShellBinding
  children        : Array ChildBinding
  compLists       : Array CompListBinding := #[]
  /-- Content the view passes to its children's slots -/
  frags           : Array CompiledTemplate := #[]
  fragRoots       : Array Nat := #[]
  deriving Inhabited

partial def collectSyntaxIdents (s : Syntax) (acc : Array Name := #[]) : Array Name :=
  match s with
  | .ident _ _ val _ =>
    let acc := acc.push val
    match val.getRoot with
    | root => if root != val then acc.push root else acc
  | .node _ _ args =>
    args.foldl (fun a child => collectSyntaxIdents child a) acc
  | _ => acc

/-! ### Lowering -/

private structure LowerState where
  events          : Array Name := #[]
  refs            : Array (Name × Nat) := #[]
  handlers        : Array HandlerBinding := #[]
  shellBindings   : Array ShellBinding := #[]
  children        : Array ChildBinding := #[]
  compLists       : Array CompListBinding := #[]
  nextNodeId      : Nat := 0
  nextSlotOffset  : Nat := 0
  inSvg           : Bool := false
  curTmpl         : Nat := 0
  frags           : Array CompiledTemplate := #[]
  fragRoots       : Array Nat := #[]

private abbrev LowerM := StateT LowerState CommandElabM

abbrev CompResolver := Name → CommandElabM (Option CompSig)

structure Resolvers where
  comp  : CompResolver
  event : String → CommandElabM (Option Name)

private def registerEvent (r : Resolvers) (evtName : String) (expr : Term) (stx : Syntax) : LowerM (Nat × Nat) := do
  let some event ← r.event evtName
    | throwErrorAt stx s!"Shief: unknown event '{evtName}' (declare it with `shief_event`)"
  let st ← get
  let (events, idx) := match st.events.findIdx? (· == event) with
    | some i => (st.events, i)
    | none => (st.events.push event, st.events.size)
  let tag := st.handlers.size + 1
  let hb : HandlerBinding := { tag, event, expr, stx }
  set { st with events, handlers := st.handlers.push hb }
  return (idx, tag)

private def allocNodeId : LowerM Nat := do
  let st ← get
  let id := st.nextNodeId
  set { st with nextNodeId := id + 1 }
  return id

private def allocSlotOffset : LowerM Nat := do
  let st ← get
  let s := st.nextSlotOffset
  set { st with nextSlotOffset := s + 1 }
  return s

private def ensureSlot (cur : Option Nat) : LowerM Nat := do
  match cur with
  | some s => return s
  | none   => allocSlotOffset

private def addShellBinding (b : ShellBinding) : LowerM Unit :=
  modify fun st => { st with shellBindings := st.shellBindings.push { b with tmpl := st.curTmpl } }

private def bindValue (slot : Nat) (sink : Sink) (e : Term) (stx : Syntax) : LowerM Unit :=
  let (plan, exprs) := planOf e
  addShellBinding { slotOffset := slot, sink, plan, exprs, stx }

private def instanceProps (tag : String) (sig : CompSig) (attrVals : Array (Name × Term × Syntax))
    (slots : Array (Name × Term)) (stx : Syntax) : LowerM (Array (Name × Term)) := do
  for (k, _, astx) in attrVals do
    unless sig.props.contains k do
      throwErrorAt astx s!"Shief: <{tag}> has no prop '{k}'"
  sig.props.mapM fun k => do
    match slots.find? (·.1 == k), attrVals.find? (·.1 == k) with
    | some (_, t), _ => pure (k, t)
    | none, some (_, e, _) => pure (k, e)
    | none, none =>
      if isSlotProp k then pure (k, ⟨mkCIdent ``Shief.Runtime.INVALID_ID⟩)
      else throwErrorAt stx s!"Shief: <{tag}> is missing prop '{k}'"

def fragLocal (k : Nat) : Name := Name.mkSimple s!"shiefFrag✝{k}"

/-- Lowers a child component tag to a placeholder the child is mounted before -/
private def lowerChild (r : Resolvers) (tag : String) (attrs : Array ViewAttr)
    (children : Array ViewNode) (childPos : Nat) (stx : Syntax)
    (lowerFrag : ViewNode → LowerM (String × WalkNode)) : LowerM (String × WalkNode) := do
  let some sig ← r.comp (tagName tag)
    | throwErrorAt stx s!"Shief: unknown component <{tag}> (declare it with `shief_component {tag} where ...`)"
  let mut given : Array (Name × Term × Syntax) := #[]
  let mut events : Array (Nat × Term) := #[]
  for a in attrs do
    match a with
    | .staticAttr k v astx => given := given.push (Name.mkSimple k, ⟨Syntax.mkStrLit v⟩, astx)
    | .dynAttr k e astx => given := given.push (Name.mkSimple k, e, astx)
    | .dynClass e astx => given := given.push (`class, e, astx)
    | .event ev e astx =>
      let some idx := sig.events.findIdx? (·.1 == Name.mkSimple ev)
        | throwErrorAt astx s!"Shief: <{tag}> has no event '{ev}'"
      events := events.push (idx, e)
    | .toggleClass _ _ astx | .dynProp _ _ astx | .styleProp _ _ astx =>
      throwErrorAt astx s!"Shief: class:/prop:/style: bindings are not allowed on component <{tag}>"
  let nid ← allocNodeId
  let slot ← allocSlotOffset
  let mut groups : Array (String × Array ViewNode × Syntax) := #[]
  let mut rest : Array ViewNode := #[]
  for ch in children do
    match ch with
    | .fill n chs fstx =>
      if groups.any (·.1 == n) then throwErrorAt fstx s!"Shief: slot '{n}' of <{tag}> is filled twice"
      groups := groups.push (n, chs, fstx)
    | c => rest := rest.push c
  unless rest.isEmpty do
    if groups.any (·.1 == defaultSlot) then
      throwErrorAt stx s!"Shief: <{tag}> has content outside <Fill> and a <Fill name=\"{defaultSlot}\">"
    groups := groups.push (defaultSlot, rest, stx)
  let mut slots : Array (Name × Term) := #[]
  for (n, content, gstx) in groups do
    let p := slotProp n
    unless sig.props.contains p do
      if n == defaultSlot then throwErrorAt gstx s!"Shief: <{tag}> does not take children (its view has no <Slot/>)"
      else throwErrorAt gstx s!"Shief: <{tag}> has no slot '{n}'"
    match content with
    | #[.slot m _] => slots := slots.push (p, ⟨mkIdent (slotProp m)⟩)
    | _ =>
      let svg := (← get).inSvg || content.any fun
        | .elem t .. => isSvgOnlyTag t
        | _ => false
      let root : ViewNode := match content with
        | #[c@(.elem t ..)] => if isCompTag t then wrap svg content gstx else c
        | _ => wrap svg content gstx
      let k := (← get).frags.size
      let outer ← get
      set { outer with frags := outer.frags.push default, fragRoots := outer.fragRoots.push 0,
                       curTmpl := k + 1, inSvg := svg }
      let (html, walk) ← lowerFrag root
      let some rootOff := walk.slotOffset | throwErrorAt gstx "Shief: internal error: fragment without a root handle"
      modify fun st => { st with
        frags := st.frags.set! k { id := k + 1, html, stride := 0, root := walk, svg, up? := some slot }
        fragRoots := st.fragRoots.set! k rootOff
        curTmpl := outer.curTmpl, inSvg := outer.inSvg }
      slots := slots.push (p, ⟨mkIdent (fragLocal k)⟩)
  let props ← instanceProps tag sig given slots stx
  modify fun st => { st with children := st.children.push { sig, slotOffset := slot, props, events, stx } }
  return ("<!---->", { nodeId := nid, childPos, slotOffset := some slot, events := #[], children := #[] })
where
  wrap (svg : Bool) (content : Array ViewNode) (stx : Syntax) : ViewNode :=
    if svg then .elem "g" #[] content stx
    else .elem "span" #[.staticAttr "style" "display:contents" stx] content stx

private def lowerCompList (r : Resolvers) (tblName : Name) (schema : StoreSchema)
    (rowVar slotVar : Name) (tag : String) (attrs : Array ViewAttr) (children : Array ViewNode)
    (parentSlot : Nat) (stx : Syntax) : LowerM CompListBinding := do
  unless children.isEmpty do
    throwErrorAt stx s!"Shief: <{tag}> does not take children"
  let some sig ← r.comp (tagName tag)
    | throwErrorAt stx s!"Shief: unknown component <{tag}>"
  let mut given : Array (Name × Term × Syntax) := #[]
  let mut events : Array (Nat × Term) := #[]
  for a in attrs do
    match a with
    | .staticAttr k v astx => given := given.push (Name.mkSimple k, ⟨Syntax.mkStrLit v⟩, astx)
    | .dynAttr k e astx => given := given.push (Name.mkSimple k, e, astx)
    | .event ev e astx =>
      let some idx := sig.events.findIdx? (·.1 == Name.mkSimple ev)
        | throwErrorAt astx s!"Shief: <{tag}> has no event '{ev}'"
      events := events.push (idx, e)
    | .dynClass _ astx | .toggleClass _ _ astx | .dynProp _ _ astx | .styleProp _ _ astx =>
      throwErrorAt astx s!"Shief: class:/prop:/style: bindings are not allowed on component <{tag}>"
  let props ← instanceProps tag sig given #[] stx
  return { tableName := tblName, rowSchema := schema, rowVar, slotVar, parentSlotOffset := parentSlot,
           sig, props, events, stx }

private partial def lowerNode (r : Resolvers)
    (tableSchemas : Array (Name × StoreSchema))
    (node : ViewNode) (childPos : Nat) (isTemplateRoot : Bool)
    : LowerM (String × WalkNode) := do
  let st ← get
  match node with
  | .text val _ =>
    let nid ← allocNodeId
    return (escapeHtmlText val, { nodeId := nid, childPos, slotOffset := none, events := #[], children := #[] })

  | .splice expr stx =>
    let nid ← allocNodeId
    let slot ← allocSlotOffset
    bindValue slot .text expr stx
    return (" ", { nodeId := nid, childPos, slotOffset := some slot, events := #[], children := #[] })

  | .showNode _ _ stx =>
    throwErrorAt stx "Shief: <Show> must be inside an element"

  | .forNode _ _ _ _ _ fstx =>
    throwErrorAt fstx "Shief: <For> must be a direct child of a container element (e.g. <tbody> or <ul>)"

  | .fill _ _ stx =>
    throwErrorAt stx "Shief: <Fill> must be a direct child of a component tag"

  | .scopedSlot _ _ stx =>
    throwErrorAt stx "Shief: internal error: a <Slot> with values outside a template"

  | .slot n stx =>
    let nid ← allocNodeId
    let slot ← allocSlotOffset
    addShellBinding { slotOffset := slot, sink := .slot, plan := .val, exprs := #[⟨mkIdent (slotProp n)⟩], stx }
    return ("<!---->", { nodeId := nid, childPos, slotOffset := some slot, events := #[], children := #[] })

  | .elem tag attrs children stx =>
    if isCompTag tag then
      return ← lowerChild r tag attrs children childPos stx (lowerNode r tableSchemas · 0 true)
    let nid ← allocNodeId
    let elemSvg := st.inSvg || tag == "svg"
    let mut slot? : Option Nat := none
    if isTemplateRoot then
      slot? := some (← allocSlotOffset)
    let mut staticAttrStr := ""
    let mut events : Array (Nat × Nat) := #[]

    for attr in attrs do
      match attr with
      | .staticAttr k v _ =>
        -- A dynamic class replaces the static one when the element is mounted
        unless k == "class" && attrs.any (fun a => match a with | .dynClass .. => true | _ => false) do
          staticAttrStr := staticAttrStr ++ s!" {k}=\"{escapeHtmlAttr v}\""
      | .event evName expr astx =>
        let (idx, evTag) ← registerEvent r evName expr astx
        events := events.push (idx, evTag)
      | .toggleClass clsName expr astx =>
        let s ← ensureSlot slot?
        slot? := some s
        addShellBinding { slotOffset := s, sink := .classToggle clsName, plan := .val, exprs := #[expr], stx := astx }
      | .dynClass expr astx =>
        let s ← ensureSlot slot?
        slot? := some s
        bindValue s (if elemSvg then .attr "class" else .className) expr astx
      | .dynProp propName expr astx =>
        let s ← ensureSlot slot?
        slot? := some s
        bindValue s (.prop propName) expr astx
      | .dynAttr "ref" expr _ =>
        unless expr.raw.isIdent do
          throwErrorAt expr "Shief: ref takes a name, as in ref=\{canvas}"
        let s ← ensureSlot slot?
        slot? := some s
        modify fun st => { st with refs := st.refs.push (expr.raw.getId, s) }
      | .dynAttr attrName expr astx =>
        let s ← ensureSlot slot?
        slot? := some s
        bindValue s (.attr attrName) expr astx
      | .styleProp propName expr astx =>
        let s ← ensureSlot slot?
        slot? := some s
        bindValue s (.style propName) expr astx

    -- A `<For>` that is its element's only child owns it (and is cleared with one op);
    let forOf (fch : ViewNode) (anchor? : Option Nat) : LowerM CompListBinding := do
      let .forNode each _ rowVar slotVar forChildren fstx := fch
        | throwErrorAt stx "Shief: internal error lowering <For>"
      let tblName := forTable each
      let some (_, rowSchema) := tableSchemas.find? (fun p => p.1 == tblName)
        | throwErrorAt fstx s!"Shief: <For> references undeclared table '{tblName}'"
      let .elem ctag cattrs cchildren cstx := forChildren[0]!
        | throwErrorAt fstx "Shief: <For> body must have exactly one root element (e.g. <tr> or <li>) or a component"
      unless forChildren.size == 1 && isCompTag ctag do
        throwErrorAt fstx "Shief: <For> body must have exactly one root element (e.g. <tr> or <li>) or a component"
      let cl ← lowerCompList r tblName rowSchema rowVar slotVar ctag cattrs cchildren 0 cstx
      return { cl with anchorSlotOffset := anchor? }
    let isFor : ViewNode → Bool
      | .forNode .. => true
      | _ => false
    if children.size == 1 && isFor children[0]! then
      let parentSlot ← ensureSlot slot?
      slot? := some parentSlot
      let cl ← forOf children[0]! none
      modify fun st => { st with compLists := st.compLists.push { cl with parentSlotOffset := parentSlot } }
      let html := s!"<{tag}{staticAttrStr}></{tag}>"
      return (html, { nodeId := nid, childPos, slotOffset := slot?, events, children := #[] })
    else
      let mut innerHtml := ""
      let mut walkChildren : Array WalkNode := #[]
      let mut domChildIdx : Nat := 0
      let outerSvg := (← get).inSvg
      if tag == "svg" then modify fun st => { st with inSvg := true }
      let isTextual : ViewNode → Bool
        | .text .. | .splice .. => true
        | _ => false
      let mut prevTextual := false
      for ch in children do
        -- The HTML parser merges adjacent text nodes (`"Count: " {n}`), so separate them
        if prevTextual && isTextual ch then
          innerHtml := innerHtml ++ "<!---->"
          domChildIdx := domChildIdx + 1
        prevTextual := isTextual ch
        if isFor ch then
          let parentSlot ← ensureSlot slot?
          slot? := some parentSlot
          let anid ← allocNodeId
          let aslot ← allocSlotOffset
          let cl ← forOf ch (some aslot)
          modify fun st => { st with compLists := st.compLists.push { cl with parentSlotOffset := parentSlot } }
          innerHtml := innerHtml ++ "<!---->"
          walkChildren := walkChildren.push
            { nodeId := anid, childPos := domChildIdx, slotOffset := some aslot, events := #[], children := #[] }
          domChildIdx := domChildIdx + 1
          continue
        let (chHtml, chWalk) ← lowerNode r tableSchemas ch domChildIdx false
        innerHtml := innerHtml ++ chHtml
        if chWalk.isNeeded then
          walkChildren := walkChildren.push chWalk
        domChildIdx := domChildIdx + 1
      modify fun st => { st with inSvg := outerSvg }
      let html :=
        if isVoidHtmlTag tag && children.isEmpty then
          s!"<{tag}{staticAttrStr}>"
        else
          s!"<{tag}{staticAttrStr}>{innerHtml}</{tag}>"
      return (html, { nodeId := nid, childPos, slotOffset := slot?, events, children := walkChildren })

def lowerView (r : Resolvers) (tableSchemas : Array (Name × StoreSchema))
    (rootNode : ViewNode) (svgRoot : Bool := false) : CommandElabM CompiledView := do
  match rootNode with
  | .elem tag .. => if isCompTag tag then
      throwErrorAt rootNode.stx "Shief: a view's root must be an HTML element, not a component"
  | _ => pure ()
  let rootSvg := svgRoot || match rootNode with
    | .elem tag .. => isSvgOnlyTag tag
    | _ => false
  let ((shellHtml, shellWalk), st) ← (lowerNode r tableSchemas rootNode 0 true).run { inSvg := rootSvg }
  let shellTmpl : CompiledTemplate := {
    id := 0, html := shellHtml, stride := st.nextSlotOffset, root := shellWalk, svg := rootSvg
  }
  return {
    events          := st.events
    refs            := st.refs
    handlers        := st.handlers
    shellTmpl       := shellTmpl
    shellBindings   := st.shellBindings
    children        := st.children
    compLists       := st.compLists
    frags           := st.frags
    fragRoots       := st.fragRoots
  }

end Shief.Compiler
