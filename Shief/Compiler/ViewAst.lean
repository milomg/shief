/-
  Shief.Compiler.ViewAst — General HTML View Syntax, Parser, Compile-Time XSS Guard,
  and Generic Template / Walk / Binding Lowering IR

  Supports:
  - Arbitrary nested HTML elements `<tag attr="val" ...> ... </tag>` and `<tag ... />`
  - Static text literals `"..."` and dynamic text splices `{expr}`
  - Dynamic class `class={if cond then "a" else "b"}` and `class:clsName={cond}`
  - Dynamic properties `prop:value={expr}` and `prop:checked={expr}` (plus any bool prop)
  - Dynamic attributes `attr={expr}`
  - Event handlers `on:<event>={handler}`, for any event declared with `shief_event`
  - Element refs `ref={name}` (then `name.get : NodeRef` in actions)
  - `<Show when={condExpr}> ... </Show>` (lowered to `OP_SET_PROP_BOOL("hidden", !cond)`)
  - `<For each={tableName} as=(rowVar, slotVar)> ... </For>` (lowered to a dedicated
    chunk-cloned `MOUNT_BATCH` template + per-field reactive bindings + optional O(1) selector)
  - Compile-time `href` validation via `isSafeUrl` (throws on `javascript:` / `//evil.com`)
-/
import Lean
import Shief.Compiler.Store

namespace Shief.Compiler

open Lean Elab Command Meta

/-! ### 1. Syntax Categories for General Declarative HTML Views -/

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
syntax "<" &"For" &"each" "=" "{" ident "}" &"as" "=" "(" ident "," ident ")" ">" shiefViewNode* "</" &"For" ">" : shiefViewNode
syntax "<" shiefTagName shiefViewAttr* "/>" : shiefViewNode
syntax "<" shiefTagName shiefViewAttr* ">" shiefViewNode* "</" shiefTagName ">" : shiefViewNode

/-! ### 2. Parsed View AST -/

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
  | forNode   (tableName : Name) (rowVar : Name) (slotVar : Name) (children : Array ViewNode) (stx : Syntax)
  deriving Inhabited

def ViewNode.stx : ViewNode → Syntax
  | .text _ s | .splice _ s | .elem _ _ _ s | .showNode _ _ s | .forNode _ _ _ _ s => s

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

/-! ### Compile-time URL allowlist for static `href` values -/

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

/-- Strict allowlist URL validator (pure `List Char` for kernel `decide` reduction):
    1. Rejects all ASCII control characters (`< 0x20` or `0x7F`), blocking `java\tscript:` / `java\nscript:`.
    2. Permits ONLY explicit safe schemes (`https://`, `http://`, `mailto:`, `tel:`)
       OR safe relative URLs (`/path` excluding protocol-relative `//`, `./`, `../`, `#`, `?`,
       or a relative segment containing no `:` before `/`, `?`, `#`).
    3. Rejects `javascript:`, `vbscript:`, `data:`, `file:`, and `//evil.com`. -/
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

/-- Elements that only exist in the SVG namespace. A template rooted at one is parsed
    inside an `<svg>` wrapper so the browser creates SVG elements. -/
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
    | "on"    => return .event subName e stx  -- DOM event names are checked when lowering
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
  | `(shiefViewNode| < For each = { $tbl:ident } as = ( $rv:ident , $sv:ident ) > $children:shiefViewNode* </ For >) =>
    let mut chs : Array ViewNode := #[]
    for c in children do
      chs := chs.push (← parseViewNode c)
    return .forNode tbl.getId rv.getId sv.getId chs stx
  | `(shiefViewNode| < $tag:shiefTagName $attrs:shiefViewAttr* />) =>
    let tagName ← parseTagName tag
    let mut attrArr : Array ViewAttr := #[]
    for a in attrs do
      attrArr := attrArr.push (← parseViewAttr a)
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
    return .elem oName attrArr chs stx
  | _ => throwErrorAt stx "Shief: invalid HTML node syntax"

/-! ### 3. Lowered Template, Binding, Walk, and `<For>` IR -/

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

/-- Initial per-row DOM update emitted inside `MOUNT_BATCH`. -/
inductive RowInitOp where
  | setTextU32    (batchFieldIdx : Nat)
  | setTextU64    (batchFieldIdx : Nat)
  | setTextF64    (batchFieldIdx : Nat)
  | setTextStr    (batchFieldIdx : Nat)
  | setTextBool   (batchFieldIdx : Nat)
  | toggleClass   (clsStrId : Nat) (batchFieldIdx : Nat)
  | setPropBool   (propStrId : Nat) (batchFieldIdx : Nat)
  | setInputValue (batchFieldIdx : Nat)
  | setAttrStr    (attrStrId : Nat) (batchFieldIdx : Nat)
  deriving BEq, Repr, Inhabited

/-- Pruned DOM walk tree emitted into JS `HYDRATE` and `MOUNT_BATCH`. -/
structure WalkNode where
  nodeId     : Nat
  childPos   : Nat
  slotOffset : Option Nat
  events     : Array (Nat × Nat)   -- (index into the component's events, handlerTag)
  initOps    : Array RowInitOp
  children   : Array WalkNode
  deriving Inhabited

def WalkNode.isNeeded (w : WalkNode) : Bool :=
  w.slotOffset.isSome || !w.events.isEmpty || !w.initOps.isEmpty || !w.children.isEmpty

/-- Shell-level reactive DOM binding (updated in `flush_<App>` & initial render). -/
inductive ShellBindingKind where
  | textSplice    (expr : Term)
  | showHidden    (cond : Term) (hiddenStrId : Nat)
  | toggleClass   (clsStrId : Nat) (cond : Term)
  | dynClassIf    (cond : Term) (trueStrId : Nat) (falseStrId : Nat)
  | dynClassStr   (expr : Term) (classAttrStrId : Nat)
  | propValue     (expr : Term)
  | propBool      (propStrId : Nat) (expr : Term)
  | dynAttr       (attrStrId : Nat) (expr : Term)
  | styleProp     (propStrId : Nat) (expr : Term)
  /-- `<Show>` on an SVG element: `display="none"` while hidden. -/
  | showSvg       (cond : Term) (displayStrId : Nat) (noneStrId : Nat)
  deriving Inhabited

structure ShellBinding where
  slotOffset : Nat
  kind       : ShellBindingKind
  stx        : Syntax
  deriving Inhabited

/-- How one value is written in a mount record. -/
inductive RecEnc where
  | u32 | i32 | f64 | str | bool
  deriving BEq, Repr, Inhabited

/-- `u32` words a value takes in a record (`f64`s go to their own stream). -/
def RecEnc.u32Words : RecEnc → Nat
  | .str => 2
  | .f64 => 0
  | _ => 1

/-- How the first value of a shell binding is applied when an instance is mounted.
    String ids are local to the component. -/
inductive RecOp where
  | textNum    (enc : RecEnc)
  | textStr
  | textBool   (trueStr falseStr : Nat)
  | propHidden (propStr : Nat)
  | toggleClass (clsStr : Nat)
  | classIf    (trueStr falseStr : Nat)
  | attrStr    (attrStr : Nat)
  | propValue
  | propBool   (propStr : Nat)
  | style      (propStr : Nat)
  | svgShow    (displayStr noneStr : Nat)
  /-- `target` 0: attribute, 1: style property. Chunks are string `fmtStr` split on NUL. -/
  | fmt        (nameStr target fmtStr : Nat) (holes : Array RecEnc)
  deriving BEq, Repr, Inhabited

def RecOp.encs : RecOp → Array RecEnc
  | .textNum e => #[e]
  | .textStr | .attrStr _ | .propValue | .style _ => #[.str]
  | .fmt _ _ _ hs => hs
  | _ => #[.bool]

/-- One shell binding in a component's mount record, in record order. -/
structure RecField where
  slotOffset : Nat
  op         : RecOp
  deriving BEq, Repr, Inhabited

/-- Per-field DOM binding inside a `<For>` row (updated by `table.set_<f>`, `modify_<f>`, `updateEvery_<f>`). -/
inductive RowFieldBindingKind where
  | textU32
  | textU64
  | textF64
  | textStr
  | textBool    (trueStrId : Nat) (falseStrId : Nat)
  | toggleClass (clsStrId : Nat)
  | propBool    (propStrId : Nat)
  | propValue
  | dynAttr     (attrStrId : Nat)
  deriving BEq, Repr, Inhabited

structure RowFieldBinding where
  fieldName  : Name
  fieldKind  : ValKind
  slotOffset : Nat
  kind       : RowFieldBindingKind
  deriving BEq, Repr, Inhabited

/-- O(1) row selection binding (`table.isSelected slot`) discovered inside a `<For>` row. -/
structure RowSelectionBinding where
  slotOffset    : Nat
  useToggle     : Bool
  activeStrId   : Nat
  inactiveStrId : Nat
  deriving BEq, Repr, Inhabited

/-- Registered event handler across shell and `<For>` templates. -/
structure HandlerBinding where
  tag        : Nat              -- 1-based HandlerTag
  /-- The `shief_event` constant (`Shief.Event α`). -/
  event      : Name
  expr       : Term
  forTable?  : Option Name
  rowVar?    : Option Name
  slotVar?   : Option Name
  stx        : Syntax
  deriving Inhabited

/-- A context declared with `shief_context`. `id` (high bit set) tags writes in outboxes. -/
structure CtxRef where
  fullName : Name
  kind     : ValKind
  id       : Nat
  deriving Inhabited, BEq

/-- What a parent needs to know about a component type to instantiate it. -/
structure CompSig where
  fullName     : Name
  props        : Array (Name × ValKind)
  /-- Event names, and whether each carries a payload. -/
  events       : Array (Name × Bool)
  /-- Handler tags used by one instance, including its whole subtree. -/
  handlerCount : Nat
  /-- Contexts the instance must be given: the ones it reads plus the ones its
      subtree reads and it does not provide. Passed after the props. -/
  ctxNeeds     : Array CtxRef := #[]
  deriving Inhabited

/-- One `<Child prop={expr} on:event={handler} />` instance in a view. -/
structure ChildBinding where
  sig        : CompSig
  slotOffset : Nat                      -- placeholder comment handle
  props      : Array (Name × Term)      -- in `sig.props` order
  events     : Array (Nat × Term)       -- (index into `sig.events`, handler)
  stx        : Syntax
  deriving Inhabited

/-- Where a component-list instance's prop comes from. -/
inductive PropSrc where
  /-- A row field (`row.f`): pushed into the instance when the field changes. -/
  | field (name : Name)
  /-- A constant expression (no row or reactive references). -/
  | const (e : Term)
  deriving Inhabited

/-- `<For each={t} as=(row, slot)><Comp p={row.f} on:e={h slot} /></For>`. -/
structure CompListBinding where
  tableName        : Name
  rowSchema        : StoreSchema
  rowVar           : Name
  slotVar          : Name
  parentSlotOffset : Nat
  sig              : CompSig
  props            : Array (Name × PropSrc)   -- in `sig.props` order
  events           : Array (Nat × Term)
  stx              : Syntax
  deriving Inhabited

structure CompiledTemplate where
  id     : Nat
  html   : String
  stride : Nat
  root   : WalkNode
  /-- Parse the HTML inside an `<svg>` wrapper (the root is an SVG element). -/
  svg    : Bool := false
  deriving Inhabited

structure CompiledForLoop where
  tableName        : Name
  rowSchema        : StoreSchema
  rowVar           : Name
  slotVar          : Name
  parentSlotOffset : Nat
  tmpl             : CompiledTemplate
  batchFields      : Array StoreField          -- deduplicated row fields in wire order
  fieldBindings    : Array RowFieldBinding
  selection?       : Option RowSelectionBinding
  deriving Inhabited

structure CompiledView where
  strings         : Array String
  /-- `shief_event`s used by handlers in this view (`WalkNode.events` index into it). -/
  events          : Array Name
  /-- `ref={name}`: the name and its handle offset in the shell. -/
  refs            : Array (Name × Nat)
  handlers        : Array HandlerBinding
  shellTmpl       : CompiledTemplate
  shellBindings   : Array ShellBinding
  forLoops        : Array CompiledForLoop
  children        : Array ChildBinding
  compLists       : Array CompListBinding := #[]
  deriving Inhabited

/-! ### 4. Expression Pattern Recognizers (Generic AST Inspection) -/

/-- Recognizes `if <cond> then "<strTrue>" else "<strFalse>"`. -/
def matchIfStrLit? (t : Term) : Option (Term × String × String) :=
  match t with
  | `(if $cond then $a:str else $b:str) => some (cond, a.getString, b.getString)
  | _ => none

/-- Recognizes `<rowVar>.<fieldName>` as a direct row column projection. -/
def matchRowField? (rowVar : Name) (t : Term) : Option Name :=
  -- Handles both dot-ident (`row.id` parsed as a single ident `` `row.id ``)
  -- and projection syntax (`(row).id` or `Term.proj`).
  match t.raw with
  | .ident _ _ val _ =>
    match val with
    | .str p fieldStr =>
      if p == rowVar then some (Name.mkSimple fieldStr) else none
    | _ => none
  | _ =>
    match t with
    | `($base:ident . $fld:ident) =>
      if base.getId == rowVar then some fld.getId else none
    | _ => none

/-- Recognizes `<tableName>.isSelected <slotVar>` (for O(1) `Selector` lowering). -/
def matchIsSelected? (tableName : Name) (slotVar : Name) (t : Term) : Bool :=
  match t with
  | `($fn:ident $arg:ident) =>
    let expected := tableName ++ `isSelected
    fn.getId == expected && arg.getId == slotVar
  | `($tbl:ident . isSelected $arg:ident) =>
    tbl.getId == tableName && arg.getId == slotVar
  | _ => false

/-- Collects all identifier names appearing anywhere inside a `Syntax` tree. -/
partial def collectSyntaxIdents (s : Syntax) (acc : Array Name := #[]) : Array Name :=
  match s with
  | .ident _ _ val _ =>
    let acc := acc.push val
    -- Also push root component if compound name like `foo.bar`
    match val.getRoot with
    | root => if root != val then acc.push root else acc
  | .node _ _ args =>
    args.foldl (fun a child => collectSyntaxIdents child a) acc
  | _ => acc

/-! ### 5. Lowering Pass (`ViewNode` -> `CompiledView`) -/

private structure LowerState where
  strings         : Array String := #[""]
  events          : Array Name := #[]
  refs            : Array (Name × Nat) := #[]
  handlers        : Array HandlerBinding := #[]
  shellBindings   : Array ShellBinding := #[]
  forLoops        : Array CompiledForLoop := #[]
  children        : Array ChildBinding := #[]
  compLists       : Array CompListBinding := #[]
  nextTmplId      : Nat := 1
  -- Per-template scratch state
  nextNodeId      : Nat := 0
  nextSlotOffset  : Nat := 0
  -- Active `<For>` context (if currently lowering a row template)
  curForTable?    : Option Name := none
  curRowSchema?   : Option StoreSchema := none
  curRowVar?      : Option Name := none
  curSlotVar?     : Option Name := none
  curBatchFields  : Array StoreField := #[]
  curFieldBinds   : Array RowFieldBinding := #[]
  curSelection?   : Option RowSelectionBinding := none
  /-- Inside an `<svg>` element (or a component rooted at an SVG-only element). -/
  inSvg           : Bool := false

private abbrev LowerM := StateT LowerState CommandElabM

/-- Looks up a component type by the name used in a view tag. -/
abbrev CompResolver := Name → CommandElabM (Option CompSig)

/-- How a view finds the components and events it names. -/
structure Resolvers where
  comp  : CompResolver
  /-- The `shief_event` constant for `on:<name>`. -/
  event : String → CommandElabM (Option Name)

private def internStr (s : String) : LowerM Nat := do
  let st ← get
  match st.strings.findIdx? (· == s) with
  | some idx => return idx
  | none =>
    let idx := st.strings.size
    set { st with strings := st.strings.push s }
    return idx

private def registerEvent (r : Resolvers) (evtName : String) (expr : Term) (stx : Syntax) : LowerM (Nat × Nat) := do
  let some event ← r.event evtName
    | throwErrorAt stx s!"Shief: unknown event '{evtName}' (declare it with `shief_event`)"
  let st ← get
  let (events, idx) := match st.events.findIdx? (· == event) with
    | some i => (st.events, i)
    | none => (st.events.push event, st.events.size)
  let tag := st.handlers.size + 1
  let hb : HandlerBinding := {
    tag, event, expr,
    forTable? := st.curForTable?, rowVar? := st.curRowVar?, slotVar? := st.curSlotVar?, stx
  }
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

private def internBatchField (sf : StoreField) : LowerM Nat := do
  let st ← get
  match st.curBatchFields.findIdx? (fun f => f.name == sf.name) with
  | some idx => return idx
  | none =>
    let idx := st.curBatchFields.size
    set { st with curBatchFields := st.curBatchFields.push sf }
    return idx

private def addRowFieldBinding (b : RowFieldBinding) : LowerM Unit :=
  modify fun st => { st with curFieldBinds := st.curFieldBinds.push b }

private def addShellBinding (b : ShellBinding) : LowerM Unit :=
  modify fun st => { st with shellBindings := st.shellBindings.push b }

/-- Looks up a row field from an expression inside `<For>` (`rowVar.field`). -/
private def expectRowField (stx : Syntax) (expr : Term) : LowerM StoreField := do
  let st ← get
  let some rv := st.curRowVar?
    | throwErrorAt stx "Shief: internal error (no active <For> row variable)"
  let some schema := st.curRowSchema?
    | throwErrorAt stx "Shief: internal error (no active <For> table schema)"
  let some fieldName := matchRowField? rv expr
    | throwErrorAt expr s!"Shief: dynamic expression inside <For> must reference a field of '{rv}' (e.g. '{rv}.field') or '<tableName>.isSelected {st.curSlotVar?.getD `slot}'"
  match schema.findField? fieldName with
  | some sf => return sf
  | none =>
    throwErrorAt expr s!"Shief: unknown field '{fieldName}' on store '{schema.shortName}'"

/-- Lowers `<Child ... />` to a `<!---->` placeholder the child is mounted before. -/
private def lowerChild (r : Resolvers) (tag : String) (attrs : Array ViewAttr)
    (children : Array ViewNode) (childPos : Nat) (stx : Syntax) : LowerM (String × WalkNode) := do
  if (← get).curForTable?.isSome then
    throwErrorAt stx "Shief: components inside <For> are not supported yet"
  unless children.isEmpty do
    throwErrorAt stx s!"Shief: <{tag}> does not take children"
  let some sig ← r.comp tag.toName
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
  for (k, _, astx) in given do
    unless sig.props.any (·.1 == k) do
      throwErrorAt astx s!"Shief: <{tag}> has no prop '{k}'"
  let props ← sig.props.mapM fun (k, _) => do
    let some (_, e, _) := given.find? (·.1 == k)
      | throwErrorAt stx s!"Shief: <{tag}> is missing prop '{k}'"
    pure (k, e)
  let nid ← allocNodeId
  let slot ← allocSlotOffset
  modify fun st => { st with children := st.children.push { sig, slotOffset := slot, props, events, stx } }
  return ("<!---->", { nodeId := nid, childPos, slotOffset := some slot, events := #[], initOps := #[], children := #[] })

/-- Lowers a `<For>` whose body is a component: one instance per row. -/
private def lowerCompList (r : Resolvers) (tblName : Name) (schema : StoreSchema)
    (rowVar slotVar : Name) (tag : String) (attrs : Array ViewAttr) (children : Array ViewNode)
    (parentSlot : Nat) (stx : Syntax) : LowerM CompListBinding := do
  unless children.isEmpty do
    throwErrorAt stx s!"Shief: <{tag}> does not take children"
  let some sig ← r.comp tag.toName
    | throwErrorAt stx s!"Shief: unknown component <{tag}>"
  let mut given : Array (Name × PropSrc × Syntax) := #[]
  let mut events : Array (Nat × Term) := #[]
  for a in attrs do
    match a with
    | .staticAttr k v astx => given := given.push (Name.mkSimple k, .const ⟨Syntax.mkStrLit v⟩, astx)
    | .dynAttr k e astx =>
      let src : PropSrc := match matchRowField? rowVar e with
        | some f => .field f
        | none => .const e
      if let .const ce := src then
        if (collectSyntaxIdents ce.raw).any (fun n => n == rowVar || n.getRoot == rowVar || n == slotVar) then
          throwErrorAt astx s!"Shief: a prop of <{tag}> inside <For> must be a row field ('{rowVar}.field') or a constant"
      given := given.push (Name.mkSimple k, src, astx)
    | .event ev e astx =>
      let some idx := sig.events.findIdx? (·.1 == Name.mkSimple ev)
        | throwErrorAt astx s!"Shief: <{tag}> has no event '{ev}'"
      events := events.push (idx, e)
    | .dynClass _ astx | .toggleClass _ _ astx | .dynProp _ _ astx | .styleProp _ _ astx =>
      throwErrorAt astx s!"Shief: class:/prop:/style: bindings are not allowed on component <{tag}>"
  for (k, _, astx) in given do
    unless sig.props.any (·.1 == k) do
      throwErrorAt astx s!"Shief: <{tag}> has no prop '{k}'"
  let props ← sig.props.mapM fun (k, kind) => do
    let some (_, src, astx) := given.find? (·.1 == k)
      | throwErrorAt stx s!"Shief: <{tag}> is missing prop '{k}'"
    if let .field f := src then
      let some sf := schema.findField? f
        | throwErrorAt astx s!"Shief: unknown field '{f}' on store '{schema.shortName}'"
      unless sf.kind == kind do
        throwErrorAt astx s!"Shief: field '{f}' does not have the type of prop '{k}'"
    pure (k, src)
  return { tableName := tblName, rowSchema := schema, rowVar, slotVar, parentSlotOffset := parentSlot,
           sig, props, events, stx }

private partial def lowerNode (r : Resolvers)
    (tableSchemas : Array (Name × StoreSchema))
    (node : ViewNode) (childPos : Nat) (isTemplateRoot : Bool)
    : LowerM (String × WalkNode) := do
  let st ← get
  let inFor := st.curForTable?.isSome
  match node with
  | .text val _ =>
    let nid ← allocNodeId
    return (escapeHtmlText val, { nodeId := nid, childPos, slotOffset := none, events := #[], initOps := #[], children := #[] })

  | .splice expr stx =>
    let nid ← allocNodeId
    let slot ← allocSlotOffset
    if inFor then
      let sf ← expectRowField stx expr
      let bfIdx ← internBatchField sf
      let (initOp, rfbKind) ←
        match sf.kind with
        | .u32 | .i32 => pure (RowInitOp.setTextU32 bfIdx, RowFieldBindingKind.textU32)
        | .u64  => pure (RowInitOp.setTextU64 bfIdx, RowFieldBindingKind.textU64)
        | .f64  => pure (RowInitOp.setTextF64 bfIdx, RowFieldBindingKind.textF64)
        | .str  => pure (RowInitOp.setTextStr bfIdx, RowFieldBindingKind.textStr)
        | .bool =>
          let tId ← internStr "true"
          let fId ← internStr "false"
          pure (RowInitOp.setTextBool bfIdx, RowFieldBindingKind.textBool tId fId)
      addRowFieldBinding { fieldName := sf.name, fieldKind := sf.kind, slotOffset := slot, kind := rfbKind }
      return (" ", { nodeId := nid, childPos, slotOffset := some slot, events := #[], initOps := #[initOp], children := #[] })
    else
      addShellBinding { slotOffset := slot, kind := .textSplice expr, stx }
      return (" ", { nodeId := nid, childPos, slotOffset := some slot, events := #[], initOps := #[], children := #[] })

  | .showNode cond children stx =>
    if inFor then
      throwErrorAt stx "Shief: <Show> inside <For> is not yet supported; use class:hidden on a row element"
    -- A single element child gets the binding itself; otherwise the children are wrapped
    -- (`<g>` in SVG, `<span style="display:contents">` in HTML).
    let wrapper : ViewNode :=
      if st.inSvg then .elem "g" #[] children stx
      else .elem "span" #[.staticAttr "style" "display:contents" stx] children stx
    let targetNode : ViewNode :=
      if children.size == 1 then
        match children[0]! with
        | .elem t .. => if t.front.isUpper then wrapper else children[0]!
        | _ => wrapper
      else wrapper
    let svgTarget := st.inSvg || (match targetNode with | .elem t .. => t == "svg" | _ => false)
    let (html, walk) ← lowerNode r tableSchemas targetNode childPos isTemplateRoot
    let slot ← ensureSlot walk.slotOffset
    if svgTarget then
      let d ← internStr "display"
      let n ← internStr "none"
      addShellBinding { slotOffset := slot, kind := .showSvg cond d n, stx }
    else
      let hiddenStrId ← internStr "hidden"
      addShellBinding { slotOffset := slot, kind := .showHidden cond hiddenStrId, stx }
    return (html, { walk with slotOffset := some slot })

  | .forNode _ _ _ _ fstx =>
    throwErrorAt fstx "Shief: <For> must be a direct child of a container element (e.g. <tbody> or <ul>)"

  | .elem tag attrs children stx =>
    if tag.front.isUpper then
      return ← lowerChild r tag attrs children childPos stx
    let nid ← allocNodeId
    let mut slot? : Option Nat := none
    -- Template roots always own handle 0 (row roots for keyed moves, component roots for unmount)
    if isTemplateRoot then
      slot? := some (← allocSlotOffset)
    let mut staticAttrStr := ""
    let mut events : Array (Nat × Nat) := #[]
    let mut initOps : Array RowInitOp := #[]

    for attr in attrs do
      match attr with
      | .staticAttr k v _ =>
        staticAttrStr := staticAttrStr ++ s!" {k}=\"{escapeHtmlAttr v}\""
      | .event evName expr astx =>
        let (idx, evTag) ← registerEvent r evName expr astx
        events := events.push (idx, evTag)
      | .toggleClass clsName expr astx =>
        let clsStrId ← internStr clsName
        let s ← ensureSlot slot?
        slot? := some s
        if inFor then
          let curTbl := (← get).curForTable?.getD .anonymous
          let curSlot := (← get).curSlotVar?.getD `slot
          if matchIsSelected? curTbl curSlot expr then
            modify fun st => { st with
              curSelection? := some {
                slotOffset := s, useToggle := true, activeStrId := clsStrId, inactiveStrId := 0
              }
            }
          else
            let sf ← expectRowField astx expr
            if sf.kind != .bool then
              throwErrorAt expr s!"Shief: class:{clsName} requires a Bool field, got '{sf.name}'"
            let bfIdx ← internBatchField sf
            initOps := initOps.push (.toggleClass clsStrId bfIdx)
            addRowFieldBinding { fieldName := sf.name, fieldKind := sf.kind, slotOffset := s, kind := .toggleClass clsStrId }
        else
          addShellBinding { slotOffset := s, kind := .toggleClass clsStrId expr, stx := astx }
      | .dynClass expr astx =>
        let s ← ensureSlot slot?
        slot? := some s
        if inFor then
          let curTbl := (← get).curForTable?.getD .anonymous
          let curSlot := (← get).curSlotVar?.getD `slot
          match matchIfStrLit? expr with
          | some (cond, trueStr, falseStr) =>
            if matchIsSelected? curTbl curSlot cond then
              let tId ← internStr trueStr
              let fId ← internStr falseStr
              modify fun st => { st with
                curSelection? := some {
                  slotOffset := s, useToggle := false, activeStrId := tId, inactiveStrId := fId
                }
              }
            else
              throwErrorAt expr s!"Shief: dynamic class inside <For> currently supports '{curTbl}.isSelected {curSlot}'; for row Bool fields use class:<name>"
          | none =>
            throwErrorAt expr s!"Shief: dynamic class inside <For> must use '{curTbl}.isSelected {curSlot}' or class:<name>"
        else
          match matchIfStrLit? expr with
          | some (cond, trueStr, falseStr) =>
            let tId ← internStr trueStr
            let fId ← internStr falseStr
            addShellBinding { slotOffset := s, kind := .dynClassIf cond tId fId, stx := astx }
          | none =>
            let clsAttrId ← internStr "class"
            addShellBinding { slotOffset := s, kind := .dynClassStr expr clsAttrId, stx := astx }
      | .dynProp propName expr astx =>
        let s ← ensureSlot slot?
        slot? := some s
        if inFor then
          let sf ← expectRowField astx expr
          let bfIdx ← internBatchField sf
          if propName == "value" then
            if sf.kind != .str then
              throwErrorAt expr s!"Shief: prop:value requires a String field, got '{sf.name}'"
            initOps := initOps.push (.setInputValue bfIdx)
            addRowFieldBinding { fieldName := sf.name, fieldKind := sf.kind, slotOffset := s, kind := .propValue }
          else
            if sf.kind != .bool then
              throwErrorAt expr s!"Shief: prop:{propName} requires a Bool field, got '{sf.name}'"
            let pId ← internStr propName
            initOps := initOps.push (.setPropBool pId bfIdx)
            addRowFieldBinding { fieldName := sf.name, fieldKind := sf.kind, slotOffset := s, kind := .propBool pId }
        else
          if propName == "value" then
            addShellBinding { slotOffset := s, kind := .propValue expr, stx := astx }
          else
            let pId ← internStr propName
            addShellBinding { slotOffset := s, kind := .propBool pId expr, stx := astx }
      | .dynAttr "ref" expr astx =>
        unless expr.raw.isIdent do
          throwErrorAt expr "Shief: ref takes a name, as in ref=\{canvas}"
        let x := expr.raw.getId
        if inFor then
          throwErrorAt astx "Shief: ref inside <For> rows is not supported; render a component per row instead"
        let s ← ensureSlot slot?
        slot? := some s
        modify fun st => { st with refs := st.refs.push (x, s) }
      | .dynAttr attrName expr astx =>
        let attrId ← internStr attrName
        let s ← ensureSlot slot?
        slot? := some s
        if inFor then
          let sf ← expectRowField astx expr
          if sf.kind != .str then
            throwErrorAt expr s!"Shief: dynamic attribute '{attrName}' requires a String field, got '{sf.name}'"
          let bfIdx ← internBatchField sf
          initOps := initOps.push (.setAttrStr attrId bfIdx)
          addRowFieldBinding { fieldName := sf.name, fieldKind := sf.kind, slotOffset := s, kind := .dynAttr attrId }
        else
          addShellBinding { slotOffset := s, kind := .dynAttr attrId expr, stx := astx }
      | .styleProp propName expr astx =>
        if inFor then
          throwErrorAt astx "Shief: style: bindings inside <For> rows are not supported; render a component per row instead"
        let pId ← internStr propName
        let s ← ensureSlot slot?
        slot? := some s
        addShellBinding { slotOffset := s, kind := .styleProp pId expr, stx := astx }

    -- Check if this element is a `<For>` container!
    let hasForChild := children.any (fun c => match c with | .forNode .. => true | _ => false)
    if hasForChild then
      if inFor then
        throwErrorAt stx "Shief: nested <For> inside <For> is not supported"
      if children.size != 1 then
        throwErrorAt stx "Shief: <For> must be the sole child of its container element (e.g. <tbody> or <ul>)"
      match children[0]! with
      | .forNode tblName rowVar slotVar forChildren fstx =>
        let some (_, rowSchema) := tableSchemas.find? (fun p => p.1 == tblName)
          | throwErrorAt fstx s!"Shief: <For> references undeclared table '{tblName}'"
        if forChildren.size != 1 then
          throwErrorAt fstx "Shief: <For> body must have exactly one root element (e.g. <tr> or <li>)"
        let rowRootNode := forChildren[0]!
        match rowRootNode with
        | .elem .. => pure ()
        | _ => throwErrorAt fstx "Shief: <For> body root must be an HTML element (e.g. <tr> or <li>) or a component"

        let parentSlot ← ensureSlot slot?
        slot? := some parentSlot
        if let .elem ctag cattrs cchildren cstx := rowRootNode then
          if ctag.front.isUpper then
            let cl ← lowerCompList r tblName rowSchema rowVar slotVar ctag cattrs cchildren parentSlot cstx
            modify fun st => { st with compLists := st.compLists.push cl }
            let html := s!"<{tag}{staticAttrStr}></{tag}>"
            return (html, { nodeId := nid, childPos, slotOffset := slot?, events, initOps, children := #[] })

        -- Save shell template scratch state and lower `<For>` row template cleanly
        let saved ← get
        let tmplId := saved.nextTmplId
        set { saved with
          nextTmplId     := tmplId + 1
          nextNodeId     := 0
          nextSlotOffset := 0
          curForTable?   := some tblName
          curRowSchema?  := some rowSchema
          curRowVar?     := some rowVar
          curSlotVar?    := some slotVar
          curBatchFields := #[]
          curFieldBinds  := #[]
          curSelection?  := none
        }
        let rowSvg := tag == "svg" || saved.inSvg
        modify fun st => { st with inSvg := rowSvg }
        let (rowHtml, rowWalk) ← lowerNode r tableSchemas rowRootNode 0 true
        let afterRow ← get
        let rowTmpl : CompiledTemplate := {
          id := tmplId, html := rowHtml, stride := afterRow.nextSlotOffset, root := rowWalk
          svg := rowSvg
        }
        let compiledFor : CompiledForLoop := {
          tableName        := tblName
          rowSchema        := rowSchema
          rowVar           := rowVar
          slotVar          := slotVar
          parentSlotOffset := parentSlot
          tmpl             := rowTmpl
          batchFields      := afterRow.curBatchFields
          fieldBindings    := afterRow.curFieldBinds
          selection?       := afterRow.curSelection?
        }
        -- Restore shell template scratch state while preserving global tables
        set { afterRow with
          forLoops       := afterRow.forLoops.push compiledFor
          inSvg          := saved.inSvg
          nextNodeId     := saved.nextNodeId
          nextSlotOffset := saved.nextSlotOffset
          curForTable?   := none
          curRowSchema?  := none
          curRowVar?     := none
          curSlotVar?    := none
          curBatchFields := #[]
          curFieldBinds  := #[]
          curSelection?  := none
        }
        let html := s!"<{tag}{staticAttrStr}></{tag}>"
        return (html, { nodeId := nid, childPos, slotOffset := slot?, events, initOps, children := #[] })
      | _ => throwErrorAt stx "Shief: internal error lowering <For>"
    else
      -- Normal element children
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
      return (html, { nodeId := nid, childPos, slotOffset := slot?, events, initOps, children := walkChildren })

def lowerView (r : Resolvers) (tableSchemas : Array (Name × StoreSchema))
    (rootNode : ViewNode) : CommandElabM CompiledView := do
  match rootNode with
  | .elem tag .. => if tag.front.isUpper then
      throwErrorAt rootNode.stx "Shief: a view's root must be an HTML element, not a component"
  | _ => pure ()
  let rootSvg := match rootNode with
    | .elem tag .. => isSvgOnlyTag tag
    | _ => false
  let ((shellHtml, shellWalk), st) ← (lowerNode r tableSchemas rootNode 0 true).run { inSvg := rootSvg }
  let shellTmpl : CompiledTemplate := {
    id := 0, html := shellHtml, stride := st.nextSlotOffset, root := shellWalk, svg := rootSvg
  }
  return {
    strings         := st.strings
    events          := st.events
    refs            := st.refs
    handlers        := st.handlers
    shellTmpl       := shellTmpl
    shellBindings   := st.shellBindings
    forLoops        := st.forLoops
    children        := st.children
    compLists       := st.compLists
  }

end Shief.Compiler
