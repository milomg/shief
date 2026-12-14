/-!
# Template layout

A view's static part (tags, static attributes, text) becomes one HTML string, cloned on mount; its
dynamic parts ("holes") are addressed by slot. The `html!` macro (`Shief/Html.lean`) runs this walk at
compile time, its holes carrying syntax.
-/

namespace Shief.Template

/-- What a hole does to the layout. -/
inductive Kind where
  /-- Writes its node: a text node in child position, an attribute or property on an element. -/
  | bind
  | on (event : String)
  /-- A region mounted at a comment anchor, or into its element when it is the only child. -/
  | list

inductive Node (h : Type) where
  | el (tag : String) (attrs : Array (String × String)) (holes : Array h) (kids : Array (Node h))
  | str (s : String)
  | hole (h : h)

instance {h : Type} : Inhabited (Node h) := ⟨.str ""⟩

structure Shape (h : Type) where
  html   : String := ""
  /-- Nodes an instance holds: slot 0 is its first node, then every node with a hole, by tree-order index. -/
  need   : Array UInt32 := #[]
  /-- (slot, event, handler): handlers are numbered by their order among the holes. -/
  events : Array (UInt32 × String × UInt32) := #[]
  /-- Every hole with its node's slot, in tree order. -/
  holes  : Array (UInt32 × h) := #[]
  pre    : UInt32 := 0
  ons    : UInt32 := 0
  /-- The parser would merge a text node into one before it, so they get a comment between. -/
  afterText : Bool := false
  /-- The host parses the template inside an `<svg>`. -/
  svg    : Bool := false
  /-- Slots of lists that are their element's only child: they mount into it, with no anchor. -/
  parents : Array UInt32 := #[]
  /-- Slots of lists at the top level of a template of several nodes: what they mount is a sibling of the
  instance's nodes, not inside one, so it links its events' route up to the anchor. -/
  links  : Array UInt32 := #[]

def esc (s : String) : String :=
  s.foldl (init := "") fun acc c => match c with
    | '&' => acc ++ "&amp;" | '<' => acc ++ "&lt;" | '"' => acc ++ "&quot;" | c => acc.push c

def voidTags : List String :=
  ["area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "param", "source", "track", "wbr"]

/-- Tags that only exist in SVG: a template rooted at one is SVG. -/
def svgTags : List String :=
  ["g", "path", "rect", "circle", "ellipse", "line", "polyline", "polygon", "text", "tspan", "defs", "use",
   "marker", "foreignObject", "clipPath", "linearGradient", "radialGradient", "stop", "pattern", "mask", "symbol", "image"]

namespace Shape
variable {h : Type} (kind : h → Kind)

/-- The slot of node `pre`. A node's holes are added together, so only the last can be it. -/
def slot (a : Shape h) (pre : UInt32) : Shape h × UInt32 :=
  if a.need.back? == some pre then (a, a.need.size.toUInt32 - 1)
  else ({ a with need := a.need.push pre }, a.need.size.toUInt32)

def add (a : Shape h) (pre : UInt32) (x : h) : Shape h :=
  let (a, k) := a.slot pre
  let a := { a with holes := a.holes.push (k, x) }
  match kind x with
  | .on ev => { a with events := a.events.push (k, ev, a.ons), ons := a.ons + 1 }
  | _ => a

/-- A comment before a text node that follows one. -/
def sep (a : Shape h) : Shape h :=
  if a.afterText then { a with html := a.html ++ "<!---->", pre := a.pre + 1, afterText := false } else a

def node (a : Shape h) (html : String) (isText : Bool) : Shape h :=
  { a with html := a.html ++ html, pre := a.pre + 1, afterText := isText }

/-- Walks node `n`; `first` gives it slot 0 (it is the template's first node), `top` says it is at the top level
of a template of several nodes. -/
partial def walk (first top : Bool) : Node h → Shape h → Shape h
  | .str s, a => if s.isEmpty then a else
    let a := a.sep
    (if first then (a.slot a.pre).1 else a).node (esc s) true
  | .hole x, a => match kind x with
    | .bind =>
      let a := a.sep
      (a.add kind a.pre x).node " " true
    | .list =>
      let (a, k) := a.slot a.pre
      let a := if top then { a with links := a.links.push k } else a
      (a.add kind a.pre x).node "<!---->" false
    | .on _ => a
  | .el tag attrs holes kids, a => Id.run do
    let me := a.pre
    let mut a := a.node ("<" ++ tag) false
    if first then a := (a.slot me).1
    for (k, v) in attrs do a := { a with html := a.html ++ " " ++ k ++ "=\"" ++ esc v ++ "\"" }
    for x in holes do a := a.add kind me x
    a := { a with html := a.html ++ ">" }
    if voidTags.contains tag then return a
    if let #[.hole x] := kids then
      if let .list := kind x then
        let (a', k) := a.slot me
        a := a'.add kind me x
        return { a with html := a.html ++ "</" ++ tag ++ ">", afterText := false, parents := a.parents.push k }
    for k in kids do a := walk false false k a
    return { a with html := a.html ++ "</" ++ tag ++ ">", afterText := false }

end Shape

/-- Whether `n` is a region (a list, `<Show>`, `<Match>`, `<Mount>`), which has no node of its own before its anchor. -/
def Node.isRegion {h : Type} (kind : h → Kind) : Node h → Bool
  | .hole x => (match kind x with | .list => true | _ => false)
  | _ => false

/-- The layout of a template made of `kids`. One element is the common case. Anything else is a run of sibling
nodes ("fragment"), an instance covering them from first to last: the last is static (a region mounts before its
anchor), and so is the first, unless the template is empty or starts with a region: then it starts with a
marker comment, so that there is a node to mount before. When `inSvg` holds, the template is parsed inside an
`<svg>` on the host (unless it is one `<svg>` element). -/
def Node.shape {h : Type} (kind : h → Kind) (kids : Array (Node h)) (inSvg : Bool := false) : Shape h :=
  let kids := kids.filter (fun | .str s => !s.isEmpty | _ => true)
  match kids with
  | #[n@(.el tag ..)] => { Shape.walk kind true false n {} with svg := (inSvg && tag != "svg") || svgTags.contains tag }
  | _ =>
    let lead := (kids[0]?.map (·.isRegion kind)).getD true
    let a : Shape h := if lead then (({} : Shape h).slot 0).1.node "<!---->" false else {}
    let a := kids.zipIdx.foldl (init := a) fun a (n, i) => Shape.walk kind (i == 0 && !lead) true n a
    { a with svg := inSvg || kids.any fun | .el tag .. => svgTags.contains tag | _ => false }

end Shief.Template
