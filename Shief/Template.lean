namespace Shief.Template

inductive Kind where
  | bind
  | on (event : String)
  | list

inductive Node (h : Type) where
  | el (ref : Lean.Syntax) (tag : String) (attrs : Array (String × String)) (holes : Array h) (kids : Array (Node h))
  | str (s : String)
  | hole (h : h)

instance {h : Type} : Inhabited (Node h) := ⟨.str ""⟩

structure Shape (h : Type) where
  html   : String := ""
  need   : Array UInt32 := #[]
  events : Array (UInt32 × String) := #[]
  holes  : Array (UInt32 × h) := #[]
  pre    : UInt32 := 0
  afterText : Bool := false
  svg    : Bool := false
  parents : Array UInt32 := #[]
  links  : Array UInt32 := #[]

def esc (s : String) : String :=
  s.foldl (init := "") fun acc c => match c with
    | '&' => acc ++ "&amp;" | '<' => acc ++ "&lt;" | '"' => acc ++ "&quot;"
    | c => if c < ' ' && c != '\n' && c != '\t' then acc ++ s!"&#{c.toNat};" else acc.push c

def voidTags : List String :=
  ["area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "param", "source", "track", "wbr"]

def svgTags : List String :=
  ["g", "path", "rect", "circle", "ellipse", "line", "polyline", "polygon", "text", "tspan", "defs", "use",
   "marker", "foreignObject", "clipPath", "linearGradient", "radialGradient", "stop", "pattern", "mask", "symbol", "image"]

def Node.isEmpty {h : Type} : Node h → Bool
  | .str s => s.isEmpty
  | _ => false

namespace Shape
variable {h : Type} (kind : h → Kind)

def slot (a : Shape h) (pre : UInt32) : Shape h × UInt32 :=
  if a.need.back? == some pre then (a, a.need.size.toUInt32 - 1)
  else ({ a with need := a.need.push pre }, a.need.size.toUInt32)

def add (a : Shape h) (pre : UInt32) (x : h) : Shape h :=
  let (a, k) := a.slot pre
  let a := { a with holes := a.holes.push (k, x) }
  match kind x with
  | .on ev => { a with events := a.events.push (k, ev) }
  | _ => a

def sep (a : Shape h) : Shape h :=
  if a.afterText then { a with html := a.html ++ "<!---->", pre := a.pre + 1, afterText := false } else a

def node (a : Shape h) (html : String) (isText : Bool) : Shape h :=
  { a with html := a.html ++ html, pre := a.pre + 1, afterText := isText }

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
  | .el _ tag attrs holes kids, a => Id.run do
    let me := a.pre
    let mut a := a.node ("<" ++ tag) false
    if first then a := (a.slot me).1
    for (k, v) in attrs do a := { a with html := a.html ++ " " ++ k ++ "=\"" ++ esc v ++ "\"" }
    for x in holes do a := a.add kind me x
    a := { a with html := a.html ++ ">" }
    if voidTags.contains tag.toLower then return a
    let kids := kids.filter (!·.isEmpty)
    if ["pre", "listing", "textarea"].contains tag.toLower then
      if let some (Node.str s) := kids[0]? then if s.startsWith "\n" then a := { a with html := a.html ++ "\n" }
    let tailList : Option h := match kids.back? with
      | some (.hole x) => match kind x with | .list => some x | _ => none
      | _ => none
    match tailList with
    | some x =>
      let (a', meSlot) := a.slot me
      a := a'
      for i in [0:kids.size - 1] do a := walk false false kids[i]! a
      a := { a with holes := a.holes.push (meSlot, x), parents := a.parents.push meSlot }
    | none =>
      for k in kids do a := walk false false k a
    return { a with html := a.html ++ "</" ++ tag ++ ">", afterText := false }

end Shape

def Node.isRegion {h : Type} (kind : h → Kind) : Node h → Bool
  | .hole x => (match kind x with | .list => true | _ => false)
  | _ => false

def Node.shape {h : Type} (kind : h → Kind) (kids : Array (Node h)) (inSvg : Bool := false) : Shape h :=
  let kids := kids.filter (!·.isEmpty)
  match kids with
  | #[n@(.el _ tag ..)] => { Shape.walk kind true false n {} with svg := (inSvg && tag != "svg") || svgTags.contains tag }
  | _ =>
    let lead := (kids[0]?.map (·.isRegion kind)).getD true
    let a : Shape h := if lead then (({} : Shape h).slot 0).1.node "<!---->" false else {}
    let a := kids.zipIdx.foldl (init := a) fun a (n, i) => Shape.walk kind (i == 0 && !lead) true n a
    { a with svg := inSvg || kids.any fun | .el _ tag .. => svgTags.contains tag | _ => false }

end Shief.Template

