import Shief.Template

namespace Shief.Template

private def headings : List String := ["h1", "h2", "h3", "h4", "h5", "h6"]

private def blocks : List String := headings ++
  ["address", "article", "aside", "blockquote", "center", "details", "dialog", "dir", "div", "dl", "fieldset",
   "figcaption", "figure", "footer", "header", "hgroup", "main", "menu", "nav", "ol", "p", "search", "section",
   "summary", "ul", "pre", "listing", "form", "table", "xmp", "hr", "li", "dd", "dt"]

/-- HTML tags that break out of `<svg>` or `<math>` foreign content. -/
private def htmlOnly : List String := headings ++
  ["b", "big", "blockquote", "body", "center", "code", "dd", "div", "dl", "dt", "em", "head", "i", "li", "listing",
   "menu", "nobr", "ol", "p", "pre", "ruby", "s", "small", "span", "strong", "strike", "sub", "sup", "table", "tt",
   "u", "ul", "var"]

private def metaTags : List String := ["script", "style", "template"]

private def tableContainers : List (String × List String) :=
  [("table", ["caption", "colgroup", "thead", "tbody", "tfoot"] ++ metaTags),
   ("tbody", "tr" :: metaTags),
   ("thead", "tr" :: metaTags),
   ("tfoot", "tr" :: metaTags),
   ("tr", "td" :: "th" :: metaTags),
   ("colgroup", ["col", "template"])]

private def cells : List String := ["td", "th", "caption"]
private def scopeTags : List String := cells ++ ["applet", "marquee", "object", "table", "select"]

private inductive Frame where
  | root
  | topTable (part : String) -- implicit template table context ("table", "tbody", "tr")
  | html (tag : String)
  | foreign (tag : String)   -- "svg" or "math"
  | integration              -- HTML integration point inside <svg>/<math>
  deriving BEq

private def Frame.tag : Frame → String
  | .html t | .foreign t | .topTable t => t
  | .root | .integration => ""

private def Frame.isScope : Frame → Bool
  | .integration => true
  | .html t => scopeTags.contains t
  | _ => false

private def Frame.isListScope : Frame → Bool
  | .integration => true
  | .html t => t == "button" || scopeTags.contains t || (blocks.contains t && !["address", "dialog", "div", "p"].contains t)
  | _ => false

private def Frame.isIn (tags : List String) : Frame → Bool
  | .html t => tags.contains t
  | _ => false

private structure CloseRule where
  tags   : List String
  closes : List String
  stopAt : Frame → Bool
  fix    : String

private def closeRules : List CloseRule :=
  let apart := "put them side by side"
  [{ tags := blocks, closes := ["p"], stopAt := fun f => f.isScope || f == .html "button", fix := "make the <p> a <div>" },
   { tags := headings, closes := headings, stopAt := fun _ => true, fix := apart },
   { tags := ["li"], closes := ["li"], stopAt := Frame.isListScope, fix := "put it in its own <ul>" },
   { tags := ["dd", "dt"], closes := ["dd", "dt"], stopAt := Frame.isListScope, fix := "put it in its own <dl>" },
   { tags := ["a"], closes := ["a"], stopAt := Frame.isIn (cells ++ ["applet", "marquee", "object"]), fix := apart },
   { tags := ["button"], closes := ["button"], stopAt := Frame.isScope, fix := apart },
   { tags := ["nobr"], closes := ["nobr"], stopAt := Frame.isScope, fix := apart },
   { tags := ["form"], closes := ["form"], stopAt := fun _ => false, fix := apart },
   { tags := ["option", "optgroup"], closes := ["option"], stopAt := fun _ => true, fix := apart }]

/-- The parser context a template's top level starts in (WHATWG 13.2.6 "in template"). -/
private def topFrame {h : Type} (svg : Bool) (kids : Array (Node h)) : Frame :=
  if svg then .foreign "svg"
  else (kids.findSome? fun
    | .el _ tag .. => match tag.toLower with
      | "caption" | "colgroup" | "tbody" | "thead" | "tfoot" => some (.topTable "table")
      | "tr" => some (.topTable "tbody")
      | "td" | "th" => some (.topTable "tr")
      | "col" => some (.html "colgroup")
      | "link" | "meta" | "script" | "style" | "template" => none
      | _ => some .root
    | _ => none).getD .root

private def allowedChildren? (stack : List Frame) : Option (List String) :=
  let parent := stack.headD .root
  if stack.contains (.html "select") then
    match parent with
    | .html "select"   => some ["option", "optgroup", "hr", "script", "template"]
    | .html "optgroup" => some ["option", "script", "template"]
    | .html "option"   => some ["script", "template"]
    | _ => none
  else
    match parent with
    | .html p => tableContainers.findSome? fun (q, ts) => if q == p then some ts else none
    | _ => none

private def requiredParents (tag : String) : List String :=
  if metaTags.contains tag then []
  else tableContainers.filterMap fun (q, ts) => if ts.contains tag then some q else none

private def isIntegrationPoint (foreignTag childTag : String) : Bool :=
  if foreignTag == "svg" then ["foreignobject", "desc", "title"].contains childTag
  else ["mi", "mo", "mn", "ms", "mtext"].contains childTag

private def isRawTextOnly (tag : String) : Bool :=
  ["script", "style", "xmp", "iframe", "noembed", "noframes", "noscript"].contains tag

private def checkRuby (ref : Lean.Syntax) (tag t : String) (stack : List Frame) : Lean.MacroM Unit := do
  unless ["rb", "rt", "rtc", "rp"].contains t do return
  unless (stack.takeWhile (!·.isScope)).contains (.html "ruby") do return
  let .html p := stack.headD .root | return
  if ["dd", "dt", "li", "optgroup", "option", "p", "rb", "rp", "rt", "rtc"].contains p
      && !(p == "rtc" && (t == "rt" || t == "rp")) then
    Lean.Macro.throwErrorAt ref s!"html!: <{tag}> cannot be directly in <{p}>, which it would close: put them side by side"

private partial def checkUnder {h : Type} (kind : h → Kind) (ref : Lean.Syntax)
    (stack : List Frame) (kids : Array (Node h)) : Lean.MacroM Unit := do
  let parent := stack.headD .root
  let inSelect := stack.contains (.html "select")
  let allowed? := allowedChildren? stack
  for kid in kids do match kid with
  | .hole _ => pure ()
  | .str s =>
    if let some allowed := allowed? then
      if !inSelect && !s.all [' ', '\t', '\n'].contains then
        Lean.Macro.throwErrorAt ref
          s!"html!: text cannot be directly in <{parent.tag}>, which holds <{">, <".intercalate allowed}>"
  | .el ref tag attrs _ kids =>
    let t := tag.toLower
    let kids := kids.filter (!·.isEmpty)
    let reject (cond : Bool) (msg : String) : Lean.MacroM Unit :=
      if cond then Lean.Macro.throwErrorAt ref s!"html!: <{tag}> {msg}" else pure ()
    let void := voidTags.contains t
    if let .foreign p := parent then
      let hasFontAttr := attrs.any fun (k, _) => ["color", "face", "size"].contains k.toLower
      reject (void || htmlOnly.contains t || (t == "font" && hasFontAttr))
        s!"cannot be in <{p}>, which it would end: put it in a <foreignObject>"
      let next := if isIntegrationPoint p t then .integration else .foreign p
      checkUnder kind ref (next :: stack) kids
    else
      reject (["html", "head", "body", "frame", "frameset", "plaintext"].contains t)
        "cannot be in a view: use a <div>"
      let fixed := if kids.back?.any (·.isRegion kind) then kids.pop else kids
      reject ((void && !kids.isEmpty) || (!fixed.isEmpty && ["image", "keygen", "basefont", "bgsound", "template"].contains t))
        "cannot have content"
      let raw := isRawTextOnly t
      reject ((raw || t == "textarea" || t == "title") && !(fixed.size ≤ 1 && fixed.all fun
          | .str s => !raw || esc s == s
          | .el .. => false
          | n => !n.isRegion kind))
        "holds only text: write all of it as one {…}"
      let parents := requiredParents t
      reject (!parents.isEmpty && !parents.any fun q => parent == .html q || parent == .topTable q)
        s!"must be directly in <{"> or <".intercalate parents}>"
      if let some allowed := allowed? then
        let isHiddenInput := t == "input" && attrs.any fun (k, v) => k.toLower == "type" && v.toLower == "hidden"
        let okInTable := allowed.contains "style" && ((t == "form" && fixed.isEmpty) || isHiddenInput)
        reject (!allowed.contains t && !okInTable)
          s!"cannot be directly in <{parent.tag}>, which holds <{">, <".intercalate allowed}>"
      let inTopTable := (stack.find? fun | .html u => cells.contains u | .topTable _ => true | _ => false)
        |>.any fun | .topTable _ => true | _ => false
      reject (((t == "form" && !fixed.isEmpty) || t == "table") && inTopTable)
        "cannot be at the top of a view that starts with a table part: put it in a cell"
      checkRuby ref tag t stack
      for rule in closeRules do
        if rule.tags.contains t then
          if let some ancestor := stack.find? fun f => f.isIn rule.closes || rule.stopAt f then
            reject (ancestor.isIn rule.closes)
              s!"cannot be in <{ancestor.tag}>, which it would close: {rule.fix}"
      let next := if t == "svg" || t == "math" then .foreign t else .html t
      checkUnder kind ref (next :: stack) kids

/-- Rejects nesting that the HTML parser (WHATWG 13.2.6) turns into a different tree than `Shape.walk` numbers. -/
def Node.check {h : Type} (kind : h → Kind) (ref : Lean.Syntax) (svg : Bool) (kids : Array (Node h)) : Lean.MacroM Unit :=
  checkUnder kind ref [topFrame svg kids] kids

end Shief.Template
