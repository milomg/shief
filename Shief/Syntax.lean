/-!
# View syntax

The HTML-like syntax of `html!` views (`Shief/Html.lean`).
-/

declare_syntax_cat shiefTagName
syntax ident : shiefTagName
syntax "table" : shiefTagName
syntax "section" : shiefTagName
syntax "open" : shiefTagName
syntax "variable" : shiefTagName

declare_syntax_cat shiefAttrName
syntax ident : shiefAttrName
syntax ident "-" ident : shiefAttrName
syntax ident "-" ident "-" ident : shiefAttrName
syntax ident "-" ident "-" ident "-" ident : shiefAttrName
syntax "class" : shiefAttrName
syntax "for" : shiefAttrName
syntax "action" : shiefAttrName
syntax "open" : shiefAttrName
syntax "from" : shiefAttrName
syntax "in" : shiefAttrName
syntax "end" : shiefAttrName
syntax "match" : shiefAttrName
syntax "table" : shiefAttrName
syntax "section" : shiefAttrName

declare_syntax_cat shiefViewAttr
syntax shiefAttrName "=" str : shiefViewAttr
syntax shiefAttrName "=" "{" term "}" : shiefViewAttr
syntax shiefAttrName ":" shiefAttrName "=" "{" term "}" : shiefViewAttr

declare_syntax_cat shiefViewNode
syntax str : shiefViewNode
syntax "{" term "}" : shiefViewNode
syntax "<" &"Show" &"when" "=" "{" term "}" ">" shiefViewNode* "</" &"Show" ">" : shiefViewNode
/-- A list: rows keyed by `key`, which may use the row's name; without one, by position. -/
syntax "<" &"For" &"each" "=" "{" term "}" (&"key" "=" "{" term "}")? &"as" "=" ident ">" shiefViewNode* "</" &"For" ">" : shiefViewNode
syntax "<" shiefTagName shiefViewAttr* "/>" : shiefViewNode
syntax "<" shiefTagName shiefViewAttr* ">" shiefViewNode* "</" shiefTagName ">" : shiefViewNode
