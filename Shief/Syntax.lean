declare_syntax_cat shiefTagName
syntax ident : shiefTagName
syntax "table" : shiefTagName
syntax "section" : shiefTagName
syntax "open" : shiefTagName
syntax "variable" : shiefTagName

declare_syntax_cat shiefAttrSeg
syntax ident : shiefAttrSeg
syntax "class" : shiefAttrSeg
syntax "for" : shiefAttrSeg
syntax "action" : shiefAttrSeg
syntax "open" : shiefAttrSeg
syntax "from" : shiefAttrSeg
syntax "in" : shiefAttrSeg
syntax "end" : shiefAttrSeg
syntax "match" : shiefAttrSeg
syntax "table" : shiefAttrSeg
syntax "section" : shiefAttrSeg

declare_syntax_cat shiefAttrName
syntax sepBy1(shiefAttrSeg, "-") : shiefAttrName

declare_syntax_cat shiefViewAttr
syntax shiefAttrName "=" str : shiefViewAttr
syntax shiefAttrName "=" "{" term "}" : shiefViewAttr
syntax shiefAttrName ":" shiefAttrName "=" "{" term "}" : shiefViewAttr

declare_syntax_cat shiefViewNode
syntax str : shiefViewNode
syntax "{" term "}" : shiefViewNode
syntax "<" &"Show" &"when" "=" "{" term "}" ">" shiefViewNode* "</" &"Show" ">" : shiefViewNode
syntax "<" &"For" &"each" "=" "{" term "}" (&"key" "=" "{" term "}")? &"as" "=" ident ">" shiefViewNode* "</" &"For" ">" : shiefViewNode
syntax "<" shiefTagName shiefViewAttr* "/>" : shiefViewNode
syntax "<" shiefTagName shiefViewAttr* ">" shiefViewNode* "</" shiefTagName ">" : shiefViewNode

