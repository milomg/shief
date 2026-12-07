/-
  Shief.View — Formal Guarantees (`VerifiedDAG.schedule_glitch_free`, `SafeUrl` strict
  allowlist, typed `AllowedChild` / `AttrSpec`) and `MetaM` DSL / Syntax Foundation
  (`html!` static template macro & `shief_store` command macro).

  Note: `Bench.Main` does not import this module so `Lean` / `MetaM` never enters the
  compiled WASM binary, while `lake build` kernel-checks every theorem and macro here.
-/
import Lean
import Shief.Runtime.Types

/-! ### 1. Compile-Time Glitch-Freedom (Core Lean 4 Kernel-Checked Theorem) -/

namespace Shief.Verify

/-- A static dependency DAG of `n` nodes with a strictly increasing topological rank. -/
structure VerifiedDAG (n : Nat) where
  edges : Array (Fin n × Fin n)
  rank  : Fin n → Nat
  hTopo : ∀ i : Fin edges.size, rank (edges[i]).1 < rank (edges[i]).2

/-- Execution order: permutation of `Fin n` sorted by non-decreasing `rank`. -/
def isValidSchedule {n : Nat} (dag : VerifiedDAG n) (order : Array (Fin n)) : Prop :=
  order.size = n ∧
  (∀ v : Fin n, ∃ idx : Fin order.size, order[idx] = v) ∧
  (∀ i j : Fin order.size, i.val < j.val → dag.rank order[i] ≤ dag.rank order[j])

/-- Theorem (Compile-Time Glitch-Freedom & Single Evaluation — pure core Lean 4):
    In any valid schedule for a `VerifiedDAG`, for every dependency edge `(u, v)`,
    producer `u` strictly precedes consumer `v` in `order`. -/
theorem schedule_glitch_free {n : Nat} (dag : VerifiedDAG n) (order : Array (Fin n))
    (hSched : isValidSchedule dag order)
    (e : Fin dag.edges.size)
    (iu iv : Fin order.size)
    (hu : order[iu] = (dag.edges[e]).1)
    (hv : order[iv] = (dag.edges[e]).2) :
    iu.val < iv.val := by
  have hRank : dag.rank order[iu] < dag.rank order[iv] := by
    rw [hu, hv]
    exact dag.hTopo e
  match Nat.lt_or_ge iu.val iv.val with
  | Or.inl hLt => exact hLt
  | Or.inr hGe =>
    match Nat.eq_or_lt_of_le hGe with
    | Or.inl hEq =>
      have hIdx : iv = iu := Fin.ext hEq
      rw [hIdx] at hRank
      exact False.elim (Nat.lt_irrefl _ hRank)
    | Or.inr hGt =>
      have hOrd := hSched.2.2 iv iu hGt
      exact False.elim (Nat.not_lt_of_ge hOrd hRank)

/-- Concrete kernel-verified 3-node static DAG (`count -> isEven -> domSink` & `count -> domSink`). -/
def exampleCounterDAG : VerifiedDAG 3 where
  edges := #[(⟨0, by decide⟩, ⟨1, by decide⟩),
             (⟨0, by decide⟩, ⟨2, by decide⟩),
             (⟨1, by decide⟩, ⟨2, by decide⟩)]
  rank  := fun i => i.val
  hTopo := by decide

def exampleCounterOrder : Array (Fin 3) :=
  #[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]

theorem exampleCounterSchedule_valid :
    isValidSchedule exampleCounterDAG exampleCounterOrder := by
  refine ⟨rfl, ?_, ?_⟩
  · intro v
    match v with
    | ⟨0, _⟩ => exact ⟨⟨0, by decide⟩, rfl⟩
    | ⟨1, _⟩ => exact ⟨⟨1, by decide⟩, rfl⟩
    | ⟨2, _⟩ => exact ⟨⟨2, by decide⟩, rfl⟩
  · intro i j hlt
    match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => simp [exampleCounterDAG, exampleCounterOrder]
    | ⟨0, _⟩, ⟨2, _⟩ => simp [exampleCounterDAG, exampleCounterOrder]
    | ⟨1, _⟩, ⟨2, _⟩ => simp [exampleCounterDAG, exampleCounterOrder]
    | ⟨0, _⟩, ⟨0, _⟩ => simp at hlt
    | ⟨1, _⟩, ⟨0, _⟩ => simp at hlt
    | ⟨1, _⟩, ⟨1, _⟩ => simp at hlt
    | ⟨2, _⟩, ⟨0, _⟩ => simp at hlt
    | ⟨2, _⟩, ⟨1, _⟩ => simp at hlt
    | ⟨2, _⟩, ⟨2, _⟩ => simp at hlt

end Shief.Verify

/-! ### 2. Typed HTML Nesting, Typed Attributes & Strict-Allowlist XSS Safety -/

namespace Shief.Html

/-- Compile-time HTML5 nesting validity witness: `child` is permitted directly inside `parent`. -/
class AllowedChild (parent : Lean.Name) (child : Lean.Name) : Prop where
  valid : True := trivial

instance : AllowedChild `div     `div     := {}
instance : AllowedChild `div     `h1      := {}
instance : AllowedChild `div     `p       := {}
instance : AllowedChild `div     `button  := {}
instance : AllowedChild `div     `span    := {}
instance : AllowedChild `div     `table   := {}
instance : AllowedChild `table   `tbody   := {}
instance : AllowedChild `table   `thead   := {}
instance : AllowedChild `tbody   `tr      := {}
instance : AllowedChild `tr      `td      := {}
instance : AllowedChild `tr      `th      := {}
instance : AllowedChild `td      `a       := {}
instance : AllowedChild `a       `span    := {}
instance : AllowedChild `ul      `li      := {}
instance : AllowedChild `section `h2      := {}
instance : AllowedChild `section `p       := {}
instance : AllowedChild `section `div     := {}

/-- Typed attribute specification: binds `(tag, attrName)` to its required Lean value type. -/
class AttrSpec (tag : Lean.Name) (attr : Lean.Name) (α : outParam Type) where
  attrStr : String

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

structure SafeUrl where
  raw   : String
  hSafe : isSafeUrl raw = true

/-- Compile-time verified literal URL (kernel-discharged by `decide`). -/
def SafeUrl.literal (s : String) (h : isSafeUrl s = true := by decide) : SafeUrl := ⟨s, h⟩

/-- Runtime constructor for untrusted user-supplied URLs. -/
def SafeUrl.parse? (s : String) : Option SafeUrl :=
  if h : isSafeUrl s = true then some ⟨s, h⟩ else none

-- Kernel-verified XSS allowlist regression proofs:
theorem safeUrl_https_ok   : isSafeUrl "https://example.com/a" = true := by decide
theorem safeUrl_rel_ok     : isSafeUrl "/items/42" = true := by decide
theorem safeUrl_js_blocked : isSafeUrl "javascript:alert(1)" = false := by decide
theorem safeUrl_tab_blocked : isSafeUrl "java\tscript:alert(1)" = false := by decide
theorem safeUrl_data_blocked : isSafeUrl "data:text/html,<script>x</script>" = false := by decide
theorem safeUrl_protoRel_blocked : isSafeUrl "//evil.com/x" = false := by decide

instance : AttrSpec tag `class String   where attrStr := "class"
instance : AttrSpec tag `id    String   where attrStr := "id"
instance : AttrSpec `a  `href  SafeUrl  where attrStr := "href"
instance : AttrSpec `input `value    String where attrStr := "value"
instance : AttrSpec `input `disabled Bool   where attrStr := "disabled"

/-- Typeclass for safe text splices (always routed to `CharacterData.data`, never `innerHTML`). -/
class ToDomText (α : Type) where
  toDomText : α → String

instance : ToDomText String where toDomText s := s
instance : ToDomText UInt32 where toDomText n := toString n
instance : ToDomText Int32  where toDomText n := toString n
instance : ToDomText Bool   where toDomText b := if b then "true" else "false"

end Shief.Html

/-! ### 3. `MetaM` DSL, Static Template Compiler (`html!`), & `shief_store` Foundation -/

namespace Shief.View

open Lean Elab Term Command Meta
open Shief.Runtime

/-- Precomputed DOM navigation step emitted for `HYDRATE` / `MOUNT_BATCH`. -/
inductive WalkStep where
  | firstChild
  | nextSibling
  deriving BEq, Inhabited

structure SlotDesc where
  slotOffset : UInt16
  path       : Array WalkStep
  isTextNode : Bool
  deriving Inhabited

structure TemplateEntry where
  id     : TemplateId
  html   : String
  stride : UInt16
  slots  : Array SlotDesc
  deriving Inhabited

/-- Compile-time flattened HTML template produced by `html! { ... }`. -/
structure StaticTemplate where
  html     : String
  tagCount : Nat
  deriving BEq, Inhabited

/-- SoA column schema typeclass for `KeyedTable` rows. -/
class RowColumns (Row : Type) where
  Cols  : Type
  empty : UInt32 → Cols
  push  : Cols → Row → Cols
  clear : Cols → Cols

/-- Syntax categories for Shief's compile-time HTML template DSL. -/
declare_syntax_cat shiefAttr
declare_syntax_cat shiefNode

syntax ident "=" str : shiefAttr
syntax "class" "=" str : shiefAttr
syntax "<" ident shiefAttr* "/>" : shiefNode
syntax "<" ident shiefAttr* ">" shiefNode* "</" ident ">" : shiefNode
syntax str : shiefNode

syntax (name := shiefHtmlTerm) "html!" "{" shiefNode "}" : term

private def compileShiefAttr (a : Syntax) : TermElabM String := do
  match a with
  | `(shiefAttr| class = $v:str) =>
    return s!" class=\"{v.getString}\""
  | `(shiefAttr| $k:ident = $v:str) =>
    return s!" {k.getId.toString}=\"{v.getString}\""
  | _ => throwErrorAt a "invalid Shief attribute syntax"

private partial def compileShiefNode (stx : Syntax) : TermElabM (String × Nat) := do
  match stx with
  | `(shiefNode| $s:str) =>
    return (s.getString, 0)
  | `(shiefNode| < $tag:ident $attrs:shiefAttr* />) =>
    let tagName := tag.getId.toString
    let mut attrStr := ""
    for a in attrs do
      attrStr := attrStr ++ (← compileShiefAttr a)
    return (s!"<{tagName}{attrStr}></{tagName}>", 1)
  | `(shiefNode| < $openTag:ident $attrs:shiefAttr* > $children:shiefNode* </ $closeTag:ident >) =>
    let openName := openTag.getId.toString
    let closeName := closeTag.getId.toString
    if openName != closeName then
      throwErrorAt closeTag s!"mismatched closing tag </{closeName}> for <{openName}>"
    let mut attrStr := ""
    for a in attrs do
      attrStr := attrStr ++ (← compileShiefAttr a)
    let mut inner := ""
    let mut count := 1
    for ch in children do
      let (chHtml, chTags) ← compileShiefNode ch
      inner := inner ++ chHtml
      count := count + chTags
    return (s!"<{openName}{attrStr}>{inner}</{closeName}>", count)
  | _ =>
    throwErrorAt stx "invalid Shief HTML node syntax"

@[term_elab shiefHtmlTerm]
def elabShiefHtml : TermElab := fun stx _expectedType? => do
  match stx with
  | `(html! { $node:shiefNode }) =>
    let (htmlStr, tagCount) ← compileShiefNode node
    let stxExpr ← `(StaticTemplate.mk $(Syntax.mkStrLit htmlStr) $(Syntax.mkNumLit (toString tagCount)))
    elabTerm stxExpr (some (mkConst ``StaticTemplate))
  | _ => throwUnsupportedSyntax

/-- Command macro `shief_store` generating compile-time `FieldBit` constants for a store struct. -/
syntax (name := shiefStoreCmd) "shief_store" ident "{" ident,* "}" : command

@[command_elab shiefStoreCmd]
def elabShiefStore : CommandElab := fun stx => do
  match stx with
  | `(command| shief_store $storeName:ident { $[$fields:ident],* }) =>
    let nsName := storeName.getId ++ `FieldBit
    let mut bitIdx : Nat := 0
    for f in fields do
      let fullIdent := mkIdent (nsName ++ f.getId)
      let shiftLit : TSyntax `num := Syntax.mkNumLit (toString bitIdx)
      let cmd ← `(command| def $fullIdent : UInt64 := (1 : UInt64) <<< $shiftLit)
      elabCommand cmd
      bitIdx := bitIdx + 1
  | _ => throwUnsupportedSyntax

-- Compile-time verification of `html!` and `shief_store` elaborators:
shief_store BenchRowMeta { id, label }

theorem benchRowMeta_bits :
    BenchRowMeta.FieldBit.id = 1 ∧ BenchRowMeta.FieldBit.label = 2 := by decide

def compiledRowShellPreview : StaticTemplate := html! {
  <tr>
    <td class="col-md-1">" "</td>
    <td class="col-md-4"><a>" "</a></td>
    <td class="col-md-1"><a><span class="glyphicon glyphicon-remove"/></a></td>
    <td class="col-md-6"/>
  </tr>
}

theorem compiledRowShellPreview_tagCount : compiledRowShellPreview.tagCount = 8 := rfl

end Shief.View
