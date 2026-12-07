/-
  Shief.Compiler.ManifestEmit — component registry, linker and JS manifest emitter.

  Every `shief_component` / `shief_app` records a `CompDesc` (its bindings, templates and
  DOM walks, all numbered locally from 0) in `shiefCompExt`, which is saved in the
  module's `.olean`. When a `shief_app` is elaborated, `link` collects every component
  type reachable from it, gives each a patch and template base, and `emitManifestJS`
  writes one ES module with the relocated tables:

  - `TEMPLATES[]`
  - `MOUNT_BATCH[t](ctx, parent, anchor, count, flagsStride, firstBase, hBase)`: `OP_MOUNT`
    for component `t`'s shell (one record per instance: each binding's values)
  - `PATCH[]`: one function per binding of every component, `PATCH[i](ctx, el)`, run by
    `OP_PATCH`. The mount loop applies the same generated code to each fresh clone.
  - `EVENTS[]`: the `shief_event`s the app's views use. An element with a handler for event
    `i` carries `__h<i> = hBase + localTag`.
  - `CALLS`: every `host_fn` in scope, by hash: `{ call(ctx, rt), enc }`. `call` decodes the
    arguments from the op stream and calls the JS export; `enc` encodes a query's result.

  The JS modules that events and host functions name are imported at the top. Encoders
  (JS value → ingress) and argument decoders are generated from each type's `Shape`.

  Handler tags are relocated at run time: each instance stamps `hBase + localTag`.
-/
import Shief.Compiler.ViewAst
import Shief.Compiler.Host

namespace Shief.Compiler

open Lean

/-- A shell binding as JS sees it: where its values go, and how they are read. -/
structure JsBinding where
  /-- Its template: `0` for the shell, `k + 1` for fragment `k`. -/
  tmpl       : Nat := 0
  slotOffset : Nat
  sink       : Sink
  plan       : ValuePlan
  /-- The shape of each value on the wire, in order. -/
  shapes     : Array Shape
  deriving Inhabited

/-- JS-side data for one component type. -/
structure JsFragment where
  /-- `shief_event` constants, in the order `WalkNode.events` indexes them. -/
  events          : Array Name
  shell           : CompiledTemplate
  /-- Content for children's slots, each mounted (detached) by its own `OP_MOUNT`. -/
  frags           : Array CompiledTemplate := #[]
  /-- The bindings: each template's mount record (its bindings, in order), and the `PATCH`
      functions. -/
  bindings        : Array JsBinding := #[]
  deriving Inhabited

structure CompDesc where
  sig      : CompSig
  /-- Distinct child component types used in the view. -/
  children : Array Name
  js       : JsFragment
  deriving Inhabited

initialize shiefCompExt : SimplePersistentEnvExtension CompDesc (Array CompDesc) ←
  registerSimplePersistentEnvExtension {
    addEntryFn    := fun s e => s.push e
    addImportedFn := fun ess => ess.foldl (· ++ ·) #[]
  }

def findComp? (env : Environment) (currNs query : Name) : Option CompDesc :=
  resolveIn (shiefCompExt.getState env) (·.sig.fullName) (·.sig.fullName.componentsRev.head!)
    currNs query

structure Linked where
  desc      : CompDesc
  patchBase : Nat
  tmplBase  : Nat

/-- Every component type reachable from `root` (root first), with its manifest bases. -/
partial def link (env : Environment) (root : CompDesc) : Except String (Array Linked) := do
  let all := shiefCompExt.getState env
  let rec visit (d : CompDesc) (acc : Array CompDesc) : Except String (Array CompDesc) := do
    if acc.any (·.sig.fullName == d.sig.fullName) then return acc
    let mut acc := acc.push d
    for c in d.children do
      let some cd := all.find? (·.sig.fullName == c)
        | throw s!"Shief: component '{c}' is not registered"
      acc ← visit cd acc
    return acc
  let order ← visit root #[]
  let mut out := #[]
  let mut pb := 0
  let mut tb := 0
  for d in order do
    out := out.push { desc := d, patchBase := pb, tmplBase := tb }
    pb := pb + d.js.bindings.size
    tb := tb + 1 + d.js.frags.size
  return out

private def jsString (s : String) : String :=
  let inner := s.foldl (fun acc c =>
    match c with
    | '\\' => acc ++ "\\\\"
    | '"'  => acc ++ "\\\""
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | c    =>
      if c.toNat < 0x20 then
        let h := Nat.toDigits 16 c.toNat
        acc ++ "\\u" ++ String.ofList (List.replicate (4 - h.length) '0' ++ h)
      else acc.push c) ""
  s!"\"{inner}\""

private def repeatStr (s : String) (n : Nat) : String :=
  String.join (List.replicate n s)

/-- Minimal `firstChild`/`nextSibling` walk that stores handles and stamps event expandos
    (`__h<event> = hb + tag`; `ev` maps the component's event indices to `EVENTS`
    indices). -/
private partial def emitWalk (indent : String) (ev : Array Nat) (w : WalkNode) : String := Id.run do
  let v := s!"n{w.nodeId}"
  let mut out := ""
  let mut prev : Option (String × Nat) := none
  for ch in w.children do
    let step := match prev with
      | none => s!"{v}.firstChild" ++ repeatStr ".nextSibling" ch.childPos
      | some (pv, pp) => pv ++ repeatStr ".nextSibling" (ch.childPos - pp)
    out := out ++ s!"{indent}const n{ch.nodeId} = {step};\n" ++ emitWalk indent ev ch
    prev := some (s!"n{ch.nodeId}", ch.childPos)
  for (i, tag) in w.events do
    out := out ++ s!"{indent}{v}.__h{ev[i]!} = hb + {tag};\n"
  if let some off := w.slotOffset then
    out := out ++ s!"{indent}nodes[base + {off}] = {v};\n"
  return out

/-- Handle offset → the walk variable holding that node. -/
private partial def walkVars (w : WalkNode) (acc : Array (Nat × String) := #[]) : Array (Nat × String) :=
  let acc := match w.slotOffset with
    | some off => acc.push (off, s!"n{w.nodeId}")
    | none => acc
  w.children.foldl (fun acc c => walkVars c acc) acc

/-! ### Value codecs

Encoders write a JS value into the ingress buffer through the host's writer `w`
(`w.u32`, `w.f64`, `w.str`), in the order `HostRepr.read` reads it. Decoders read an
argument from the op stream (`u32[ap++]`, `f64[fp++]`), in the order `HostRepr.write`
wrote it. -/

/-- Generated encoder functions, deduplicated by shape. -/
private structure Codecs where
  encs : Array (Shape × String) := #[]

private abbrev CodecM := StateM Codecs

private def isJsIdent (k : String) : Bool :=
  !k.isEmpty && !k.front.isDigit && k.all fun c => c.isAlphanum || c == '_' || c == '$'

private def jsKey (k : String) : String := if isJsIdent k then k else jsString k

/-- `o.k`, or `o["k"]` when `k` is not an identifier. -/
private def jsField (o k : String) : String := if isJsIdent k then s!"{o}.{k}" else s!"{o}[{jsString k}]"

/-- Statements encoding the value of expression `v` (`d` keeps temporaries apart). -/
private partial def encStmts (s : Shape) (v : String) (d : Nat) : String :=
  match s with
  | .u32 | .i32 => s!"w.u32({v});"
  | .u64 => s!"\{ const b = BigInt({v}); w.u32(Number(BigInt.asUintN(32, b))); w.u32(Number(BigInt.asUintN(32, b >> 32n))); }"
  | .bool => s!"w.u32({v} ? 1 : 0);"
  | .f64 => s!"w.f64({v});"
  | .str => s!"w.str({v});"
  | .unit | .node | .cb _ => ""
  | .opt t => s!"if ({v} == null) w.u32(0); else \{ w.u32(1); {encStmts t v (d + 1)} }"
  | .arr t =>
    let a := s!"a{d}"
    let x := s!"x{d}"
    s!"\{ const {a} = {v}; w.u32({a}.length); for (const {x} of {a}) \{ {encStmts t x (d + 1)} } }"
  | .struct fs =>
    let o := s!"o{d}"
    let body := fs.foldl (fun acc (k, t) => acc ++ encStmts t (jsField o k) (d + 1) ++ " ") ""
    s!"\{ const {o} = {v}; {body}}"

/-- The name of the encoder for `s` (`null` for `Unit`, which encodes nothing). -/
private def encoder (s : Shape) : CodecM String := do
  if s == .unit then return "null"
  let st ← get
  match st.encs.findIdx? (·.1 == s) with
  | some i => return s!"enc{i}"
  | none =>
    set { st with encs := st.encs.push (s, s!"function enc{st.encs.size}(w, v) \{ {encStmts s "v" 0} }") }
    return s!"enc{st.encs.size}"

/-- An expression decoding one value. -/
private partial def decExpr : Shape → CodecM String
  | .u32 => pure "u32[ap++]"
  | .i32 => pure "(u32[ap++] | 0)"
  | .u64 => pure "(BigInt(u32[ap++]) | (BigInt(u32[ap++]) << 32n))"
  | .bool => pure "(u32[ap++] !== 0)"
  | .f64 => pure "f64[fp++]"
  | .str => pure "readTaggedStr(u32[ap++], u32[ap++])"
  | .unit => pure "undefined"
  | .node => pure "nodes[u32[ap++]]"
  | .opt t => do return s!"(u32[ap++] !== 0 ? {← decExpr t} : undefined)"
  | .arr t => do
    return s!"((n) => \{ const a = new Array(n); for (let i = 0; i < n; i++) a[i] = {← decExpr t}; return a; })(u32[ap++])"
  | .cb t => do return s!"rt.cb(u32[ap++], u32[ap++], {← encoder t})"
  | .struct fs => do
    let parts ← fs.mapM fun (k, t) => do return s!"{jsKey k}: {← decExpr t}"
    return "{ " ++ ", ".intercalate parts.toList ++ " }"

/-! ### Bindings

Each binding has one piece of generated JS, `applyJs`, that applies its values to its
element. `fresh` (the mount loop) knows the element is a new clone of the template, so it
skips writing what is already there (an empty class, an absent attribute). -/

private def jsOpt : Option String → String
  | some s => jsString s
  | none => "undefined"

/-- The JS value of a binding from its decoded values `xs`. -/
private def jsValue (plan : ValuePlan) (xs : Array String) : String :=
  match plan with
  | .val => xs[0]!
  | .pick t f => s!"({xs[0]!} ? {jsOpt t} : {jsOpt f})"
  | .fmt chunks => Id.run do
    let mut e := jsString chunks[0]!
    for x in xs, i in [:xs.size] do
      e := e ++ s!" + {x} + {jsString (chunks[i + 1]?.getD "")}"
    return e

/-- Whether the value can be absent (`undefined`). -/
private def jsAbsent (plan : ValuePlan) (shapes : Array Shape) : Bool :=
  match plan with
  | .val => match shapes[0]? with
    | some (Shape.opt _) => true
    | _ => false
  | .pick t f => t.isNone || f.isNone
  | .fmt _ => false

/-- Statements applying value `v` (an expression) to element `el`. -/
private def applyJs (sink : Sink) (v el : String) (absent fresh : Bool) : String :=
  match sink with
  | .text => if absent then s!"{el}.data = {v} ?? \"\";" else s!"{el}.data = {v};"
  | .attr n =>
    if !absent then s!"{el}.setAttribute({jsString n}, {v});"
    else if fresh then s!"\{ const v = {v}; if (v !== undefined) {el}.setAttribute({jsString n}, v); }"
    else s!"\{ const v = {v}; if (v === undefined) {el}.removeAttribute({jsString n}); else {el}.setAttribute({jsString n}, v); }"
  | .className =>
    if fresh then s!"\{ const v = {v}; if (v) {el}.className = v; }"
    else if absent then s!"{el}.className = {v} ?? \"\";" else s!"{el}.className = {v};"
  | .prop n =>
    let f := jsField el n
    if fresh then (if absent then s!"\{ const v = {v}; if (v !== undefined) {f} = v; }" else s!"{f} = {v};")
    else s!"\{ const v = {v}; if ({f} !== v) {f} = v; }"
  | .style n =>
    if fresh then s!"\{ const v = {v}; if (v !== undefined && v !== \"\") {el}.style.setProperty({jsString n}, v); }"
    else s!"\{ const v = {v}; if (v === undefined || v === \"\") {el}.style.removeProperty({jsString n}); else {el}.style.setProperty({jsString n}, v); }"
  | .classToggle c =>
    if fresh then s!"if ({v}) {el}.classList.add({jsString c});"
    else s!"{el}.classList.toggle({jsString c}, !!({v}));"
  | .slot => s!"\{ const f = nodes[{v}]; if (f != null) {el}.parentNode.insertBefore(f, {el}); }"

/-- Reads a binding's values from the op stream into `x0 …` and applies them. -/
private def bindingJs (b : JsBinding) (el pfx : String) (fresh : Bool) : String × String := Id.run do
  let mut reads := ""
  let mut xs := #[]
  for sh in b.shapes, i in [:b.shapes.size] do
    let x := s!"{pfx}{i}"
    reads := reads ++ s!"const {x} = {((decExpr sh).run' {} : String)}; "
    xs := xs.push x
  return (reads, applyJs b.sink (jsValue b.plan xs) el (jsAbsent b.plan b.shapes) fresh)

/-- `PATCH[i]`: an update of one binding. -/
private def emitPatch (b : JsBinding) : String :=
  let (reads, apply) := bindingJs b "el" "x" false
  s!"  function (ctx, el) \{ const \{ u32, f64, nodes, readTaggedStr } = ctx; let ap = ctx.ap, fp = ctx.fp; {reads}ctx.ap = ap; ctx.fp = fp; {apply} }"

/-- `MOUNT_BATCH[id]` for template `idx` of a component (`0`: its shell, `k + 1`: fragment
    `k`): `count` instances, one record each (after the list slot when the `MOUNT_LIST` flag
    is set). A list instance's handler tags are relative to it (`hb = 0`); its root carries
    its slot (`__i`) and the list's tag in its owner's tag space (`__l = hBase`). A fragment
    is mounted detached (no parent or anchor); its root's route continues at the child's
    placeholder (`__up`). -/
private def emitMount (l : Linked) (ev : Array Nat) (idx : Nat) (t : CompiledTemplate) : String := Id.run do
  let id := l.tmplBase + idx
  let vars := walkVars t.root
  let root := s!"n{t.root.nodeId}"
  let mut body := ""
  for b in l.desc.js.bindings, k in [:l.desc.js.bindings.size] do
    if b.tmpl != idx then continue
    let v := ((vars.find? (·.1 == b.slotOffset)).map (·.2)).getD s!"nodes[base + {b.slotOffset}]"
    let (reads, apply) := bindingJs b v s!"r{k}_" true
    body := body ++ s!"        {reads}{apply}\n"
  let up := match t.up? with
    | some u => s!"        {root}.__up = nodes[base + {u}];\n"
    | none => ""
  return s!"  function mount_{id}(ctx, parent, anchor, count, flagsStride, firstBase, hBase) \{\n" ++
    "    const { nodes, getTmpl, getChunkTmpl, readTaggedStr, u32, f64 } = ctx;\n" ++
    "    const isList = (flagsStride & 0x20000) !== 0;\n" ++
    "    const hb = isList ? 0 : hBase;\n" ++
    "    const stride = flagsStride & 0xFFFF;\n" ++
    "    let ap = ctx.ap, fp = ctx.fp;\n" ++
    "    let base = firstBase, rem = count;\n" ++
    "    while (rem > 0) {\n" ++
    "      const chunkSize = rem >= 64 ? 64 : rem >= 16 ? 16 : rem >= 8 ? 8 : 1;\n" ++
    s!"      const frag = chunkSize === 1 ? null : getChunkTmpl({id}, chunkSize).cloneNode(true);\n" ++
    s!"      let {root} = frag === null ? getTmpl({id}).cloneNode(true) : frag.firstChild;\n" ++
    s!"      const ins = frag === null ? {root} : frag;\n" ++
    "      for (let j = 0; j < chunkSize; j++) {\n" ++
    s!"        if (isList) \{ {root}.__i = u32[ap++]; {root}.__l = hBase; }\n" ++
    emitWalk "        " ev t.root ++
    up ++
    body ++
    "        base += stride;\n" ++
    s!"        {root} = {root}.nextSibling;\n" ++
    "      }\n" ++
    "      if (anchor !== null) anchor.parentNode.insertBefore(ins, anchor); else if (parent != null) parent.appendChild(ins);\n" ++
    "      rem -= chunkSize;\n" ++
    "    }\n" ++
    "    ctx.ap = ap; ctx.fp = fp;\n" ++
    "  }"

/-! ### Linking events, host functions and JS modules -/

/-- `target` relative to directory `dir` (both absolute), as an ES module specifier. -/
private def relSpecifier (dir target : String) : String := Id.run do
  let a := (dir.splitOn "/").filter (· != "")
  let b := (target.splitOn "/").filter (· != "")
  let mut i := 0
  while i < a.length && i < b.length - 1 && a[i]! == b[i]! do i := i + 1
  let ups := a.length - i
  let rest := "/".intercalate (b.drop i)
  return (if ups == 0 then "./" else String.join (List.replicate ups "../")) ++ rest

structure LinkedHost where
  events : Array DomEventDecl
  fns    : Array HostFnDecl

/-- The events the linked components use, and every host function in scope. -/
def linkHost (env : Environment) (linked : Array Linked) : Except String LinkedHost := do
  let allEvents := shiefEventExt.getState env
  let mut events : Array DomEventDecl := #[]
  for l in linked do
    for e in l.desc.js.events do
      unless events.any (·.fullName == e) do
        let some d := allEvents.find? (·.fullName == e)
          | throw s!"Shief: event '{e}' is not registered"
        events := events.push d
  let mut fns : Array HostFnDecl := #[]
  for f in shiefHostExt.getState env do
    if let some g := fns.find? (·.hash == f.hash) then
      throw s!"Shief: host functions '{g.fullName}' and '{f.fullName}' have the same hash; rename one"
    fns := fns.push f
  return { events, fns }

def emitManifestJS (linked : Array Linked) (host : LinkedHost) (manifestDir : String) : String := Id.run do
  -- JS modules
  let mut mods : Array String := #[]
  for e in host.events do
    if let some m := e.js? then unless mods.contains m do mods := mods.push m
  for f in host.fns do
    unless mods.contains f.js do mods := mods.push f.js
  let modVar (m : String) : String := s!"m{(mods.findIdx? (· == m)).getD 0}"
  -- Events and calls (encoders are collected as they are needed)
  let mut codecs : Codecs := {}
  let mut evRows : Array String := #[]
  for e in host.events do
    let (enc, c) := (encoder e.payload).run codecs
    codecs := c
    let fn (x? : Option String) : String := match e.js?, x? with
      | some m, some x => s!"{modVar m}.{x}"
      | _, _ => "null"
    let doms := ", ".intercalate (e.dom.map jsString).toList
    evRows := evRows.push (s!"  \{ name: {jsString e.shortName.toString}, dom: [{doms}], " ++
      s!"passive: {e.passive}, bubbles: {e.bubbles}, decode: {fn e.decode?}, enc: {enc}, " ++
      s!"coalesce: {fn e.coalesce?} }")
  let mut callRows : Array String := #[]
  for f in host.fns do
    let (args, c) := (f.args.mapM decExpr).run codecs
    codecs := c
    let (enc, c) := (match f.mode with
      | .query r => encoder r
      | _ => pure "null").run codecs
    codecs := c
    let decls := args.toList.zipIdx.map fun (a, i) => s!"const a{i} = {a}; "
    let callArgs := ", ".intercalate ("rt" :: (List.range args.size).map (s!"a{·}"))
    callRows := callRows.push (s!"  [{f.hash}, \{ call(ctx, rt) \{ " ++
      "const { u32, f64, nodes, readTaggedStr } = ctx; let ap = ctx.ap, fp = ctx.fp; " ++
      String.join decls ++ "ctx.ap = ap; ctx.fp = fp; " ++
      s!"return {modVar f.js}.{f.jsName}({callArgs}); }, enc: {enc} }], // {f.fullName}")
  -- Templates
  let mut patches : Array String := #[]
  let mut tmpls : Array String := #[]
  let mut batch : Array String := #[]
  let mut svgIds : Array String := #[]
  let tmplHtml (t : CompiledTemplate) : String :=
    jsString (if t.svg then "<svg>" ++ t.html ++ "</svg>" else t.html)
  for l in linked do
    let js := l.desc.js
    let ev := js.events.map fun e => (host.events.findIdx? (·.fullName == e)).getD 0
    patches := patches ++ js.bindings.map emitPatch
    for t in #[js.shell] ++ js.frags, idx in [:1 + js.frags.size] do
      if t.svg then svgIds := svgIds.push (toString (l.tmplBase + idx))
      tmpls := tmpls.push s!"  {tmplHtml t}"
      batch := batch.push (emitMount l ev idx t)
  let comps := linked.map (·.desc.sig.fullName.toString) |>.toList
  let imports := mods.toList.zipIdx.map fun (m, i) =>
    s!"import * as m{i} from {jsString (relSpecifier manifestDir m)};\n"
  return s!"// Generated by the Shief compiler (ABI v3) — DO NOT EDIT\n" ++
    s!"// Components: {", ".intercalate comps}\n\n" ++
    String.join imports ++ (if imports.isEmpty then "" else "\n") ++
    String.join (codecs.encs.toList.map (·.2 ++ "\n")) ++ (if codecs.encs.isEmpty then "" else "\n") ++
    s!"export const PATCH = [\n{",\n".intercalate patches.toList}{if patches.isEmpty then "" else ",\n"}];\n\n" ++
    s!"export const EVENTS = [\n{",\n".intercalate evRows.toList}{if evRows.isEmpty then "" else ",\n"}];\n\n" ++
    s!"export const CALLS = new Map([\n{"\n".intercalate callRows.toList}\n]);\n\n" ++
    s!"export const TEMPLATES = [\n{",\n".intercalate tmpls.toList},\n];\n\n" ++
    s!"export const SVG_TEMPLATES = [{", ".intercalate svgIds.toList}];\n\n" ++
    s!"export const MOUNT_BATCH = [\n{",\n".intercalate batch.toList},\n];\n"

def writeManifestFile (path : System.FilePath) (linked : Array Linked) (host : LinkedHost) : IO Unit := do
  let dir : System.FilePath := match path.parent with
    | some d => if d.toString == "" then "." else d
    | none => "."
  IO.FS.createDirAll dir
  IO.FS.writeFile path (emitManifestJS linked host (← IO.FS.realPath dir).toString)

end Shief.Compiler
