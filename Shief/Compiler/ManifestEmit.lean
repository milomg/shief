/-
  Shief.Compiler.ManifestEmit — component registry, linker and JS manifest emitter.

  Every `shief_component` / `shief_app` records a `CompDesc` (its strings, templates and
  DOM walks, all numbered locally from 0) in `shiefCompExt`, which is saved in the
  module's `.olean`. When a `shief_app` is elaborated, `link` collects every component
  type reachable from it, gives each a string and template base, and `emitManifestJS`
  writes one ES module with the relocated tables:

  - `STRINGS[]`, `TEMPLATES[]`
  - `MOUNT_BATCH[t](ctx, parent, anchor, count, flagsStride, firstBase, hBase)`: `OP_MOUNT`
    for template `t` (component shells, and `<For>` template rows)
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

/-- JS-side data for one component type. -/
structure JsFragment where
  strings         : Array String
  /-- `shief_event` constants, in the order `WalkNode.events` indexes them. -/
  events          : Array Name
  shell           : CompiledTemplate
  /-- The shell's mount record, in order. -/
  record          : Array RecField := #[]
  rows            : Array (CompiledTemplate × Array StoreField)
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
  desc     : CompDesc
  strBase  : Nat
  tmplBase : Nat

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
  let mut sb := 0
  let mut tb := 0
  for d in order do
    out := out.push { desc := d, strBase := sb, tmplBase := tb }
    sb := sb + d.js.strings.size
    tb := tb + 1 + d.js.rows.size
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

private def emitInitOp (indent v : String) (sb : Nat) : RowInitOp → String
  | .setTextU32 i | .setTextU64 i | .setTextF64 i => s!"{indent}{v}.data = \"\" + f{i};\n"
  | .setTextStr i      => s!"{indent}{v}.data = f{i};\n"
  | .setTextBool i     => s!"{indent}{v}.data = f{i} ? \"true\" : \"false\";\n"
  | .toggleClass c i   => s!"{indent}if (f{i}) {v}.classList.toggle(STRINGS[{sb + c}], true);\n"
  | .setPropBool p i   => s!"{indent}{v}[STRINGS[{sb + p}]] = f{i};\n"
  | .setInputValue i   => s!"{indent}{v}.value = f{i};\n"
  | .setAttrStr a i    => s!"{indent}{v}.setAttribute(STRINGS[{sb + a}], f{i});\n"

/-- Minimal `firstChild`/`nextSibling` walk that stores handles, applies row init ops
    and stamps event expandos (`__h<event> = hBase + tag`; `ev` maps the component's
    event indices to `EVENTS` indices). -/
private partial def emitWalk (indent : String) (sb : Nat) (ev : Array Nat) (isRow : Bool) (w : WalkNode) : String := Id.run do
  let v := s!"n{w.nodeId}"
  let mut out := ""
  let mut prev : Option (String × Nat) := none
  for ch in w.children do
    let step := match prev with
      | none => s!"{v}.firstChild" ++ repeatStr ".nextSibling" ch.childPos
      | some (pv, pp) => pv ++ repeatStr ".nextSibling" (ch.childPos - pp)
    out := out ++ s!"{indent}const n{ch.nodeId} = {step};\n" ++ emitWalk indent sb ev isRow ch
    prev := some (s!"n{ch.nodeId}", ch.childPos)
  for op in w.initOps do
    out := out ++ emitInitOp indent v sb op
  unless w.events.isEmpty do
    for (i, tag) in w.events do
      out := out ++ s!"{indent}{v}.__h{ev[i]!} = hBase + {tag};\n"
    if isRow then out := out ++ s!"{indent}{v}.__s = rowSlot;\n"
  if let some off := w.slotOffset then
    out := out ++ s!"{indent}nodes[base + {off}] = {v};\n"
  return out

private def emitFieldReads (indent : String) (fields : Array StoreField) : String := Id.run do
  let mut out := ""
  for f in fields, i in [:fields.size] do
    out := out ++ match f.kind with
      | .u32 => s!"{indent}const f{i} = u32[ap++];\n"
      | .i32 => s!"{indent}const f{i} = u32[ap++] | 0;\n"
      | .u64 => s!"{indent}const f{i} = u32[ap++] + u32[ap++] * 4294967296;\n"
      | .bool => s!"{indent}const f{i} = u32[ap++] !== 0;\n"
      | .f64 => s!"{indent}const f{i} = f64[fp++];\n"
      | .str => s!"{indent}const f{i} = readTaggedStr(u32[ap++], u32[ap++]);\n"
  return out

/-- Handle offset → the walk variable holding that node. -/
private partial def walkVars (w : WalkNode) (acc : Array (Nat × String) := #[]) : Array (Nat × String) :=
  let acc := match w.slotOffset with
    | some off => acc.push (off, s!"n{w.nodeId}")
    | none => acc
  w.children.foldl (fun acc c => walkVars c acc) acc

private def recRead : RecEnc → String
  | .u32 => "u32[ap++]"
  | .i32 => "(u32[ap++] | 0)"
  | .f64 => "f64[fp++]"
  | .str => "readTaggedStr(u32[ap++], u32[ap++])"
  | .bool => "u32[ap++] !== 0"

/-- JS applying a record field's values `xs` to element `v` (`S i` is local string `i`). -/
private def recApply (S : Nat → String) (v : String) (xs : Array String) : RecOp → String
  | .textNum _ => s!"{v}.data = \"\" + {xs[0]!};"
  | .textStr => s!"{v}.data = {xs[0]!};"
  | .textBool t f => s!"{v}.data = {xs[0]!} ? {S t} : {S f};"
  | .propHidden p => s!"if (!{xs[0]!}) {v}[{S p}] = true;"
  | .toggleClass c => s!"if ({xs[0]!}) {v}.classList.add({S c});"
  | .classIf t f => s!"setClass({v}, {xs[0]!} ? {S t} : {S f});"
  | .attrStr a => s!"{v}.setAttribute({S a}, {xs[0]!});"
  | .propValue => s!"{v}.value = {xs[0]!};"
  | .propBool p => s!"{v}[{S p}] = {xs[0]!};"
  | .style p => s!"if ({xs[0]!} !== \"\") {v}.style.setProperty({S p}, {xs[0]!});"
  | .svgShow d n => s!"if (!{xs[0]!}) {v}.setAttribute({S d}, {S n});"
  | .fmt name target fmtId holes => Id.run do
    let mut e := "c[0]"
    for h in holes, x in xs, i in [:holes.size] do
      let hv := if h == .bool then s!"({x} ? \"true\" : \"false\")" else x
      e := e ++ s!" + {hv} + c[{i + 1}]"
    let set := if target == 0 then s!"{v}.setAttribute({S name}, s)" else s!"{v}.style.setProperty({S name}, s)"
    return s!"\{ const c = fmtChunks({fmtId}); const s = {e}; {set}; }"

/-- `MOUNT_BATCH[t]` for a component shell: `count` instances, one record each (after the
    list slot when the `MOUNT_LIST` flag is set). -/
private def emitMount (l : Linked) (ev : Array Nat) : String := Id.run do
  let t := l.desc.js.shell
  let sb := l.strBase
  let S (i : Nat) : String := s!"STRINGS[{sb + i}]"
  let vars := walkVars t.root
  let root := s!"n{t.root.nodeId}"
  let mut reads := ""
  let mut applies := ""
  let mut k := 0
  for f in l.desc.js.record do
    let mut xs := #[]
    for e in f.op.encs do
      reads := reads ++ s!"        const r{k} = {recRead e};\n"
      xs := xs.push s!"r{k}"
      k := k + 1
    let v := ((vars.find? (·.1 == f.slotOffset)).map (·.2)).getD s!"nodes[base + {f.slotOffset}]"
    -- format strings are relocated like every other string
    let op := match f.op with
      | .fmt n tg fid hs => RecOp.fmt n tg (sb + fid) hs
      | o => o
    applies := applies ++ s!"        {recApply S v xs op}\n"
  return s!"  function mount_{l.tmplBase}(ctx, parent, anchor, count, flagsStride, firstBase, hBase) \{\n" ++
    "    const { nodes, STRINGS, getTmpl, getChunkTmpl, readTaggedStr, u32, f64, setClass, fmtChunks } = ctx;\n" ++
    "    const isList = (flagsStride & 0x20000) !== 0;\n" ++
    "    const stride = flagsStride & 0xFFFF;\n" ++
    "    let ap = ctx.ap, fp = ctx.fp;\n" ++
    "    let base = firstBase, rem = count;\n" ++
    "    while (rem > 0) {\n" ++
    "      const chunkSize = rem >= 64 ? 64 : rem >= 16 ? 16 : rem >= 8 ? 8 : 1;\n" ++
    s!"      const frag = chunkSize === 1 ? null : getChunkTmpl({l.tmplBase}, chunkSize).cloneNode(true);\n" ++
    s!"      let {root} = frag === null ? getTmpl({l.tmplBase}).cloneNode(true) : frag.firstChild;\n" ++
    s!"      const ins = frag === null ? {root} : frag;\n" ++
    "      for (let j = 0; j < chunkSize; j++) {\n" ++
    s!"        if (isList) {root}.__i = u32[ap++];\n" ++
    reads ++
    emitWalk "        " sb ev false t.root ++
    applies ++
    "        base += stride;\n" ++
    s!"        {root} = {root}.nextSibling;\n" ++
    "      }\n" ++
    "      if (anchor !== null) anchor.parentNode.insertBefore(ins, anchor); else parent.appendChild(ins);\n" ++
    "      rem -= chunkSize;\n" ++
    "    }\n" ++
    "    ctx.ap = ap; ctx.fp = fp;\n" ++
    "  }"

private def emitMountBatch (l : Linked) (ev : Array Nat) (gid : Nat) (t : CompiledTemplate) (fields : Array StoreField) : String :=
  let hasF64 := fields.any (·.kind == .f64)
  s!"  function mountBatch_{gid}(ctx, parent, anchor, count, flagsStride, firstBase, hBase) \{\n" ++
  "    const { nodes, STRINGS, getChunkTmpl, readTaggedStr, u32, f64 } = ctx;\n" ++
  "    const contiguous = (flagsStride & 0x10000) !== 0;\n" ++
  "    const stride = flagsStride & 0xFFFF;\n" ++
  "    let ap = ctx.ap;\n" ++
  (if hasF64 then "    let fp = ctx.fp;\n" else "") ++
  "    let base = firstBase;\n" ++
  "    let rem = count;\n" ++
  "    while (rem > 0) {\n" ++
  "      const chunkSize = rem >= 64 ? 64 : rem >= 16 ? 16 : rem >= 8 ? 8 : 1;\n" ++
  s!"      const frag = getChunkTmpl({gid}, chunkSize).cloneNode(true);\n" ++
  s!"      let n{t.root.nodeId} = frag.firstChild;\n" ++
  "      for (let j = 0; j < chunkSize; j++) {\n" ++
  "        if (!contiguous) base = u32[ap++];\n" ++
  "        const rowSlot = u32[ap++];\n" ++
  emitFieldReads "        " fields ++
  emitWalk "        " l.strBase ev true t.root ++
  "        if (contiguous) base += stride;\n" ++
  s!"        n{t.root.nodeId} = n{t.root.nodeId}.nextSibling;\n" ++
  "      }\n" ++
  "      if (anchor === null) parent.appendChild(frag); else parent.insertBefore(frag, anchor);\n" ++
  "      rem -= chunkSize;\n" ++
  "    }\n" ++
  "    ctx.ap = ap;\n" ++
  (if hasF64 then "    ctx.fp = fp;\n" else "") ++
  "  }"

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
  let mut strings : Array String := #[]
  let mut tmpls : Array String := #[]
  let mut batch : Array String := #[]
  let mut svgIds : Array String := #[]
  let tmplHtml (t : CompiledTemplate) : String :=
    jsString (if t.svg then "<svg>" ++ t.html ++ "</svg>" else t.html)
  for l in linked do
    let js := l.desc.js
    let ev := js.events.map fun e => (host.events.findIdx? (·.fullName == e)).getD 0
    strings := strings ++ js.strings.map jsString
    if js.shell.svg then svgIds := svgIds.push (toString l.tmplBase)
    tmpls := tmpls.push s!"  {tmplHtml js.shell}"
    batch := batch.push (emitMount l ev)
    for (t, fields) in js.rows, i in [:js.rows.size] do
      if t.svg then svgIds := svgIds.push (toString (l.tmplBase + 1 + i))
      tmpls := tmpls.push s!"  {tmplHtml t}"
      batch := batch.push (emitMountBatch l ev (l.tmplBase + 1 + i) t fields)
  let comps := linked.map (·.desc.sig.fullName.toString) |>.toList
  let imports := mods.toList.zipIdx.map fun (m, i) =>
    s!"import * as m{i} from {jsString (relSpecifier manifestDir m)};\n"
  return s!"// Generated by the Shief compiler (ABI v2) — DO NOT EDIT\n" ++
    s!"// Components: {", ".intercalate comps}\n\n" ++
    String.join imports ++ (if imports.isEmpty then "" else "\n") ++
    String.join (codecs.encs.toList.map (·.2 ++ "\n")) ++ (if codecs.encs.isEmpty then "" else "\n") ++
    s!"export const STRINGS = [{", ".intercalate strings.toList}];\n\n" ++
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
