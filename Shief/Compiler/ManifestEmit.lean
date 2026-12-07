/-
  Shief.Compiler.ManifestEmit — Compile-Time JS ES Module Manifest Emitter (ABI v1.1)

  Emits `dist/<file>.js` directly during Lean 4 elaboration with:
  - `STRINGS[]` interned static strings (`""` at index 0)
  - `DELEGATED_EVENTS[]` discovered event names
  - `TEMPLATES[]` static HTML strings (shell + every `<For>` row template)
  - `HYDRATE[]` generated minimal `firstChild`/`nextSibling` walks + `nodes[base+k]` + static expandos
  - `MOUNT_BATCH[]` generated power-of-2 (`64/16/8/1`-row) chunk-cloning loops reading
    each `<For>`'s exact deduplicated row fields and stamping its exact `on:*` expandos
-/
import Shief.Compiler.ViewAst

namespace Shief.Compiler

private def jsEscapeString (s : String) : String :=
  let inner := s.foldl (fun acc c =>
    match c with
    | '\\' => acc ++ "\\\\"
    | '"'  => acc ++ "\\\""
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | _    => acc.push c
  ) ""
  s!"\"{inner}\""

private def repeatStr (s : String) (n : Nat) : String :=
  Id.run do
    let mut out := ""
    for _ in [:n] do
      out := out ++ s
    return out

private def emitInitOp (indent : String) (varName : String) (op : RowInitOp) : String :=
  match op with
  | .setTextU32 idx    => s!"{indent}{varName}.data = \"\" + f{idx};\n"
  | .setTextU64 idx    => s!"{indent}{varName}.data = \"\" + f{idx};\n"
  | .setTextF64 idx    => s!"{indent}{varName}.data = \"\" + f{idx};\n"
  | .setTextStr idx    => s!"{indent}{varName}.data = f{idx};\n"
  | .setTextBool idx   => s!"{indent}{varName}.data = f{idx} ? \"true\" : \"false\";\n"
  | .toggleClass c idx => s!"{indent}if (f{idx}) {varName}.classList.toggle(STRINGS[{c}], true);\n"
  | .setPropBool p idx => s!"{indent}{varName}[STRINGS[{p}]] = f{idx};\n"
  | .setInputValue idx => s!"{indent}{varName}.value = f{idx};\n"
  | .setAttrStr a idx  => s!"{indent}{varName}.setAttribute(STRINGS[{a}], f{idx});\n"

/-- Recursively emits minimal `firstChild`/`nextSibling` walks, initial bindings,
    event expandos, and `nodes[base + k]` assignments for a pruned `WalkNode` tree. -/
private partial def emitWalkNode
    (indent : String) (w : WalkNode) (isRow : Bool) : String :=
  Id.run do
    let varName := s!"n{w.nodeId}"
    let mut out := ""

    -- 1. Walk needed children in ascending `childPos` order
    let mut prevVar := ""
    let mut prevPos := 0
    let mut first := true
    for ch in w.children do
      let chVar := s!"n{ch.nodeId}"
      let stepExpr :=
        if first then
          s!"{varName}.firstChild" ++ repeatStr ".nextSibling" ch.childPos
        else
          let delta := ch.childPos - prevPos
          s!"{prevVar}" ++ repeatStr ".nextSibling" delta
      out := out ++ s!"{indent}const {chVar} = {stepExpr};\n"
      prevVar := chVar
      prevPos := ch.childPos
      first := false
      out := out ++ emitWalkNode indent ch isRow

    -- 2. Apply initial row bindings (for MOUNT_BATCH)
    for op in w.initOps do
      out := out ++ emitInitOp indent varName op

    -- 3. Stamp event expandos
    if !w.events.isEmpty then
      for (kind, tag) in w.events do
        out := out ++ s!"{indent}{varName}.__h{kind} = {tag};\n"
      let slotExpr := if isRow then "rowSlot" else "-1"
      out := out ++ s!"{indent}{varName}.__s = {slotExpr};\n"

    -- 4. Store dynamic handle in `nodes[]`
    if let some off := w.slotOffset then
      if off == 0 then
        out := out ++ s!"{indent}nodes[base] = {varName};\n"
      else
        out := out ++ s!"{indent}nodes[base + {off}] = {varName};\n"

    return out

private def emitBatchFieldReads (indent : String) (fields : Array StoreField) : String :=
  Id.run do
    let mut out := ""
    for i in [:fields.size] do
      let f := fields[i]!
      match f.kind with
      | .u32 =>
        out := out ++ s!"{indent}const f{i} = u32[ap++];\n"
      | .u64 =>
        out := out ++ s!"{indent}const f{i}_lo = u32[ap++];\n"
        out := out ++ s!"{indent}const f{i}_hi = u32[ap++];\n"
        out := out ++ s!"{indent}const f{i} = f{i}_hi * 4294967296 + f{i}_lo;\n"
      | .bool =>
        out := out ++ s!"{indent}const f{i} = u32[ap++] !== 0;\n"
      | .f64 =>
        out := out ++ s!"{indent}const f{i} = f64[fp++];\n"
      | .str =>
        out := out ++ s!"{indent}const f{i}_off = u32[ap++];\n"
        out := out ++ s!"{indent}const f{i}_la = u32[ap++];\n"
        out := out ++ s!"{indent}const f{i}_len = f{i}_la & 0x7FFFFFFF;\n"
        out := out ++ s!"{indent}const f{i} = (f{i}_la & 0x80000000) !== 0 ? readAscii(f{i}_off, f{i}_len) : readUtf8(f{i}_off, f{i}_len);\n"
    return out

private def emitHydrateShell (tmpl : CompiledTemplate) : String :=
  let walkBody := emitWalkNode "    " tmpl.root false
  "  function hydrate_TMPL0(ctx, base, parent, anchor) {\n" ++
  "    const { nodes, getTmpl } = ctx;\n" ++
  "    const n0 = getTmpl(0).cloneNode(true);\n" ++
  walkBody ++
  "    if (anchor === null) {\n" ++
  "      parent.appendChild(n0);\n" ++
  "    } else {\n" ++
  "      parent.insertBefore(n0, anchor);\n" ++
  "    }\n" ++
  "  }"

private def emitMountBatchFor (fl : CompiledForLoop) : String :=
  let id := fl.tmpl.id
  let fieldReads := emitBatchFieldReads "        " fl.batchFields
  let walkBody := emitWalkNode "        " fl.tmpl.root true
  let hasF64 := fl.batchFields.any (fun f => f.kind == .f64)
  let ctxDestruct :=
    if hasF64 then
      "const { nodes, STRINGS, getChunkTmpl, readAscii, readUtf8, u32, f64 } = ctx;"
    else
      "const { nodes, STRINGS, getChunkTmpl, readAscii, readUtf8, u32 } = ctx;"
  s!"  function mountBatch_TMPL{id}(ctx, parent, anchor, count, flagsStride, firstBase) \{\n" ++
  s!"    {ctxDestruct}\n" ++
  "    const contiguous = (flagsStride & 0x10000) !== 0;\n" ++
  "    const stride = flagsStride & 0xFFFF;\n" ++
  "    let ap = ctx.ap;\n" ++
  (if hasF64 then "    let fp = ctx.fp;\n" else "") ++
  "    let base = firstBase;\n" ++
  "    let rem = count;\n" ++
  "    while (rem > 0) {\n" ++
  "      const chunkSize = rem >= 64 ? 64 : rem >= 16 ? 16 : rem >= 8 ? 8 : 1;\n" ++
  s!"      const frag = getChunkTmpl({id}, chunkSize).cloneNode(true);\n" ++
  "      let n0 = frag.firstChild;\n" ++
  "      for (let j = 0; j < chunkSize; j++) {\n" ++
  "        if (!contiguous) base = u32[ap++];\n" ++
  "        const rowSlot = u32[ap++];\n" ++
  fieldReads ++
  walkBody ++
  "        if (contiguous) base += stride;\n" ++
  "        n0 = n0.nextSibling;\n" ++
  "      }\n" ++
  "      if (anchor === null) {\n" ++
  "        parent.appendChild(frag);\n" ++
  "      } else {\n" ++
  "        parent.insertBefore(frag, anchor);\n" ++
  "      }\n" ++
  "      rem -= chunkSize;\n" ++
  "    }\n" ++
  "    ctx.ap = ap;\n" ++
  (if hasF64 then "    ctx.fp = fp;\n" else "") ++
  "  }"

def emitManifestJS (cv : CompiledView) : String :=
  Id.run do
    let stringsJs := ", ".intercalate (cv.strings.toList.map jsEscapeString)
    let eventsJs  := ", ".intercalate (cv.delegatedEvents.toList.map jsEscapeString)

    let mut tmplEntries : List String := [s!"  {jsEscapeString cv.shellTmpl.html}"]
    for fl in cv.forLoops do
      tmplEntries := tmplEntries ++ [s!"  {jsEscapeString fl.tmpl.html}"]
    let templatesJs := ",\n".intercalate tmplEntries

    let mut hydrateEntries : List String := [emitHydrateShell cv.shellTmpl]
    for _ in cv.forLoops do
      hydrateEntries := hydrateEntries ++ ["  null"]
    let hydrateJs := ",\n".intercalate hydrateEntries

    let mut batchEntries : List String := ["  null"]
    for fl in cv.forLoops do
      batchEntries := batchEntries ++ [emitMountBatchFor fl]
    let batchJs := ",\n".intercalate batchEntries

    return "// Generated by Shief Lean 4 MetaM Compiler (ABI v1.1) — DO NOT EDIT\n\n" ++
      s!"export const STRINGS = [{stringsJs}];\n\n" ++
      s!"export const DELEGATED_EVENTS = [{eventsJs}];\n\n" ++
      s!"export const TEMPLATES = [\n{templatesJs},\n];\n\n" ++
      s!"export const HYDRATE = [\n{hydrateJs},\n];\n\n" ++
      s!"export const MOUNT_BATCH = [\n{batchJs},\n];\n"

def writeManifestFile (manifestPath : String) (cv : CompiledView) : IO Unit := do
  let path : System.FilePath := manifestPath
  if let some parent := path.parent then
    if parent.toString != "" then
      IO.FS.createDirAll parent
  IO.FS.writeFile path (emitManifestJS cv)

end Shief.Compiler
