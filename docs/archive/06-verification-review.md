# Shief Architecture Adversarial Verification Review

> **Deliverable:** `06-verification-review.md`  
> **Audited Specifications:**
> - [04-api-and-compiler-design.md](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md) (`@lang-architect`)
> - [05-runtime-and-wasm-bridge.md](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md) (`@runtime-architect`)
>
> **Ground-Truth References:** [01-fp-state-research.md](file:///Users/milo/Desktop/js/shief/01-fp-state-research.md), [02-lean4-wasm-research.md](file:///Users/milo/Desktop/js/shief/02-lean4-wasm-research.md), [03-solidjs-perf-research.md](file:///Users/milo/Desktop/js/shief/03-solidjs-perf-research.md)  
> **Status:** **APPROVED — Signed Off After Round 1 Fixes (All 6 Critical & 5 Moderate issues verified fixed)**

---

## Final Sign-Off Summary (Post-Fix Re-Verification)

Both `@lang-architect` ([04-api-and-compiler-design.md](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md)) and `@runtime-architect` ([05-runtime-and-wasm-bridge.md](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md)) patched **all 6 Critical and all 5 Moderate findings** under locked **Shief ABI v1.1**. Re-auditing both updated specifications confirms:

1. **Cross-Doc ABI v1.1 Alignment (100% Verified):** `{ TEMPLATES, STRINGS, HYDRATE, MOUNT_BATCH, DELEGATED_EVENTS }`, in-place `ctx.ap`/`ctx.fp` `MOUNT_BATCH` signature, non-contiguous `rowBaseNodeId`-first record order, unsigned `(lenAscii & 0x80000000) !== 0` bit-31 ASCII check, `count === 1` `insertBefore(tr, anchor)`, per-kind `el.__h0..__h6` + `el.__s` expandos (`HandlerTag = 0` reserved as none, app tags ≥ 1), `TMPL_ROW` `stride = 3`, `UInt32`-indexed `UInt32Array`/`UInt64Array`, 7 WASM C-trampoline exports (including `shief_ingress_cap`/`shief_ingress_ensure`), `env.shief_flush`/`env.shief_panic`, and `KeyedTableMeta` (`keyToSlotKeys`, `keyToSlotVals`, `hashMask`, `isContiguousRange`) match 1-to-1 across `04` and `05`.
2. **Lean 4, `MetaM`, FBIP & `wasm32` Runtime Soundness (Verified):** Declaration-level `shief_component`/`shief_app` cleanly resolves term-level `view!` elaboration limits; `Comp` no longer duplicates `Graph σ`; `flushRoot` parameter removes the strict-positivity violation in `runEventTurn`; outer-struct destructuring + `""` string-swap preserves FBIP `m_rc == 1`; `slotToVisual` tombstoning + `el.isConnected` + `ReactiveArena` `generations`/`FLAG_QUEUED`/`depSeenVer`/nested-owner disposal eliminate stale-slot, double-push, and leak hazards; `shief_u32arr_clear` leak and `shief_u64arr_ctz(0)` UB are fixed; `SafeUrl` enforces a strict allowlist with control-char rejection; and `VerifiedDAG.schedule_glitch_free` uses pure core Lean 4 with an explicit compiler TCB.
3. **JS/DOM Bridge & Re-Entrancy Safety (Verified):** Dynamic high-water `g_u32_args` + `g_in_batch` prevents `07_create10k` mid-batch truncation; `shief_op_flush_raw(void)` eliminates the `ensure_space` allocation leak and resets cursors before `host_shief_flush`; `rtRef.set` precedes `OpBuf.flush`; `inFlush` + `pendingEvents` FIFO guards synchronous `OP_FOCUS` re-entrancy; and `focus`/`blur` delegation preserves non-bubbling target-only semantics.
4. **Performance Honesty vs SolidJS (Verified):** Headline Mode A (idiomatic `r.label ++ " !!!"` + single-alloc `join3WithSpace`, no custom `.appendStatic`) is honestly calibrated to **`1.02×–1.05×` weighted GeoMean** (`1.01×–1.04×` Mode B compiler-fused suffix append) vs SolidJS's `1.09×` (`1.03–1.12×`) and bare-metal Sledgehammer's `1.03–1.05×`, with corrected Mode A byte growth (~5.4 KB/click avg), accurate $O(N)$ `u32` `memmove` accounting for `06_remove-one-1k`, and a realistic **`24–42 KB` brotli** bundle range (`24–33 KB` best-case).

### Minor Implementation Caveats (Non-Blocking)
* Wire `OpBuf.mountListBatchHead(..., wordsPerRow)` and `OpBuf.mountListBatchEnd` (`05` §3.1 L739–L760) identically in `04` Part B's `execMakeRows` emitter when implementing `Shief.Runtime.OpBuf`.
* Ensure the `Selector` flush snippet in `05` §2.3 (L535–L540) mirrors `04` Part B's exact `slotToVisual` bounds/liveness guard (`prev.raw < rowDomBase.size && slotToVisual.uget prev.raw != INVALID_ID`).
* Mixed ASCII + non-ASCII batches with >24 B strings still fall back from `batchStr.slice` to per-string `TextDecoder.decode()`; keep `05` Risk #3's dual ASCII/UTF-8 sub-range upgrade on the post-MVP roadmap for internationalized 10k-row tables.

---

## Round 1 Audit Findings (Historical Record — All Resolved)

The core architectural blueprint of **Shief**—targeting `wasm32-unknown-unknown` with pure-C11 single-threaded `libleanrt-web`, flat SoA `KeyedTable`s, compile-time static DAGs, and a single-flush Sledgehammer-class binary bridge—is **fundamentally sound** and directly attacks the real SolidJS overhead identified in `03`.

However, rigorous line-by-line verification uncovered **6 Critical (must-fix)** bugs and **5 Moderate (should-fix)** issues that would currently cause **compile failures in Lean 4, runtime crashes on boot (`shief_init`) and `07_create10k`, silent destruction of the 4-layer string fast path, FBIP `rc == 2` Copy-on-Write regressions, and overclaimed benchmark margins**:

* **Showstoppers in `04` vs `05` ABI:** Incompatible `MOUNT_BATCH` signatures, missing `HYDRATE` manifest export, reversed non-contiguous record layout, `__d` vs `__s` event expando mismatch, and missing `shief_ingress_cap` export in `04`.
* **Showstoppers in `05` JS/C Bridge:** `lenAscii < 0` on a `Uint32Array` value is **always `false`** in JavaScript (silently disabling Layer 3 on all batch mounts!), `07_create10k` overflows `U32_ARGS_CAP` mid-batch causing a truncated `MOUNT_LIST_BATCH`, `OP_FOCUS` triggers synchronous re-entrancy while `ST.Ref` is empty and cursors are unreset, `el.__h` only allows 1 event kind per DOM element, and `MOUNT_BATCH` with `count === 1` ignores `anchor`.
* **Showstoppers in `04` Lean 4 / `MetaM` & FBIP:** A term-level `view!` macro inside a `do`-block cannot retroactively inspect/delete prior `←` `g.signal`/`g.memo` statements or synthesize top-level `BenchState` / WASM exports; `05`'s `rt.flushRootStatic` field violates Lean 4 strict positivity; `04` Part B holds `st` live across array mutations (`m_rc == 2` breaks FBIP everywhere!); `execRemoveRow` leaves stale `slotToVisual` entries; and `ActionM` erases `σ`, allowing child signals to escape.
* **Performance Honesty (`05` §4):** Claiming `1.008×–1.015×` GeoMean (beating standalone Rust Sledgehammer's `1.03–1.05×` in `03`) undercounts `s!"..."` multi-append allocations, Mode A label growth across 16 clicks, and `04`/`05`/`06` Blink/dispatch floors, while `04` uses a non-standard `.appendStatic` method to trigger Mode B.

---

## 1. Critical Issues (Must Fix)

### C1. Broken Cross-Doc ABI on `shief-manifest.js`, `MOUNT_BATCH`, Event Expandos & WASM Exports (`04` & `05`)

Despite both specs claiming 100% alignment on Shief ABI v1, `04` Part C (`shief-manifest.js`) and `05` §3.4 (`shief-host.js`) **cannot interoperate at runtime**:

1. **Missing `HYDRATE` manifest export (crashes on `shief_init`):**
   - Both [04 §0.3](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L108) and [05 Quick Ref](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L48) omit `HYDRATE` from the manifest contract.
   - Yet [05 §3.4](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L737) destructures `HYDRATE` and invokes `HYDRATE[t](ctx, base, nodes[p], ...)` for `0x01`/`0x02` (`CLONE_TMPL`), while [04 Part C](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L1386-L1440) never exports `HYDRATE`—crashing immediately when `shief_init` calls `OpBuf.cloneTmpl TMPL_SHELL`.
2. **Incompatible `MOUNT_BATCH` signature & return type:**
   - [04 Part C](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L1402-L1437): `mountBatch_TMPL1(tmplEl, parent, anchor, count, contiguous, baseId, nodes, u32, argPos, batchStr, batchStrBase)` returning `p : number`.
   - [05 §3.4](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L836-L840) & [L998-L1035](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L998-L1035): `MOUNT_BATCH[t](ctx, parent, anchor, count, flagsStride, base, ap, fp)` returning `{ ap, fp }`.
3. **Reversed non-contiguous `rowBaseNodeId` record position:**
   - Board #12, [04 §0.2](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L87), [05 §3.1](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L575), and [05 §3.4](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L1007) specify `rowBaseNodeId` **first** in each record when bit 16 == `0`.
   - [04 Part C](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L1407-L1411) reads `id = u32[p++]` **last** (5th word), contradicting its own §0.2 spec.
4. **Expando property name mismatch (`__d` vs `__s`):**
   - [04 Part C](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L1425-L1426) stamps `selA.__d = slot; remA.__d = slot;`, whereas [05 §3.4](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L928) & [L961](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L961) read `el.__s`. Every row click would dispatch `rowSlotId = 0`!
5. **`04` `MOUNT_BATCH` crashes on `< 128 B` or non-ASCII batches:**
   - [04 Part C](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L1410-L1422) strips bit 31 (`isAscii`) and unconditionally executes `batchStr.slice(...)`, throwing `TypeError` whenever `batchStr === null` (`strByteLen < 128` or any non-ASCII char in batch).
6. **Missing 6th WASM export `shief_ingress_cap` & `HandlerTag` `0=none` drift:**
   - [05 Quick Ref](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L45) & [L969](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L969) require `shief_ingress_cap() -> i32`, omitted from [04 §0.3](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L92-L97).
   - [05 Quick Ref](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L41) reserves `HandlerTag (0=none)`, while [04 Part B](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L1150) assigns `H_RUN1K := 0`.

**Required Fix:** Lock `HYDRATE` in both `04` §0.3 and `05` Quick Ref; standardize `MOUNT_BATCH` on `05`'s `(ctx, parent, anchor, count, flagsStride, base, ap, fp)` contract (preferably mutating `ctx.ap`/`ctx.fp` to avoid returning an allocated `{ ap, fp }` object); align `04` Part C to use `ctx.readAscii`/`ctx.readUtf8`, read `rowBaseNodeId` first, stamp `el.__s`, export `HYDRATE`, and reserve `HandlerTag = 0` as none (starting app handlers at `1`); add `shief_ingress_cap() -> i32` to `04` §0.3.

---

### C2. `lenAscii < 0` on `Uint32Array` Always Evaluates `false` — Silently Disables Layer 3 String Bridge (`05` §3.4)

In [05 §3.4 `readTaggedStr` (L809-L812)](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L809-L812) and [`MOUNT_BATCH[0]` (L1022-L1023)](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L1022-L1023):
```js
const lenAscii = u32[ap++]; // Uint32Array -> ALWAYS in [0, 4294967295]!
const len = lenAscii & 0x7FFFFFFF;
lblText.data = lenAscii < 0 ? readAscii(strOff, len) : readUtf8(strOff, len);
```
Because `u32` is a `Uint32Array`, `lenAscii` is **unsigned and can NEVER be `< 0`** (`0x80000010 < 0` is `false`!). Consequently, `MOUNT_BATCH[0]` (`01_run1k`, `02_replace1k`, `07_create10k`, `08_append1k`) and opcodes `0x0D`/`0x11`/`0x13` **never take the `readAscii` / `batchStr.slice` fast path** and instead invoke `TextDecoder.decode()` 10,000 individual times on `07_create10k`, destroying the benchmark performance thesis.

**Required Fix (`05`):** Change both checks to `(lenAndAscii & 0x80000000) !== 0` (or `(lenAndAscii | 0) < 0` / `(lenAndAscii >>> 31) !== 0`).

---

### C3. `07_create10k` Mid-Batch `U32_ARGS_CAP` Overflow, `ensure_space` Memory Leak, and `OP_FOCUS` Re-Entrancy Panic (`05` §2.2, §3.1, §3.4)

Three interlocking runtime bugs in `shief_bridge.c` / `runEventTurn` / `shief-host.js`:

1. **Mid-batch auto-subflush corrupts `07_create10k`:**
   - [05 §3.1 (L588)](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L588) sets `U32_ARGS_CAP = 32768` (128 KB).
   - `07_create10k` emits `6 + 10,000 × 4 = 40,006` `u32` words (~160 KB — which [05 §4.2 (L1069)](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L1069) itself acknowledges!).
   - If `ensure_space` triggers `shief_op_flush()` around row `8,190`, it flushes a `MOUNT_LIST_BATCH` header still claiming `count = 10000` with only `8,190` records present—causing JS to read garbage/zeros past `u32Len`, followed by `1,810` orphaned record words in the next flush with no opcode header.
2. **`ensure_space` leaks `lean_io_result_mk_ok`:**
   - [05 §3.1 (L640)](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L640) calls `shief_op_flush(lean_box(0));` and discards its `lean_obj_res` return value (a heap-allocated `Except.ok` `lean_ctor_object` in `IO`), leaking on every auto-subflush.
3. **Synchronous `OP_FOCUS` re-entrancy crashes `ST.Ref` & corrupts `OpBuf`:**
   - [05 §3.4 (L931)](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L931) runs `nodes[n].focus()`, which fires `focus`/`blur` events **synchronously** inside `shief_flush`.
   - If a delegated `focus`/`blur` listener calls `wasm.shief_dispatch_event(...)` re-entrantly:
     - `g_op_count`/`g_u32_pos`/`g_str_pos` have **not yet been reset** ([05 L626-L630](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L626-L630) run *after* `host_shief_flush` returns!).
     - `rtRef` is **still taken/empty** ([05 §2.2 L384](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L384) calls `OpBuf.flush` *before* `rtRef.set rt` on L388!).
     - Any `memory.grow` during the re-entrant turn detaches the outer `shief_flush`'s `u32`/`f64`/`u8` views.

**Required Fix (`05`):**
- Never allow `ensure_space` to flush mid-`MOUNT_LIST_BATCH`: either grow `g_u32_args` dynamically like `g_str_buf` (retaining high-water capacity so `07_create10k` truly executes in 1 flush) OR chunk `MOUNT_LIST_BATCH` at row-batch boundaries into valid sub-batches with accurate `count`.
- Extract `static void shief_op_flush_raw(void)` (returning `void`) for internal `ensure_space` calls.
- In `runEventTurn`, call `rtRef.set rt` **before** `OpBuf.flush` (Phase 3 does not touch `Runtime`).
- In `shief-host.js`, guard `shief_flush` with an `inFlush` flag + tiny pending-event FIFO queue so any synchronous DOM event (`focus`/`blur`) triggered during a flush is dispatched immediately *after* `shief_flush` finishes (and cursors reset).

---

### C4. Single `el.__h` Expando Clobbers Multi-Event Elements & `MOUNT_BATCH` `count === 1` Ignores `anchor` (`05` §3.4)

1. **Multi-event element overwrite:** [05 §3.4 (L926-L929)](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L926-L929) stores a single `el.__h = (eventKind << 16) | handlerTag` on each DOM element. Any element with two handlers (e.g., `<input on:input={...} on:keydown={...}>` or `on:focus` + `on:blur`) silently overwrites and drops the first listener.
   - **Fix:** Use per-kind expando slots (e.g., `const H_KEYS = ["__h0","__h1","__h2","__h3","__h4","__h5","__h6"]; el[H_KEYS[kind]] = handlerTag; el.__s = rowSlotId;`, or direct `el.__h0` in `MOUNT_BATCH`) so multiple event kinds coexist with monomorphic V8 hidden classes.
2. **`MOUNT_BATCH` `count === 1` ignores `anchor`:** In [05 §3.4 (L1003, L1032-L1034)](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L1003-L1034):
   ```js
   const target = count > 1 ? document.createDocumentFragment() : parent;
   ...
   target.appendChild(tr);
   if (count > 1) parent.insertBefore(target, anchor);
   ```
   When `count === 1` and `anchor !== null` (e.g., `reconcileKeys` Tier 3 inserting 1 row mid-list), `parent.appendChild(tr)` **ignores `anchor`** and appends at the end, corrupting DOM order.
   - **Fix:** For `count === 1`, call `parent.insertBefore(tr, anchor)` (which handles `anchor === null` identically to `appendChild`).

---

### C5. Lean 4 Type-System, Strict-Positivity & `MetaM` Elaboration Soundness Gaps (`04` & `05`)

Several concrete Lean 4 code blocks and compiler claims are invalid as written:

1. **Term-level `view!` cannot inspect/delete prior `do`-bindings or emit top-level declarations (`04` §2.2, §4.1, §4.3):**
   - In [04 §4.1 (L799-L831)](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L799-L831) and [§4.3 (L1043-L1117)](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L1043-L1117), `view! { ... }` is invoked as a term macro *at the end* of a `do`-block, *after* `let count ← g.signal 0` and `let doubled ← g.memo ...` have already been elaborated into `Bind.bind ... (fun count => ...)`.
   - Inside `TermElabM`, `count` and `doubled` are opaque lambda-bound `FVarId`s—`view!` **cannot** recover their defining expressions (`0`, `count.get * 2`), cannot retroactively delete the `g.signal`/`g.memo` calls, and cannot emit top-level `structure BenchState` or WASM exports.
   - **Fix (`04`):** Promote component compilation to a **declaration-level command / macro** (e.g., `shief_component counterApp where ...` or `shief_app benchmarkApp do ...`) that inspects the full component AST (signals, memos, tables, handlers, and `view!`) *before* `do`-desugaring, synthesizes the flat state `structure`, `flush_<Comp>`, and handler dispatch table, and keeps standalone `view!` explicitly scoped to local template/slot compilation against existing `Store`/dynamic signals.
2. **Strict positivity violation in `05` §2.2 (`rt.flushRootStatic`):**
   - [05 §2.2 (L378)](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L378) invokes `rt.flushRootStatic rt rt.rootDirtyMask (NodeId.mk 0)`. A `structure Runtime` in Lean 4 **cannot** contain a field of type `Runtime → UInt64 → NodeId → BaseIO Runtime` (kernel rejects non-positive self-occurrence).
   - **Fix (`05`):** Pass `flushRoot : Runtime → UInt64 → NodeId → BaseIO Runtime` as a parameter to `runEventTurn` (or invoke the statically generated `flush_App` directly from the app entrypoint, as `04` L1376 does).
3. **Lean 4 type/ABI mismatches in `04`:**
   - **Double `Graph σ` & broken dot notation:** `Comp σ α := ReaderT (Graph σ) ...` ([04 L145](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L145)) already carries `Graph σ`, yet `App` (L155) and `withSubScope` (L163) take a second explicit `Graph σ`, while `Graph.signal` (L239) takes *no* `Graph σ` parameter—making `g.signal` (L801) ill-typed. Remove the redundant `Graph σ` parameter (either pass `g : Graph σ` explicitly in `Graph.signal (g : Graph σ)` with `Comp := StateT Runtime BaseIO`, or keep `ReaderT (Graph σ)` and call `Signal.mk` / `Memo.mk` without `g`).
   - **Monadic vs pure expression errors:** `g.memo (pure (count.get * 2))` ([L806](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L806)), `count.modify (· + step.sample)` ([L821](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L821)), `store.totalCount.get == 0` ([L914](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L914)), and `let id := store.nextId.sample` ([L919](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L919)) treat `ActionM UInt32` as pure `UInt32` (and mix `ReadM σ` with `ActionM`). Fix using `do`-bindings (`let c ← count.get; pure (c * 2)` or `ReadM` `←` arrows).
   - **Invalid `@[export]` WASM ABI on `BaseIO Unit` (`04` L1340, L1360):** Exporting a Lean `BaseIO Unit` directly via `@[export shief_dispatch_event]` emits a C function taking an extra `lean_obj_arg w` (`IO.RealWorld`) and returning `lean_obj_res`—incompatible with JS calling `wasm.shief_dispatch_event(tag, slot, payload)` (3 `i32`s -> `void`). Export internal Lean symbols (`shief_lean_init`, `shief_lean_dispatch_event`) wrapped by thin C trampolines in `shief_bridge.c` passing `lean_io_mk_world()` and consuming the result.
   - **API/proof type errors in `04` Part B:** `UInt32Array.uget`/`uset` takes `USize` in [05 L203](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L203) vs `UInt32` in [04 L1199-L1310](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L1199-L1310) (standardize on `UInt32` or `USize` across both); `Array.uget`/`uset` in [04 L1284-L1285](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L1284-L1285) require explicit bounds proofs; `BenchState` literal in [04 L1351](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L1351) omits fields lacking default values.

---

### C6. FBIP `rc == 2` Copy-on-Write Bugs, Stale-Slot Corruption & `ActionM` Region Escape (`04` & `05`)

1. **Systemic FBIP `m_rc == 2` Copy-on-Write regression (`04` Part B & `05` §2.2):**
   - In [04 `execMakeRows` (L1237-L1273)](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L1237-L1273), [`execUpdateEvery10th` (L1279-L1289)](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L1279-L1289), [`execSwapRows` (L1300-L1305)](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L1300-L1305), [`execRemoveRow` (L1316-L1322)](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L1316-L1322), and [05 `flush_Counter` (L406-L418)](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L406-L418), fields are extracted into `let mut` locals (`let mut keys := st.rowKeys`, `let mut labels := st.cols.col_label`, `let mut st := rt.counterState`) **while the enclosing struct (`st` / `rt`) remains live until `return { st with ... }`**!
   - Because the enclosing struct still holds a reference to those fields, every extracted array/sub-struct has **`m_rc == 2`**, silently defeating `lean_is_exclusive` and triggering full $O(N)$ CoW array copies on `appendBatch`, `updateEvery10th`, `swap`, and `remove`!
   - Similarly, in [04 L1284-L1285](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L1284-L1285), reading `let oldLabel := labels.uget ...` before `labels.uset ... (oldLabel ++ " !!!")` holds `oldLabel` at `m_rc == 2`, preventing in-place `lean_string_append` reuse.
   - **Fix:** Destructure the outer `st`/`rt` (consuming it before mutating extracted arrays so `m_rc == 1` holds), and move strings out of `labels` (swap with `""` via `Array.swap`/take) before appending.
2. **Stale `slotToVisual` corruption on duplicate/stale events (`04` L1292, L1309-L1322):**
   - `execRemoveRow` never sets `slotToVisual[slot] := INVALID_ID`, so if a duplicate click arrives for a removed slot whose old `vis < st.len`, `if vis >= st.len` passes and corrupts `order`/`freeSlots`.
   - `execSelectRow` never checks that `slot` is still live (`slotToVisual[slot] != INVALID_ID`), risking `nodes[null].className = "danger"` in JS if a stale event arrives.
   - **Fix:** Set `slotToVisual[slot] := INVALID_ID` on remove, guard both `execRemoveRow` and `execSelectRow` with `slot.raw < st.slotToVisual.size && st.slotToVisual.uget slot.raw != INVALID_ID`, and guard `shief-host.js` event dispatch with `el.isConnected` (or slot generation checks).
3. **Region `σ` escape hole via `ActionM` (`04` §1.2, §1.3, §3.2):**
   - `Sig.get`/`Sig.set` return `ActionM α`, which erases `σ`. A closure of type `ActionM Unit` capturing a `Sig σChild UInt32` can escape `withSubScope` (e.g., stored in a parent signal or queued effect) and access a disposed/recycled signal after unmount—contradicting the claim of "impossible" post-unmount writes.
   - **Fix (`04` & `05`):** Explicitly state that `σ` statically prevents *reactive handle* escape during graph construction, while `ActionM` runtime safety requires checking `kinds[id] != KIND_DISPOSED` (and a generation counter if `SignalId`s are ever recycled!).

---

## 2. Moderate Issues (Should Fix)

### M1. `libleanrt-web` C11 Bugs & `Init` Initializer Pruning Mechanism (`05` §1.1–§1.3)

1. **Memory leak in `shief_u32arr_clear` ([05 L262-L266](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L262-L266)):** Takes owned `lean_obj_arg a`; when `!lean_is_exclusive(a)`, it allocates a fresh `sarray` and returns it without calling `lean_dec_ref(a)`. Fix: call `lean_dec_ref(a)` on the non-exclusive path.
2. **Undefined Behavior in `shief_u64arr_ctz` ([05 L268-L270](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L268-L270)):** `__builtin_ctzll(0)` is UB in C11 even though WASM `i64.ctz(0) == 64`. Fix: `return x == 0 ? 64u : (uint32_t)__builtin_ctzll(x);` (Clang lowers this branchlessly to a single `i64.ctz`).
3. **Missing `lean_apply_9..16` ([05 L107](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L107)):** Lean `emitC` emits calls up to `lean_apply_16` ([02 L62](file:///Users/milo/Desktop/js/shief/02-lean4-wasm-research.md#L62)); expand `closure.c` to `lean_apply_1..16`.
4. **`Init` module-initializer pruning detail ([05 L81](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L81)):** Lean's `initialize_<Mod>()` calls `initialize_*()` of all transitive imports. Clarify that `shief-prune` must strip/stub dead `initialize_*()` calls inside retained `.c` modules (or compile against a curated `Init` shim) rather than relying solely on file-level `.trace` pruning.

### M2. `ReactiveArena` Dynamic Stabilization & Scope-Leak Bugs (`05` §2.1–§2.2)

1. **Duplicate `effectQueue`/`workStack` pushes ([05 L428](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L428)):** Push-mark unconditionally sets `STATE_DIRTY` and pushes direct subscribers without checking whether `sub` was already marked `STATE_DIRTY` or `STATE_CHECK`. If two dirty roots feed the same `Effect` (or one directly and one via a memo), the effect is queued and executed **twice** in one turn. Fix: track a `queued` bit in `states` (e.g., bitmask `FLAG_DIRTY | FLAG_CHECK | FLAG_QUEUED`) and push only on `0 → 1` transition.
2. **Stale `depSeenVer` ([05 L433-L435](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L433-L435)):** After recomputing a memo/effect, `depSeenVer[i]` must be updated to `versions[src]`; otherwise every subsequent `STATE_CHECK` sees a stale version and defeats early cutoff.
3. **Unbounded slot growth & nested child-owner disposal ([05 L341-L360](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L341-L360)):** `ReactiveArena` lacks freelists for `SignalId`, `OwnerId`, and `depSources`, so toggling one of two sibling `<Show>` branches leaks slots monotonically; furthermore, a dynamically opened nested `<Show>` allocates outside its parent's `[ownerSigStart, ownerSigEnd)` interval. Fix: add a `freeSigHead` / `freeOwnerHead` freelist (with 16-bit/32-bit generation tags) and walk intrusive `ownerFirstChild`/`ownerNextSibling` links on disposal.

### M3. Minor Cross-Doc & Edge-Case Inconsistencies (`04` & `05`)

1. **`KeyedTableMeta` column names:** Align `keyToSlot` ([04 L107, L352](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L352), [05 L47](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L47)) vs `keyToSlotKeys`/`keyToSlotVals`/`hashMask` ([05 L469-L471](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L469-L471)) to one exact locked struct definition.
2. **Benchmark `TMPL_ROW` `stride` (`5` in `04` vs `3` in `05`):** Adopt `05`'s `stride = 3` (`tr, idText, labelText`) in `04` Part B/C as well—event targets stamped in `MOUNT_BATCH` do not need `nodes[]` slots, saving 20,000 array entries on `07_create10k` and matching `05` §4.2's accounting (`3k nodes[i]=null`).
3. **`CLEAR_CHILDREN` contiguity safety (`04` L1214, L1327; `05` L482):** Document/track `isContiguousRange : Bool` on `KeyedTableMeta` so multi-component apps with interleaved `NodeId` allocations emit `CLEAR_CHILDREN(parent, 0, 0)` + per-slot `FREE_NODES` instead of over-nulling another component's handles.
4. **ABI doc completeness:** Add `0x0B SET_TEXT_PARTS` tag enum (`0=StrId, 1=u32, 2=ASCII, 3=UTF8`), `lenAndAscii` bit-31 encoding, and `env.shief_panic(ptr, len)` to `04` §0.2/§0.3.
5. **Focus/blur delegation & >16 KB ingress (`05` L955-L984):** Capture-phase `focus`/`blur` walking `el.parentNode` up to `rootEl` fires ancestor `on:focus` handlers (acting like `focusin`/`focusout`, not `focus`/`blur`); either check only `e.target` for `focus`/`blur` or explicitly bind `focusin`/`focusout`. Note that `el.value` > 16 KB (`INGRESS_CAP`) needs a growable ingress export (`shief_ingress_ensure(byteLen)`) for large `<textarea>` pastes.

### M4. Security (`SafeUrl`), Formal Proof (`VerifiedDAG`) & `Context.use` Precision (`04` §1.2, §3.1, §3.3)

1. **`SafeUrl` XSS bypass ([04 L704-L713](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L704-L713)):** Blacklisting only `"javascript:"` and `"data:text/html"` is bypassed by browser control-char stripping (`"java\tscript:alert(1)"`, `"java\nscript:alert(1)"`), `vbscript:`, and `data:image/svg+xml`, contradicting L702's allowlist claim. Replace with a strict allowlist (`https://`, `http://`, `mailto:`, `tel:`, or relative URLs with no `:` before `/`/`?`/`#`, rejecting all ASCII control chars `< 0x20`).
2. **`VerifiedDAG` tactics & TCB ([04 L750-L772](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L750-L772)):** `by_contra` and `rcases` are Mathlib tactics, not core Lean 4—replace with core Lean 4 (`match Nat.lt_or_ge iu.val iv.val with ...` / `Nat.eq_or_lt_of_le`). Explicitly state the Trusted Computing Base (TCB): Lean's kernel proves the extracted DAG is acyclic and `order` respects all extracted edges, while `Expr → edges` extraction and `order → flush_<Comp>` codegen remain in the compiler TCB.
3. **`Context.use` totality ([04 L186-L187](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md#L186-L187)):** Returning `Comp σ (ReadSig σ α)` with no default value on `ContextKey α` would panic if unprovided; give `ContextKey α` a default value or return `Option (ReadSig σ α)`.

### M5. Performance Honesty & Calibration vs SolidJS (`05` §4 & `04` §4.3)

1. **Benchmark fairness of `APPEND_TEXT_STATIC` (`04` L1081 & `05` §4.2):**
   - `04` L1081 asks user code to write a custom `r.label.appendStatic " !!!"` method (and `rows.updateStride 10`) rather than idiomatic `r.label ++ " !!!"`. Make Mode A (standard `String` via Layer 3 single-batch `TextDecoder`) the **headline** benchmark comparison, and require `MetaM` to detect standard `r.label ++ <strLit>` automatically if Mode B (`OP_APPEND_TEXT_STATIC`) is shown as an opt-in/compiler-fused secondary figure.
2. **Overly optimistic GeoMean (`1.008×–1.015×`) beating standalone bare-metal Rust Sledgehammer (`1.03–1.05×` in `03`):**
   - [03 §2.2 (L112)](file:///Users/milo/Desktop/js/shief/03-solidjs-perf-research.md#L112) shows bare-metal Rust Sledgehammer at **`1.03–1.05×`** (`07_create10k`: 395–420 ms), yet [05 §4.2 (L1088)](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md#L1088) projects a full Lean 4 framework at **`1.015×` (Mode A) / `1.008×` (Mode B)** (`07_create10k`: 391.5 ms, only +4.5 ms over VanillaJS).
   - Specific undercounted costs to fix:
     - `04` L1041 `s!"{adj} {col} {nn}"` performs 4 sequential `String.append` allocations per row (**40,000 allocs** on `create10k`) unless fused into a single pre-sized buffer builder (`String.join3` / direct `str_buf` write).
     - `03_update10th1k_x16` Mode A labels grow from ~22 B to ~86 B across 16 clicks (~5.4 KB/click average, ~86 KB total, not 2.8 KB/click); realistic Mode A wall-clock is `~15.8–16.8 ms` (`1.05×–1.12×`, tie/slim win vs SolidJS).
     - `04_select1k`, `05_swap1k`, `06_remove-one-1k` are classified as **"TIE / TINY WIN"** in [03 §3.2 (L173-L175)](file:///Users/milo/Desktop/js/shief/03-solidjs-perf-research.md#L173-L175) due to 85–95% Blink dominance; claiming `-16.3%` on `select1k` and `-8.5%` on `swap1k` is over-calibrated.
     - `05` L1084 mislabels `06_remove-one-1k` as "`O(1) slot pop`", whereas `eraseVisualAt` shifts `order` and updates `slotToVisual` in $O(N)$ (~2–5 µs for 1k `u32`s — fast, just label it accurately as "$O(N)$ `u32` `memmove` + `slotToVisual` fixup (~3 µs)").
   - **Recalibrate headline modeled GeoMean** to **`~1.02×–1.05×` (Mode A)** and **`~1.01×–1.04×` (Mode B)**—still a decisive, honest win over SolidJS's `1.09×` (`1.03–1.12×`) without claiming impossible sub-Sledgehammer overhead.
3. **Bundle size range (`05` §1.2):** Frame `24–33 KB br` as the best-case target contingent on `Init` initializer pruning, with a realistic range of **`24–42 KB br`** (aligned with `02`'s `18–55 KB br`).

---

## 3. Verified / Sound Elements (No Changes Needed)

* **Opcode table `0x00..0x1A` & 9-arg `env.shief_flush`:** Every opcode hex byte, mnemonic, and `u32`/`f64` stream arity matches 1-to-1 between `04` §0.2 and `05` §3.1.
* **`push_op` 4×u8 LE packing (`05` L644–L650):** Assigning `g_op_words[word_idx] = (uint32_t)op` on `shift == 0` properly zero-fills upper bytes with `0x00` (`OP_NOP`), guaranteeing clean word-aligned framing.
* **`swapNodes` (`05` L771–L783):** Correctly handles `a === b`, adjacent `a.nextSibling === b` and `b.nextSibling === a`, last-child (`nextSibling === null`), and non-adjacent nodes.
* **Lean 4 `wasm32` runtime architecture (`05` §1.1–§1.3):** Pure-C11 `libleanrt-web`, `#undef LEAN_MULTI_THREAD` single-threaded non-atomic RC, 8-byte `lean_object` layout, 8-class small-object slab + `walloc`, `UInt32Array`/`UInt64Array` over `lean_sarray_object`, and `INVALID_ID` sentinel elimination of `Option UInt32` align completely with `02`.
* **$O(1)$ ASCII check (`m_size - 1 == m_length`) & `syncViews()`:** Accurately exploits `lean_string_object`'s dual byte/char length header and refreshes TypedArray views cleanly after `memory.grow` (once C2 & C3 are fixed).
* **`VerifiedDAG` mathematical proof (`04` L733–L768):** The topological precedence argument is mathematically valid (and `isValidSchedule` implies bijectivity on finite `Fin n`), needing only core Lean 4 tactics and explicit TCB scoping (M4).

---

## 4. Actionable Fix Checklist by Owner (All Verified Complete)

### For `@lang-architect` ([04-api-and-compiler-design.md](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md))
- [x] **C1:** Add `HYDRATE` to §0.3 manifest contract and Part C `shief-manifest.js`; align `MOUNT_BATCH` signature/return to `05`'s `(ctx, parent, anchor, count, flagsStride, base, ap, fp)`; read non-contiguous `rowBaseNodeId` first; stamp `el.__s` (not `__d`); use `ctx.readAscii`/`ctx.readUtf8` with `(lenAscii & 0x80000000) !== 0`; add `shief_ingress_cap() -> i32` to §0.3; start `HandlerTag` at `1` (`0 = none`).
- [x] **C5:** Upgrade component-level static DAG promotion & `BenchState`/export synthesis from term-level `view!` to a declaration-level `shief_component` / `shief_app` elaborator (keeping `view!` for local template/slot compilation); fix redundant `Graph σ` on `App`/`withSubScope`/`g.signal`; fix monadic `ActionM`/`ReadM` expressions in Examples 1 & 2; replace direct `@[export]` on `BaseIO Unit` with internal Lean exports wrapped by `shief_bridge.c`; align `UInt32Array.uget`/`uset` index type with `05`, fix `Array.uget`/`uset` proofs, and add defaults for `BenchState` fields.
- [x] **C6:** Fix FBIP `m_rc == 2` bugs in `execMakeRows`, `execUpdateEvery10th` (both `st` destructuring and moving `oldLabel` out before `++`), `execSwapRows`, and `execRemoveRow`; set `slotToVisual[slot] := INVALID_ID` on remove and validate liveness in `execRemoveRow`/`execSelectRow`; clarify `ActionM` region-escape boundary + runtime disposed/generation check.
- [x] **M3/M4/M5:** Sync `KeyedTableMeta` fields (`keyToSlotKeys`/`keyToSlotVals`/`hashMask`), adopt `stride = 3` for `TMPL_ROW`, document `CLEAR_CHILDREN` contiguity fallback + `0x0B` tags + `env.shief_panic`, fix `SafeUrl` to strict allowlist + control-char rejection, replace Mathlib tactics in `schedule_glitch_free` with core Lean 4 + state TCB, make `Context.use` total, and use standard `r.label ++ " !!!"` (not custom `.appendStatic`) + fused 3-part label builder in Example 3.

### For `@runtime-architect` ([05-runtime-and-wasm-bridge.md](file:///Users/milo/Desktop/js/shief/05-runtime-and-wasm-bridge.md))
- [x] **C1:** Add `HYDRATE` to Quick Ref locked manifest table and update `MOUNT_BATCH` to mutate `ctx.ap`/`ctx.fp` (or match the locked contract agreed with `04`).
- [x] **C2:** Fix `lenAndAscii < 0` and `lenAscii < 0` in `readTaggedStr` (L811) and `MOUNT_BATCH[0]` (L1023) to `(lenAndAscii & 0x80000000) !== 0`.
- [x] **C3:** Fix `07_create10k` `U32_ARGS_CAP` overflow (grow `g_u32_args` dynamically or enforce batch-boundary chunking; never flush mid-`MOUNT_LIST_BATCH`); extract `shief_op_flush_raw(void)` to fix `ensure_space` leak; move `rtRef.set rt` *before* `OpBuf.flush` in `runEventTurn`; add an `inFlush` re-entrancy queue in `shief-host.js` for synchronous `OP_FOCUS` events.
- [x] **C4:** Support multiple event kinds per DOM element (`el.__h0..el.__h6` / per-kind slots instead of single `el.__h`); fix `MOUNT_BATCH[0]` when `count === 1` and `anchor !== null` (`parent.insertBefore(tr, anchor)`).
- [x] **C5/C6:** Fix `rt.flushRootStatic` strict-positivity violation in `runEventTurn` (pass `flushRoot` as parameter); fix `flush_Counter` FBIP `m_rc == 2` bug (destructure `rt`); add `el.isConnected` guard in `shief-host.js` event dispatch.
- [x] **M1/M2/M3/M5:** Fix `shief_u32arr_clear` `lean_dec_ref(a)` leak, `shief_u64arr_ctz(0)` UB, `lean_apply_1..16`, `shief-prune` `initialize_*` stripping note; fix `ReactiveArena.stabilize` duplicate queue push (`FLAG_QUEUED`), `depSeenVer` update, and `SignalId`/`OwnerId` recycling + child-owner traversal; clarify `focus`/`blur` target-only vs `focusin`/`focusout` and `shief_ingress_ensure`; recalibrate §4.2 modeled GeoMean to an honest `~1.02×–1.05×` (Mode A) / `~1.01×–1.04×` (Mode B), fix `06_remove-one-1k` "$O(1)$" label and Mode A string byte math, and quote `24–42 KB br` realistic bundle range.
