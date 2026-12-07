# Shief Runtime, WebAssembly Toolchain & DOM Bridge Specification

> **Deliverable**: `05-runtime-and-wasm-bridge.md`  
> **Companion Specification**: [04-api-and-compiler-design.md](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md)  
> **Locked ABI**: **Shief ABI v1.1** (shared across `04` and `05`)  
> **Foundational Research**: [01-fp-state-research.md](file:///Users/milo/Desktop/js/shief/01-fp-state-research.md), [02-lean4-wasm-research.md](file:///Users/milo/Desktop/js/shief/02-lean4-wasm-research.md), [03-solidjs-perf-research.md](file:///Users/milo/Desktop/js/shief/03-solidjs-perf-research.md)

---

## Executive Summary & Architecture Overview

**Shief** is a Lean 4 → `wasm32-unknown-unknown` web UI framework engineered to combine strict functional programming ergonomics with a runtime that **measurably outperforms SolidJS** on real Chrome `js-framework-benchmark` workloads (targeting a **`1.02×–1.05×`** headline Mode A weighted geometric mean—or **`1.01×–1.04×`** with compiler-fused Mode B suffix appends—vs. SolidJS's `1.04×–1.12×` and VanillaJS's `1.00×–1.02×`) while remaining under a **`< 30–50 KB` brotli** total transfer budget (WASM + JS host).

Beating SolidJS from WebAssembly is impossible through naive compilation. Blink's C++ Style/Layout/Paint pipeline forms an immovable **60%–95%** floor, and SolidJS already eliminates Virtual DOM diffing via `<template>` cloning, `firstChild`/`nextSibling` walkers, delegated events, and $O(1)$ `createSelector`. Shief beats SolidJS by attacking the remaining **15%–40% script/reactive overhead slice** across three tightly integrated architectural layers:

1. **Pure-C11 `libleanrt-web` on `wasm32-unknown-unknown`**: Eliminates C++ exceptions, `libuv`, `pthreads`, `GMP`, and `mimalloc`; compiles Lean's Perceus reference counting to single-threaded non-atomic `i32` arithmetic (`#undef LEAN_MULTI_THREAD`); pairs a segregated small-object slab allocator with static linear-memory scratch arenas; and systematically prevents the **`wasm32` 32-bit scalar boxing trap** via unboxed `UInt32Array`/`UInt64Array` (`lean_sarray_object`), unboxed struct tails, borrowed `@&` FFI, and exclusive `ST.Ref` (`lean_st_ref_take`/`set`) FBIP mutation.
2. **Hybrid Static-First `ReactiveArena` & SoA `KeyedTable`**: Compile-time static DAGs (`flush_<Comp>`) eliminate 100% of SolidJS's per-row reactive heap objects (8–12 JS objects/row = 80k–120k GC objects on `create10k`), dynamic subscriber tracking, and `Owner` teardown trees. Dynamic topologies (`Show`/`Switch`) fall back cleanly to a flat integer-indexed SoA 3-state (`Clean`/`Check`/`Dirty`) arena with interval-range `OwnerId` bulk disposal and **zero RC cycles by construction**.
3. **Sledgehammer-Class Single-Flush Binary Bridge (`shief-host.js`)**: Zero per-DOM-operation WASM→JS crossings. Lean writes via `@[extern]` C shims into 4 linear-memory streams (4×u8 packed `u32` opcodes, aligned `u32` args, aligned `f64` args, contiguous UTF-8 string arena) flushed in **one single `env.shief_flush(...)` call per event turn**. Combines synchronous WASM-allocated dense `NodeId` handles, a **4-layer string bridge** exploiting Lean's $O(1)$ `m_size - 1 == m_length` ASCII check, JS-side `MOUNT_LIST_BATCH` `<template>` cloning loops, $O(1)$ `CLEAR_CHILDREN`, and single-listener 3-`i32` root event delegation.

```mermaid
flowchart LR
    DOM["Browser DOM Event"] -->|"1 delegated listener"| HostEvt["shief-host.js<br/>Read el.__h0..__h6, el.__s"]
    HostEvt -->|"shief_dispatch_event(tag, slot, payload)<br/>(3 × i32; 1 JS→WASM call)"| Handler["Lean Event Handler<br/>ST.Ref.take(Runtime) [rc==1]"]
    Handler -->|"dirtyMask : UInt64"| StaticDAG["Phase 1: Static DAG<br/>flush_&lt;Comp&gt; (monomorphic)"]
    StaticDAG -->|"if arena.hasDirty"| DynArena["Phase 2: Dynamic Arena<br/>3-state SoA stabilize()"]
    StaticDAG -->|"KeyedTable SoA"| Keyed["KeyedTable Reconciler<br/>O(1) Selector / Swap / LIS"]
    DynArena --> OpBuf
    StaticDAG --> OpBuf
    Keyed --> OpBuf["@[extern] C OpBuf Shims<br/>4 linear-memory streams"]
    OpBuf -->|"Phase 3: env.shief_flush(...)<br/>(1 WASM→JS call)"| Decoder["shief-host.js<br/>4-op u32 loop + MOUNT_BATCH<br/>+ 4-layer string bridge"]
    Decoder -->|"Batched C++ Blink ops"| DOM
    OpBuf -->|"Phase 4: post-stabilization"| Effects["EffectQueue.drain()<br/>fetch / timers / async"]
```

---

### Locked Shared ABI v1.1 Quick Reference (100% Aligned with `04`)

| Category | Exact Locked Symbol / Layout |
| :--- | :--- |
| **Handle Types (`Shief.Runtime.Types`)** | `SignalId`, `SlotId`, `NodeId` (`0`=root, `0xFFFF_FFFF`=null/append), `OwnerId` (`0`=root) wrap `UInt32` (`INVALID_ID := 0xFFFF_FFFF`). `TemplateId`, `StrId` (`0`=`""`), `HandlerTag` (`0`=none; app handlers start at `1`) wrap `UInt16`. `EventKind` wraps `UInt8` (`0=click, 1=input, 2=change, 3=keydown, 4=submit, 5=focus, 6=blur`). User `Sig σ α`/`ReadSig σ α` are 1-field phantom wrappers over `SignalId` (unboxed 4B on `wasm32`). |
| **Packed Scalar Arrays** | Custom `UInt32Array` (`elem_size=4`), `UInt64Array` (`elem_size=8`) over `lean_sarray_object` indexed by **`UInt32`** (matching 32-bit `wasm32` `size_t`, zero `.toUSize` churn), alongside `ByteArray` (`1`) and `FloatArray` (`8`). |
| **OpBuffer Streams (`Shief.Runtime.OpBuf.*`)** | `op_words : u32[]` (4×u8 packed LE), `u32_args : u32[]` (growable high-water buffer), `f64_args : f64[]`, `str_buf : u8[]` (UTF-8, growable high-water buffer). Opcodes `0x00 NOP` .. `0x1A FOCUS`. |
| **Host Imports (`env.*`)** | `env.shief_flush(opPtr, opWordLen, u32Ptr, u32Len, f64Ptr, f64Len, strPtr, strByteLen, strFlags)` (`strFlags & 1 == allAscii`); `env.shief_panic(ptr, len)`. |
| **WASM Exports (C Trampolines)** | `shief_init(rootNodeId: i32)`, `shief_dispatch_event(handlerTag: i32, rowSlotId: i32, eventPayload: i32)`, `shief_ingress_ptr() -> i32`, `shief_ingress_cap() -> i32`, `shief_ingress_ensure(byteLen: i32) -> i32`, `shief_flush_tick(nowMs: f64)`, `shief_on_async_resolve(reqId: i32, statusCode: i32, byteLen: i32)`. |
| **Static DAG & Hybrid Turn** | `@[inline] def flush_<Comp> (rt : Runtime) (dirtyMask : UInt64) (baseNode : NodeId) : BaseIO Runtime` threaded linearly via `ST.Ref.take`/`set`. Turn order: Handler → `flush_<Comp>` → `ReactiveArena.stabilize` (if `hasDirty`) → `rtRef.set rt` → `OpBuf.flush` → `EffectQueue.drain`. |
| **`KeyedTableMeta` SoA Columns** | `len`, `cap`, `parentNode`, `anchorNode`, `tmplId`, `stride` (`3` for benchmark row), `hasCleanup : Bool`, `isContiguousRange : Bool`, `prevSelectedSlot`, `currSelectedSlot`, `rowKeys`, `rowDomBase`, `order`, `slotToVisual`, `freeSlots`, `dirtyBits : UInt64Array`, `keyToSlotKeys`, `keyToSlotVals`, `hashMask`, plus `deriving Store` user columns `col_*`. |
| **Compiler-Emitted JS Manifest** | `{ TEMPLATES : string[], STRINGS : string[], HYDRATE : Function[], MOUNT_BATCH : Function[], DELEGATED_EVENTS : string[] }`. `MOUNT_BATCH[t](ctx, parent, anchor, count, flagsStride, firstBase)` mutates `ctx.ap`/`ctx.fp` in place (zero return-object alloc). Per-kind event expandos: `el.__h0`..`el.__h6` = `handlerTag`, `el.__s` = `rowSlotId`. |

---

## 1. Lean 4 → `wasm32-unknown-unknown` Toolchain & `libleanrt-web`

### 1.1 End-to-End Build Pipeline

Lean 4's compiler lowers surface syntax through **LCNF (Lean Compiler Normal Form)**—performing monomorphization, closure conversion, borrow inference (`@&`), and Perceus RC/`reset`/`reuse` insertion—and emits **pure C11** (`emitC`). Shief builds an Ahead-of-Time (AOT) compilation driver (`shief build`, modeled on `Millillion/lasm`'s Lake `.trace` pruning) that bypasses Emscripten entirely and compiles straight to freestanding **`wasm32-unknown-unknown`**.

```mermaid
flowchart TD
    Src["Lean 4 App & Shief.* Sources"] -->|"1. lake build (Lean 4 Frontend + MetaM UI Compiler)"| Artifacts
    Artifacts["Emitted Artifacts:<br/>• Lean-emitted C11 (.c)<br/>• Lake .trace dependency graph<br/>• shief-manifest.js (TEMPLATES, STRINGS, HYDRATE, MOUNT_BATCH)"]
    Artifacts -->|"2. shief-prune (.trace + symbol reachability)"| ReachC["Reachable App + Minimal Init .c Units<br/>(Dead Init.Data.Format / IO.FS / Repr stripped)"]
    RT["libleanrt-web (pure C11, ~1.25k LOC)<br/>+ shief_bridge.c (OpBuf + FFI shims)"] --> Clang
    ReachC --> Clang["3. clang --target=wasm32-unknown-unknown<br/>-O3 -flto=thin -ffunction-sections -fdata-sections<br/>-mbulk-memory -msign-ext -mnontrapping-fptoint"]
    Clang -->|"Bitcode / .o"| Ld["4. wasm-ld --no-entry --gc-sections --lto-O3 --strip-all<br/>--initial-memory=262144"]
    Ld -->|"Raw app.wasm"| Opt["5. Binaryen wasm-opt -Oz --converge<br/>(or -O3 for benchmark peak)"]
    Opt -->|"app.wasm (~22-40 KB br)"| Bundle["Final Web Bundle:<br/>app.wasm + shief-host.js + shief-manifest.js"]
    Artifacts -->|"shief-manifest.js (~1-3 KB br)"| Bundle
```

#### Why `wasm32-unknown-unknown` (and Never `wasm64` or Emscripten/WASI)
1. **Half Pointer Width & Doubled Cache Density**: Every `lean_array_object`, `lean_ctor_object`, and `lean_closure_object` holds `lean_object*` pointers. On `wasm32`, pointers are 4 bytes instead of 8 bytes—doubling L1/L2 cache density and halving linear-memory bandwidth during 10k-row traversals.
2. **Zero Software Bounds Checks**: V8 and SpiderMonkey map a 4 GB virtual-memory guard region for `wasm32` linear memories, eliding software bounds checks on loads/stores. `wasm64` disables this optimization and injects explicit 64-bit bounds checks on hot memory accesses.
3. **Zero Emscripten / WASI Shim Bloat**: No POSIX filesystem, no JS syscall table, no `SharedArrayBuffer`/`COOP`/`COEP` headers, universal mobile/desktop browser support.

#### Stage-by-Stage Concrete Toolchain Flags

| Stage | Command / Pass | Purpose & Key Flags |
| :--- | :--- | :--- |
| **1. Lean + `MetaM` Emit** | `lake build -- -Dcompiler.extract_closed=true` | Runs Shief's `view!`/`deriving Store` elaborators (emitting `shief-manifest.js` via an IO/environment extension dump) and compiles Lean to C11. `extract_closed=true` hoists static `String` and `ctor` literals into module-init persistent objects (`m_rc = 0`). |
| **2. `.trace` Reachability & Initializer Pruning** | `shief-prune --roots shief_init,shief_dispatch_event,shief_flush_tick,shief_on_async_resolve` | Parses Lake `.trace` files and emitted C symbol references to collect *only* transitively reachable `.c` units. Because Lean's `initialize_<Mod>()` transitively invokes `initialize_*()` of every imported module, `shief-prune` also strips/stubs unreachable `initialize_*()` call sites inside retained `.c` units (or links against a curated minimal `Init` shim)—preventing dead pulls of `Init.Data.Format`, `Std.Format`, `IO.FS`, and `Repr` instances that otherwise add 200–600 KB of bloat. |
| **3. C11 → WASM Object** | `clang --target=wasm32-unknown-unknown -std=c11 -O3 -flto=thin -ffunction-sections -fdata-sections -fno-exceptions -fno-rtti -nostdlib -mbulk-memory -msign-ext -mnontrapping-fptoint -ULEAN_MULTI_THREAD -DLEAN_SMALL_ALLOCATOR -DSHIEF_WASM32` | Compiles Lean-emitted C11 and `libleanrt-web`. `-mbulk-memory` lowers `memcpy`/`memset` to native WASM `memory.copy`/`memory.fill` instructions (critical for `str_buf` writes and `UInt32Array` shifts). `-msign-ext` and `-mnontrapping-fptoint` avoid multi-instruction software polyfills. |
| **4. Link & LTO DCE** | `wasm-ld --no-entry --gc-sections --lto-O3 --strip-all --initial-memory=262144 --max-memory=67108864 --export=shief_init --export=shief_dispatch_event --export=shief_ingress_ptr --export=shief_ingress_cap --export=shief_ingress_ensure --export=shief_flush_tick --export=shief_on_async_resolve` | Links bitcode with whole-program ThinLTO + `--gc-sections`. Starts at just **256 KB (4 pages)** of linear memory so `ready memory` stays minimal, growing dynamically up to 64 MB only if an app allocates large datasets. |
| **5. Binaryen Post-Opt** | `wasm-opt -Oz --enable-bulk-memory --enable-sign-ext --enable-nontrapping-float-to-int --converge app.raw.wasm -o app.wasm` | Runs dead-argument elimination, local coalescing, function merging, and instruction simplification—typically shrinking `.wasm` by an additional **15%–25%**. (Release builds offer `--opt-profile=speed` using `-O3` for ~2–3% faster tight loops at +10% size.) |

---

### 1.2 Minimal Pure-C11 `libleanrt-web` Architecture (~1,250 LOC)

Lean 4's emitted C files are **pure C11**—they never use C++ classes, templates, or exceptions. Replacing stock C++ `libleanrt` with a cleanroom pure-C11 `libleanrt-web` eliminates **every** heavy native dependency:

| Eliminated Stock Dependency | Stock Cost on WASM | `libleanrt-web` Replacement |
| :--- | :--- | :--- |
| **C++ stdlib + `-fexceptions`** | 150–400 KB + JS/WASM EH unwind tables | Pure C11; `lean_panic_fn` logs `(ptr, len)` via `env.shief_panic` and executes `__builtin_trap()`. |
| **`libuv`** | POSIX/Emscripten event-loop emulation (~200+ KB) | Deleted. Browser event loop (`addEventListener`, `queueMicrotask`, `rAF`, `fetch`) drives WASM via exports. |
| **`pthreads` / `LEAN_MULTI_THREAD`** | Atomic RMW (`i32.atomic.rmw`) on every RC op + COOP/COEP | `#undef LEAN_MULTI_THREAD`. 100% single-threaded non-atomic `i32` RC. |
| **`GMP` (`USE_GMP=ON`)** | 150–300 KB cross-compiled bignum library | Deleted (`USE_GMP=OFF`). Inline 31-bit tagged `Nat` fast path; optional ~2.5 KB pure-C limb fallback (`mpn_lite.c`) dead-stripped unless reachable. |
| **`mimalloc`** | 80–150 KB concurrent heap allocator | ~250 LOC segregated small-object slab allocator (8 size classes) + ~300 LOC `walloc`-style large-block allocator over `__builtin_wasm_memory_grow`. |

#### `libleanrt-web` Source Module Inventory (~1,250 LOC)

| File | LOC | Implemented Lean C ABI Surface |
| :--- | :---: | :--- |
| `include/lean/lean.h` (web profile) | ~220 | Exact upstream-compatible 8B `lean_object` header, `lean_ctor_object`, `lean_array_object`, `lean_sarray_object`, `lean_string_object`, `lean_closure_object`, `lean_ref_object`, single-threaded inline RC & scalar helpers. |
| `src/alloc.c` | ~280 | 8-class small-object slab freelist (`8, 16, 24, 32, 48, 64, 96, 128` bytes, 4 KB pages) + segregated-fit large allocator (`lean_alloc_object` / `lean_free_object`) over `memory.grow`. |
| `src/rc.c` | ~140 | `lean_dec_ref_cold` (iterative intrusive worklist using `m_rc`—zero recursion stack overflow!), `lean_mark_persistent`, `lean_del_ctor`/`array`/`closure`. |
| `src/closure.c` | ~190 | `lean_alloc_closure`, `lean_apply_1`..`lean_apply_16`, `lean_apply_n`, `lean_apply_m` (arity dispatch via `call_indirect`, matching full Lean `emitC` arity table). |
| `src/array.c` | ~130 | `lean_alloc_array`, `lean_array_push`, `lean_array_uset`, `lean_array_swap`, `lean_array_pop`, `lean_copy_expand_array` (in-place when `lean_is_exclusive`). |
| `src/sarray.c` | ~120 | `lean_alloc_sarray`, `lean_byte_array_push`, plus Shief's `shief_u32arr_*` and `shief_u64arr_*` unboxed scalar array primitives. |
| `src/string.c` | ~160 | `lean_mk_string_from_bytes`, `lean_string_append`, `lean_string_eq`, `lean_string_hash`, `lean_utf8_strlen` (ASCII word-at-a-time SWAR fast-path). |
| `src/st_ref.c` & `src/nat_panic.c` | ~110 | `lean_st_mk_ref`, `lean_st_ref_get`/`set`/`take`/`swap`, `lean_nat_*` slow-path traps/small fallback, `lean_panic_fn`. |
| `src/shief_bridge.c` | ~230 | Static linear-memory `OpBuffer` streams, `g_ingress_buf`, all `@[extern]` `shief_op_*` shims, WASM export wrappers. |

#### Exact `lean_object` Memory Layout & Single-Threaded Non-Atomic RC

On `wasm32` (`sizeof(void*) == 4`, `sizeof(size_t) == 4`), every heap object starts with the exact upstream 8-byte header:

```c
// Exact 8-byte header matching upstream Lean 4 on wasm32 (4-byte aligned)
typedef struct {
    int32_t  m_rc;        // 0 = persistent/static, >0 = local RC (never negative on ST WASM!)
    uint16_t m_cs_sz;     // exact byte size for small-slab lookup (<= 128B), 0 for large allocs
    uint8_t  m_other;     // ctor: num_objs | sarray: elem_size (1, 4, 8) | closure: unused
    uint8_t  m_tag;       // 0..243 ctor | 245 Closure | 246 Array | 248 SArray | 249 String | 251 Ref
} lean_object;

// Single-threaded non-atomic RC: compiles to 4-6 WASM i32 instructions, ZERO atomics!
static inline void lean_inc_ref(lean_object * o) {
    if (__builtin_expect(o->m_rc > 0, 1)) {
        o->m_rc++;
    }
}

static inline void lean_dec_ref(lean_object * o) {
    if (__builtin_expect(o->m_rc > 1, 1)) {
        o->m_rc--;
    } else if (o->m_rc != 0) {
        lean_dec_ref_cold(o); // iterative worklist free; never recurses on WASM stack
    }
}

static inline bool lean_is_exclusive(lean_object * o) {
    return o->m_rc == 1; // Single WASM i32.eq instruction!
}
```

#### Three-Tier Memory Allocator Strategy
1. **Tier 1 — Segregated Small-Object Slabs (`≤ 128 B`, covers ~99% of `lean_ctor_object` & `lean_closure_object`)**:
   - 8 size classes: `{8, 16, 24, 32, 48, 64, 96, 128}` bytes. Lookup table `g_size_to_class[129]` maps `m_cs_sz` to class index `c` in 1 byte load.
   - Each class maintains an intrusive LIFO freelist head `void* g_free[8]`. `lean_alloc_small_object(sz)` pops `g_free[c]` in **3 instructions** (zero header overhead beyond `lean_object`'s own 8B header, zero coalescing, zero locks).
   - Refill carves a 4 KB slab page into contiguous slots linked sequentially—giving cache-linear locality when allocating structs in a loop.
2. **Tier 2 — Variable-Size Large Allocator (`> 128 B`: `Array`, `SArray`, `String`)**:
   - Minimal ~300 LOC segregated-fit free-list allocator (`walloc`-derived) with boundary tags for immediate coalescing when large arrays grow or shrink. Backed by `__builtin_wasm_memory_grow(0, pages)`.
3. **Tier 3 — Static Linear-Memory Command & Ingress Arenas (0 Alloc / Frame After Warmup)**:
   - Pre-allocated in `.bss` (zero bytes in `.wasm` binary!) inside the initial 256 KB linear memory, with high-water dynamic expansion via `walloc` for oversized single batches:
     - `g_op_words[4096]` (16 KB = 16,384 opcodes before safe op-boundary auto-subflush)
     - `g_u32_inline[32768]` (128 KB inline; `g_u32_args` dynamically grows via `walloc` if a single `MOUNT_LIST_BATCH` such as `07_create10k`'s 40,006 `u32` words exceeds 128 KB, retaining the grown high-water buffer across frames—guaranteeing **1 single flush** and zero mid-batch truncation!)
     - `g_f64_args[1024]` (8 KB)
     - `g_str_inline[65536]` (64 KB inline; `g_str_buf` dynamically grows once via `walloc` up to ~512 KB for `07_create10k`'s ~250 KB labels and reuses that single backing buffer across all subsequent frames with **zero per-frame allocs**)
     - `g_ingress_inline[16384]` (16 KB inline JS→WASM text-input & async payload staging buffer; `shief_ingress_ensure(byteLen)` grows it on demand for large `<textarea>` pastes >16 KB).

#### Concrete Binary Size Budget (Target: `< 30–50 KB` Brotli Total)

Budget modeled for the full `js-framework-benchmark` keyed application (**24–33 KB brotli** best-case contingent on `Init` initializer pruning; **`24–42 KB` brotli** realistic range aligned with `02`'s `18–55 KB` projection) and a realistic 50-component CRUD app:

| Component | Uncompressed | Gzip (`-9`) | Brotli (`-11`) | Notes |
| :--- | :---: | :---: | :---: | :--- |
| **`libleanrt-web` (pure C11)** | 14–18 KB | 6.5–8.5 KB | **5.5–7.5 KB** | RC, slab+walloc allocator, `String`/`Array`/`SArray`/`Closure` (`apply_1..16`)/`ST.Ref`, `shief_bridge.c` |
| **Pruned Lean `Init` subset** | 12–26 KB | 5.0–11.0 KB | **4.2–9.5 KB** | `Init.Core`, `UInt`, `Array`, `ByteArray`, `String` (upper bound accounts for residual `Init` helpers) |
| **`Shief.Runtime` (Engine + `KeyedTable` + LIS)** | 18–28 KB | 7.5–12.0 KB | **6.2–10.0 KB** | `ReactiveArena`, 3-state stabilize, `KeyedTable` SoA + 3-tier diff + `Selector` |
| **App Code (`js-framework-benchmark`)** | 14–26 KB | 6.0–11.0 KB | **5.0–9.5 KB** | Static `flush_App`, handlers, data generator, compiled row batch writer |
| **Total `app.wasm` (Benchmark App)** | **58–98 KB** | **25–42.5 KB** | **21–36.5 KB** | Under 30–50 KB ceiling; `< 3–4 ms` V8 Liftoff streaming compile |
| **`shief-host.js` (Runtime Bridge)** | 6.0 KB | 2.3 KB | **2.0 KB** | Packed `u32` decoder, `nodes[]` slab, 4-layer string bridge, re-entrancy-safe delegation |
| **`shief-manifest.js` (Compiled App Manifest)** | 2.8 KB | 1.1 KB | **0.9 KB** | `TEMPLATES`, `STRINGS`, `HYDRATE`, `MOUNT_BATCH`, `DELEGATED_EVENTS` |
| **Grand Total (Benchmark App)** | **67–107 KB** | **28.5–46 KB** | **24–39.5 KB** *(realistic `24–42 KB`)* | **24–33 KB best-case; squarely inside `< 30–50 KB` brotli** |
| **Realistic Multi-View CRUD App (+50 components)** | **110–155 KB** | **45–64 KB** | **36–49 KB** | Scales linearly (~1–1.5 KB br per component) within `< 50 KB` target |

---

### 1.3 Concrete Mitigations for the `wasm32` 32-Bit Scalar Boxing Trap

On 32-bit `wasm32`, Lean's pointer tag consumes bit 0, leaving only 31 payload bits (`LEAN_MAX_SMALL_NAT = 2^31 - 1`). While `Bool`, `UInt8`, `UInt16`, and small `Nat` (`< 2^31`) box into zero-allocation immediates, **`UInt32`, `USize`, `UInt64`, and `Float` heap-allocate a `lean_ctor_object` whenever stored in a polymorphic `lean_object*` slot** (such as `Array UInt32`, `Option UInt32`, or an unspecialized closure capture).

Shief enforces **four mandatory mitigations** across both runtime and compiler:

#### Mitigation 1: Packed `UInt32Array` & `UInt64Array` Over `lean_sarray_object`
Every dense index/key/handle/bitset column in `ReactiveArena` and `KeyedTable` uses `UInt32Array` (`m_other = 4`) or `UInt64Array` (`m_other = 8`) backed directly by Lean's native `lean_sarray_object`—**zero boxing, 100% contiguous linear memory, and $O(1)$ in-place mutation when `lean_is_exclusive`**:

```lean
-- Shief/Runtime/ScalarArray.lean
namespace Shief.Runtime

opaque UInt32ArrayPointed : NonemptyType
def UInt32Array : Type := UInt32ArrayPointed.type

@[extern "shief_u32arr_mk_empty"]
opaque UInt32Array.mkEmpty (cap : UInt32) : UInt32Array

@[extern "shief_u32arr_size"]
opaque UInt32Array.size (a : @& UInt32Array) : UInt32

@[extern "shief_u32arr_uget"]
opaque UInt32Array.uget (a : @& UInt32Array) (i : UInt32) : UInt32

@[extern "shief_u32arr_uset"]
opaque UInt32Array.uset (a : UInt32Array) (i : UInt32) (v : UInt32) : UInt32Array

@[extern "shief_u32arr_push"]
opaque UInt32Array.push (a : UInt32Array) (v : UInt32) : UInt32Array

@[extern "shief_u32arr_swap"]
opaque UInt32Array.swap (a : UInt32Array) (i j : UInt32) : UInt32Array

@[extern "shief_u32arr_clear"]
opaque UInt32Array.clear (a : UInt32Array) : UInt32Array

-- Identical UInt32-indexed ABI for UInt64Array (elem_size = 8) + bitwise dirty-mask helpers:
@[extern "shief_u64arr_set_bit"]
opaque UInt64Array.setBit (a : UInt64Array) (bitIdx : UInt32) : UInt64Array

@[extern "shief_u64arr_ctz"]
opaque UInt64.ctz (x : UInt64) : UInt32  -- lowers branchlessly to WASM i64.ctz (returns 64 on x == 0)
```

Corresponding pure-C11 implementation in `libleanrt-web/src/sarray.c`:

```c
// Zero-boxing, FBIP-exclusive in-place UInt32Array over lean_sarray_object (m_other = 4)
static inline uint32_t* u32arr_ptr(b_lean_obj_arg a) {
    return (uint32_t*)lean_sarray_cptr(a);
}

LEAN_EXPORT lean_obj_res shief_u32arr_mk_empty(uint32_t cap) {
    return lean_alloc_sarray(sizeof(uint32_t), 0, (size_t)cap);
}

LEAN_EXPORT uint32_t shief_u32arr_size(b_lean_obj_arg a) {
    return (uint32_t)lean_sarray_size(a);
}

LEAN_EXPORT uint32_t shief_u32arr_uget(b_lean_obj_arg a, uint32_t i) {
    return u32arr_ptr(a)[i]; // 1 WASM i32.load, ZERO RC!
}

LEAN_EXPORT lean_obj_res shief_u32arr_uset(lean_obj_arg a, uint32_t i, uint32_t v) {
    lean_object* r = lean_is_exclusive(a) ? a : lean_copy_sarray(a, lean_sarray_capacity(a));
    u32arr_ptr(r)[i] = v;    // 1 WASM i32.store when rc == 1, ZERO alloc!
    return r;
}

LEAN_EXPORT lean_obj_res shief_u32arr_push(lean_obj_arg a, uint32_t v) {
    lean_object* r;
    size_t sz = lean_sarray_size(a);
    size_t cap = lean_sarray_capacity(a);
    if (__builtin_expect(lean_is_exclusive(a) && sz < cap, 1)) {
        r = a;
    } else {
        size_t new_cap = (sz >= cap) ? (cap == 0 ? 16 : cap * 2) : cap;
        r = lean_copy_expand_sarray(a, new_cap);
    }
    u32arr_ptr(r)[sz] = v;
    lean_sarray_set_size(r, sz + 1);
    return r;
}

LEAN_EXPORT lean_obj_res shief_u32arr_clear(lean_obj_arg a) {
    if (__builtin_expect(lean_is_exclusive(a), 1)) {
        lean_sarray_set_size(a, 0); // O(1) bulk clear, keeps allocated capacity!
        return a;
    } else {
        size_t cap = lean_sarray_capacity(a);
        lean_dec_ref(a);            // release owned non-exclusive reference (no leak!)
        return lean_alloc_sarray(sizeof(uint32_t), 0, cap);
    }
}

LEAN_EXPORT uint32_t shief_u64arr_ctz(uint64_t x) {
    // Guard x == 0 to avoid C11 UB; Clang lowers branchlessly to a single WASM i64.ctz!
    return x == 0 ? 64u : (uint32_t)__builtin_ctzll(x);
}
```

#### Mitigation 2: Unboxed Struct Scalar Tails & Sentinel Encoding (Avoiding `Option UInt32`)
In Lean 4 C codegen, concrete scalar fields in a `structure` (`UInt32`, `UInt64`, `Float`, `UInt16`, `UInt8`, `Bool`) are packed contiguously after `m_objs[]` in the constructor's scalar tail—never boxed. Conversely, `Option UInt32` allocates a `some` constructor *plus* a boxed `UInt32` on `wasm32`!
* **Rule**: All runtime handles (`SignalId`, `SlotId`, `NodeId`, `OwnerId`) use the sentinel `INVALID_ID := 0xFFFF_FFFF` instead of `Option` inside runtime structures (`prevSelectedSlot : SlotId`, `anchorId : NodeId`, `subsHead : UInt32Array`).
* User-facing `Sig σ α` / `ReadSig σ α` are 1-field structures over `SignalId` (`UInt32`); Lean erases 1-field structures at runtime, keeping them as raw `i32` values in registers and struct scalar tails.

#### Mitigation 3: Borrowed `@&` Zero-Copy FFI
Every `@[extern]` shim that inspects a `String`, `UInt32Array`, or `ByteArray` marks the parameter `@&` (`b_lean_obj_arg` in C). LCNF suppresses `lean_inc`/`lean_dec` around the call, and C reads `lean_string_cstr(s)` or `lean_sarray_cptr(a)` straight from linear memory with zero copying or refcount traffic.

#### Mitigation 4: Exclusive FBIP Guarantee via Linear `ST.Ref.take` / `set` + CI Boxing Audit
A classic Lean 4 pitfall is mutating an array fetched via `ref.get`—which bumps `m_rc` to `2` and silently triggers $O(N)$ Copy-on-Write duplication. Shief's runtime entrypoint wraps the entire event turn in a single `ST.Ref.modify` (`lean_st_ref_take` replaces the `ST.Ref` cell with a sentinel so `Runtime.m_rc` stays `1`, threads `rt : Runtime` linearly through the handler, `flush_<Comp>`, and `ReactiveArena.stabilize`, then stores `rt` back via `lean_st_ref_set`).
* **Automated CI Guardrail**: `shief build --check-unboxed` scans emitted C files for hot runtime/benchmark modules and fails the build if `lean_box_uint32`, `lean_box_uint64`, `lean_box_usize`, or `lean_box_float` appears inside any `@[specialize]`d flush or table reconciler function.

---

## 2. Flat SoA Reactive Engine (`ReactiveArena`) & `KeyedTable` Runtime

### 2.1 Linear-Memory SoA Layout of `ReactiveArena`

Because Lean 4's Perceus RC has **no cycle collector**, pointer-based reactive graphs (where producers hold `Array Consumer` and consumers hold `Array Producer`) leak permanently. Shief stores the entire dynamic reactive graph inside a single uniquely owned **Struct-of-Arrays (`ReactiveArena`)** where every edge and ownership link is an unboxed `UInt32` index:

```lean
-- Shief/Runtime/ReactiveArena.lean
namespace Shief.Runtime

/-- Node state bitmask flags (in `states : ByteArray`) -/
abbrev STATE_CLEAN : UInt8 := 0x00
abbrev FLAG_CHECK  : UInt8 := 0x01
abbrev FLAG_DIRTY  : UInt8 := 0x02
abbrev FLAG_QUEUED : UInt8 := 0x04  -- prevents duplicate workStack / effectQueue pushes!

/-- Node kind byte constants (in `kinds : ByteArray`) -/
abbrev KIND_SIGNAL   : UInt8 := 0
abbrev KIND_MEMO     : UInt8 := 1
abbrev KIND_EFFECT   : UInt8 := 2
abbrev KIND_DISPOSED : UInt8 := 3

/-- Value pool tag (in `valPoolKind : ByteArray`) to avoid wasm32 boxing -/
abbrev POOL_U32 : UInt8 := 0   -- UInt32 / Int32 / Bool / Enum / Handle
abbrev POOL_F64 : UInt8 := 1   -- Float
abbrev POOL_OBJ : UInt8 := 2   -- String / arbitrary Lean heap object

structure ReactiveArena where
  -- Per-node SoA metadata (indexed by SignalId.raw : UInt32)
  nodeCount        : UInt32
  states           : ByteArray      -- 1 B/node: bitmask (FLAG_CHECK | FLAG_DIRTY | FLAG_QUEUED)
  kinds            : ByteArray      -- 1 B/node: Signal | Memo | Effect | Disposed
  valPoolKind      : ByteArray      -- 1 B/node: POOL_U32 | POOL_F64 | POOL_OBJ
  versions         : UInt32Array    -- 4 B/node: monotonic change epoch for early cutoff
  generations      : UInt32Array    -- 4 B/node: incremented on SignalId recycle (guards escaped ActionM!)
  valSlot          : UInt32Array    -- 4 B/node: index into typed value pool below
  subsHead         : UInt32Array    -- 4 B/node: intrusive singly-linked subscriber edge head (INVALID_ID = none)
  depsStart        : UInt32Array    -- 4 B/node: start index in `depSources` (for Memo/Effect Check phase)
  depsLen          : UInt32Array    -- 4 B/node: number of upstream dependencies
  fnTag            : UInt32Array    -- 4 B/node: defunctionalized compute/effect dispatch tag (zero closures!)
  fnCtx            : UInt32Array    -- 4 B/node: context payload (e.g., baseNodeId or SlotId)
  freeSigHead      : UInt32         -- intrusive SignalId freelist head (threaded through `valSlot` when disposed)

  -- Flat intrusive subscriber edge pool (zero per-node Array allocs!)
  edgeTarget       : UInt32Array    -- edgeIdx -> subscriber SignalId
  edgeNext         : UInt32Array    -- edgeIdx -> next edgeIdx (INVALID_ID = end)
  edgeFreeHead     : UInt32         -- O(1) intrusive freelist head

  -- Flat dependency source table (for Check-phase version verification)
  depSources       : UInt32Array    -- upstream SignalId
  depSeenVer       : UInt32Array    -- last observed upstream version (updated on every recompute!)
  depFreeHead      : UInt32         -- freelist head for recycled depSlices

  -- Typed Unboxed Value Pools (zero wasm32 scalar boxing!)
  u32Vals          : UInt32Array
  f64Vals          : FloatArray
  objVals          : Array NonScalarBox

  -- Hierarchical OwnerId Interval + Child-Tree Table (O(1) bulk teardown + nested scopes!)
  ownerCount       : UInt32
  ownerSigStart    : UInt32Array    -- fast-path contiguous range [start, end) of owned SignalIds
  ownerSigEnd      : UInt32Array
  ownerNodeStart   : UInt32Array    -- fast-path contiguous range [start, end) of owned DOM NodeIds
  ownerNodeEnd     : UInt32Array
  ownerParent      : UInt32Array    -- parent OwnerId
  ownerFirstChild  : UInt32Array    -- intrusive nested child-owner list (handles dynamic nested <Show>!)
  ownerNextSibling : UInt32Array    -- intrusive sibling owner link
  ownerCleanupHd   : UInt32Array    -- optional cleanup callback list (INVALID_ID if none)
  freeOwnerHead    : UInt32         -- intrusive OwnerId freelist head (zero unbounded growth on toggle!)

  -- Pre-allocated stabilization scratch buffers (zero per-turn heap allocation!)
  dirtyRoots       : UInt32Array    -- mutated source SignalIds this turn
  workStack        : UInt32Array    -- iterative traversal stack (no recursion!)
  effectQueue      : UInt32Array    -- dirty dynamic Effects to run after Memos
  hasDirty         : Bool           -- fast-path gate: false on 100% static updates!
```

#### Memory Footprint & Structural Guarantees
* **Zero RC Cycles by Construction**: Every node-to-node link (`subsHead`, `edgeTarget`, `edgeNext`, `depSources`, `ownerParent`, `ownerFirstChild`, `ownerNextSibling`) is an unboxed `UInt32` inside `ReactiveArena`. The entire arena is a single acyclic tree of arrays uniquely owned by the root `ST.Ref Runtime`. When the app unmounts or an `OwnerId` resets, zero memory can ever leak due to cyclic RC.
* **Compact Cache Footprint**: Per dynamic reactive node: `3 B` (`states`+`kinds`+`valPoolKind`) + `32 B` (8 × `UInt32` columns including `generations`) = **35 bytes total** in contiguous linear memory, vs. SolidJS's ~250–400+ bytes scattered across 8–12 V8 heap objects.
* **Nested-Scope Teardown, Slot Recycling & `ActionM` Escape Safety**:
  - Disposing an `OwnerId` iteratively walks its intrusive child subtree (`ownerFirstChild`/`ownerNextSibling` via `workStack`) so dynamically opened nested `<Show>` scopes are always cleaned up even when their slots were allocated outside the parent's initial `[ownerSigStart, ownerSigEnd)` interval.
  - Disposed `SignalId`s increment `generations[id] += 1`, set `kinds[id] := KIND_DISPOSED`, unlink subscriber edges back to `edgeFreeHead`, and push `id` onto `freeSigHead` (and the owner onto `freeOwnerHead`)—guaranteeing **strictly bounded memory** even under infinite sibling `<Show>` toggling!
  - Because `ActionM` erases the phantom region parameter `σ` (allowing event closures or queued effects to outlive a disposed child branch), every dynamic `Sig.get`/`Sig.set` inside `ActionM` checks `kinds[id] != KIND_DISPOSED && generations[id] == expectedGen` (a 2-load branch), safely dropping stale writes without corrupting recycled slots.

---

### 2.2 Hybrid Propagation Engine: Static DAG Fast-Path + Dynamic 3-State Fallback

Every browser event turn follows the locked 4-phase execution order inside a single exclusive `ST.Ref.modify` block:

```lean
-- Locked 4-phase event turn inside Shief.Runtime.dispatchEvent
-- Note: `flushRoot` is passed as a parameter (NEVER stored as a field on `Runtime`,
-- which would violate Lean 4's strict-positivity requirement for inductive/structure types!).
def runEventTurn (rtRef : ST.Ref IO.RealWorld Runtime)
    (flushRoot : Runtime → UInt64 → NodeId → BaseIO Runtime)
    (handlerTag : HandlerTag) (rowSlot : SlotId) (payload : UInt32) : BaseIO Unit := do
  -- Take exclusive ownership (rc == 1) for Phases 0-2 -> 100% FBIP in-place!
  let mut rt ← rtRef.take
  -- Phase 0: User/compiled event handler (mutates static state / KeyedTable / dynamic signals)
  rt ← dispatchHandler rt handlerTag rowSlot payload
  -- Phase 1: Static DAG fast-path (dirty bitmasks + compile-time topological order)
  if rt.rootDirtyMask != 0 then
    let mask := rt.rootDirtyMask
    rt := { rt with rootDirtyMask := 0 }
    rt ← flushRoot rt mask NodeId.root
  -- Phase 2: Dynamic Arena fallback (skipped in 1 branch when only static state changed!)
  if rt.arena.hasDirty then
    rt ← ReactiveArena.stabilize rt
  -- Extract pending effects & RESTORE `rtRef` BEFORE `OpBuf.flush`!
  -- Destructuring consumes `rt` cleanly (m_rc == 1) and guarantees `ST.Ref` is never
  -- empty if a synchronous DOM op (e.g. OP_FOCUS) triggers a host listener during flush.
  let { counterState, arena, rootDirtyMask, pendingEffects } := rt
  rtRef.set { counterState, arena, rootDirtyMask, pendingEffects := #[] }
  -- Phase 3: Single-flush binary DOM commit (1 WASM -> JS crossing!)
  OpBuf.flush
  -- Phase 4: Post-stabilization side-effect queue (Bonsai discipline: pure DAG!)
  drainEffects pendingEffects
```

#### Phase 1: Static DAG Fast-Path (`flush_<Comp>`)
For static topologies (95%+ of bindings, including all component text/attribute/class bindings and fixed derived expressions), the `MetaM` compiler (specified in [04-api-and-compiler-design.md](file:///Users/milo/Desktop/js/shief/04-api-and-compiler-design.md)) computes a **compile-time verified topological ordering** and emits a monomorphic updater matching the locked ABI signature:

```lean
@[inline] def flush_<Comp> (rt : Runtime) (dirtyMask : UInt64) (baseNode : NodeId) : BaseIO Runtime
```

Execution mechanics:
* Each static signal/field occupies bit `b` (`0..63`) in `dirtyMask : UInt64` (components with >64 static signals use a `UInt64Array` slice).
* **FBIP Exclusivity Discipline**: `flush_<Comp>` **destructures** `rt` before mutating sub-structs/arrays (never holding `rt` live while mutating an extracted `st := rt.counterState`, which would raise `st.m_rc` to `2` and trigger Copy-on-Write!).
* Derived memos sit in later topological layers and perform **inline early cutoff**:
  ```lean
  -- Example lowered static DAG (Layer 0: count -> Layer 1: isEven -> Layer 2: DOM sinks)
  @[inline] def flush_Counter (rt : Runtime) (dirtyMask : UInt64) (baseNode : NodeId) : BaseIO Runtime := do
    -- Destructure `rt` upfront so `st` retains m_rc == 1 (true FBIP reset/reuse!)
    let { counterState := st, arena, rootDirtyMask, pendingEffects } := rt
    let mut mask := dirtyMask
    let mut st := st
    -- Layer 1: Derived memo `isEven := count % 2 == 0` with early cutoff!
    if (mask &&& 0x1) != 0 then
      let nextEven := (st.count &&& 1) == 0
      if nextEven != st.isEven then
        st := { st with isEven := nextEven }
        mask := mask ||| 0x2  -- propagate bit 1 only on actual change!
    -- Layer 2: Direct DOM sinks (zero closures, zero dynamic tracking!)
    if (mask &&& 0x1) != 0 then
      OpBuf.setTextU32 (baseNode.offset 1) st.count
    if (mask &&& 0x2) != 0 then
      OpBuf.setClassStatic (baseNode.offset 0) (if st.isEven then STR_EVEN else STR_ODD)
    return { counterState := st, arena, rootDirtyMask, pendingEffects }
  ```
* **Cost**: 2–6 WASM integer instructions, **0 heap allocations**, **0 RC ops**, **0 subscriber list walks**, **strict compile-time glitch freedom**.

#### Phase 2: Dynamic Arena Stabilization (`ReactiveArena.stabilize`)
When a `Show`, `Switch`, or dynamically mounted scope uses runtime signals in `ReactiveArena`, `stabilize` runs an **iterative (non-recursive) 3-state push-pull algorithm** (modeled on `reactively` / Leptos `reactive_graph` / `alien-signals`):

1. **Push-Mark Pass (Iterative BFS/DFS via `workStack`, Duplicate-Free via `FLAG_QUEUED`)**:
   - Pop each mutated source `s` from `dirtyRoots`: increment `versions[s] += 1`.
   - Walk `subsHead[s]` via `edgeNext`:
     - Direct subscriber `sub`: let `prev := states[sub]`; set `states[sub] := prev ||| FLAG_DIRTY ||| FLAG_QUEUED`. **Only if `(prev &&& FLAG_QUEUED) == 0`** (0 → 1 transition!), push `sub` to `effectQueue` (if `KIND_EFFECT`) or `workStack` (if `KIND_MEMO`). This guarantees every effect/memo is queued **at most once** even in multi-root diamonds!
   - While `workStack` non-empty, pop `n` and walk `subsHead[n]`:
     - For each downstream subscriber `sub`: let `prev := states[sub]`; if `(prev &&& (FLAG_CHECK ||| FLAG_DIRTY)) == 0`, set `states[sub] := prev ||| FLAG_CHECK ||| FLAG_QUEUED`, and push to `effectQueue` or `workStack` only on `(prev &&& FLAG_QUEUED) == 0`.
2. **Pull-Verify & Recompute Pass (`checkAndUpdate`)**:
   - For each queued `eff` in `effectQueue` (ignoring `KIND_DISPOSED`):
     - Iteratively verify ancestors via `workStack`: if a node `m` has `FLAG_CHECK` (and not `FLAG_DIRTY`), scan its `[depsStart[m] .. depsStart[m] + depsLen[m])`. If any upstream `src` has `FLAG_CHECK` or `FLAG_DIRTY`, evaluate `src` first (guaranteeing **glitch-free topological pull**). Compare `versions[src] != depSeenVer[i]`.
     - If no upstream version changed, clear `states[m] := STATE_CLEAN` (**early cutoff**—skip recomputation!).
     - If `FLAG_DIRTY` or any upstream version changed, invoke defunctionalized `evalDynamicMemo(rt, fnTag[m], fnCtx[m])`, **sync `depSeenVer[i] := versions[src]` for every dependency `i` in `[depsStart[m] .. depsStart[m] + depsLen[m])`** (so future `FLAG_CHECK` passes preserve early cutoff!), and if the newly computed value differs from the cached value in `u32Vals`/`f64Vals`/`objVals`, write it in-place and increment `versions[m] += 1`. Clear `states[m] := STATE_CLEAN`.
   - Once `eff`'s dependencies are clean and at least one changed (or `eff` had `FLAG_DIRTY`), update `eff`'s `depSeenVer` entries, clear `states[eff] := STATE_CLEAN`, and invoke `evalDynamicEffect(rt, fnTag[eff], fnCtx[eff])` (which appends directly to `OpBuf`).
3. **Reset**: Clear `dirtyRoots`, `effectQueue`, `workStack` in $O(1)$ (`sarray_set_size(0)`) and set `hasDirty := false`.

---

### 2.3 `KeyedTable` SoA Runtime, $O(1)$ `Selector`, and 3-Tier Keyed Diff

`KeyedTable` is the workhorse for dynamic keyed collections (`01_run1k` through `09_clear1k_x8`). It stores **zero per-row closures**, **zero per-row `Owner` objects**, and **zero per-row signal structs**.

#### Exact SoA Memory Layout (Matched 100% to ABI v1.1)

```lean
-- Shief/Runtime/KeyedTable.lean
namespace Shief.Runtime

structure KeyedTableMeta where
  len               : UInt32       -- active row count
  cap               : UInt32       -- allocated slot capacity
  parentNode        : NodeId       -- e.g. <tbody> NodeId
  anchorNode        : NodeId       -- insertion anchor (INVALID_ID = appendChild)
  tmplId            : TemplateId   -- compiled row <template> ID
  stride            : UInt16       -- dynamic DOM NodeIds per row (3 for bench <tr>: tr, idText, labelText)
  hasCleanup        : Bool         -- compile-time flag: false => O(1) bulk clear!
  isContiguousRange : Bool         -- true iff all live rowDomBase occupy [base0 .. base0 + len*stride - 1]
  prevSelectedSlot  : SlotId       -- last flushed selected row slot (INVALID_ID = none)
  currSelectedSlot  : SlotId       -- current selected row slot (INVALID_ID = none)
  -- Core SoA columns (all unboxed UInt32Array / UInt64Array!)
  rowKeys           : UInt32Array  -- slotId -> unique UInt32 key (row.id)
  rowDomBase        : UInt32Array  -- slotId -> base NodeId of row's DOM handles
  order             : UInt32Array  -- visualIdx (0..len-1) -> slotId
  slotToVisual      : UInt32Array  -- slotId -> visualIdx (INVALID_ID when slot is free/removed!)
  freeSlots         : UInt32Array  -- stack of recycled slotIds
  dirtyBits         : UInt64Array  -- 1 bit per slotId (64 rows per UInt64 word!)
  -- Open-addressed Fibonacci hash table: key -> slotId (power-of-2 capacity, load <= 0.65)
  keyToSlotKeys     : UInt32Array  -- 0xFFFF_FFFF = empty, 0xFFFF_FFFE = tombstone
  keyToSlotVals     : UInt32Array  -- slotId
  hashMask          : UInt32       -- tableCap - 1

/-- Generic KeyedTable pairs metadata with `deriving Store`-generated parallel user columns -/
structure KeyedTable (RowCols : Type) where
  meta : KeyedTableMeta
  cols : RowCols  -- e.g. { col_id : UInt32Array, col_label : Array String }
```

#### Concrete Runtime Operations

1. **Bulk Create / Replace / Append (`01_run1k`, `02_replace1k`, `07_create10k`, `08_create1k-after1k_x2`)**:
   - On `replaceAll(newCount)` / `clear()`: if `len > 0` and `!hasCleanup`:
     - When `isContiguousRange == true` (single contiguous handle range, e.g., fresh `run1k`/`create10k`), emit a single `0x17 OP_CLEAR_CHILDREN(parentNode, firstBase, len * stride)` and rewind `NodeIdAllocator` in $O(1)$.
     - When `isContiguousRange == false` (interleaved `NodeId`s from another component or incremental appends/deletes), emit `0x17 OP_CLEAR_CHILDREN(parentNode, 0, 0)` followed by per-slot `0x16 OP_FREE_NODES(rowDomBase[slot], stride)` so no live handles owned by sibling components are ever over-nulled!
     - Reset `len := 0`, `freeSlots.clear`, `prevSelectedSlot := INVALID_ID`, `currSelectedSlot := INVALID_ID`, `isContiguousRange := true`.
   - Reserve one contiguous block `[baseNodeId .. baseNodeId + newCount * stride - 1]` in $O(1)$ (on `appendBatch`, set `isContiguousRange := false` if `baseNodeId != prevEnd`).
   - Populate `rowKeys`, `rowDomBase`, `order`, `slotToVisual`, `keyToSlotKeys`/`keyToSlotVals`, and user `col_*` arrays in one tight FBIP loop (destructuring `meta` first so `rc == 1`, zero closures, zero per-row allocations).
   - Emit **one single `0x03 OP_MOUNT_LIST_BATCH`** opcode with `flagsAndStride = (1 <<< 16) ||| stride.toUInt32` (bit 16 = `1` => contiguous `baseNodeId + i * stride`), streaming `newCount` compact row records into `g_u32_args` (dynamically pre-reserved via `reserve_u32_args` so no mid-batch flush can ever occur!) and row strings into `g_str_buf`.
2. **Bitset-Accelerated Partial Column Update (`03_update10th1k_x16`)**:
   - User code updates every 10th row (`i = 0, 10, 20, ...`), setting bit `slot` in `dirtyBits`.
   - Flush scans `dirtyBits` word-by-word (`1,000 rows = 16 UInt64 words`):
     ```lean
     let mut w := dirtyBits.uget wordIdx
     while w != 0 do
       let tz := UInt64.ctz w          -- single WASM i64.ctz!
       let slot := (wordIdx <<< 6) + tz
       flushRowDirtyCols table slot    -- monomorphic, zero closures!
       w := w &&& (w - 1)              -- clear lowest set bit
     ```
   - Scans 1,000 rows in **16 iterations** (~200 ns total overhead in WASM!).
3. **$O(1)$ `Selector` Highlighting (`04_select1k`)**:
   - Clicking row `slot` verifies liveness (`slot.raw < slotToVisual.size && slotToVisual.uget slot.raw != INVALID_ID`), sets `currSelectedSlot := slot`, and marks the table's selection dirty bit.
   - During flush:
     ```lean
     if meta.prevSelectedSlot != meta.currSelectedSlot then
       if meta.prevSelectedSlot != INVALID_ID then
         OpBuf.setClassStatic (meta.rowDomBase.uget meta.prevSelectedSlot.raw) STR_EMPTY
       if meta.currSelectedSlot != INVALID_ID then
         OpBuf.setClassStatic (meta.rowDomBase.uget meta.currSelectedSlot.raw) STR_DANGER
       meta := { meta with prevSelectedSlot := meta.currSelectedSlot }
     ```
   - **Zero `Map` lookup, zero subscriber notification, exactly 2 opcodes, ~15 ns WASM time.**
4. **3-Tier Keyed Diff & $O(1)$ Swap (`05_swap1k`, `06_remove-one-1k`, arbitrary reorder)**:
   - **Direct Structural Methods**: `table.swapAt(i, j)` swaps `order[i] <-> order[j]`, updates `slotToVisual`, and emits **1 opcode**: `0x18 OP_SWAP_NODES(parentNode, rowDomBase[slotA], rowDomBase[slotB])`. `table.removeSlot(slot)` checks liveness (`slotToVisual[slot] != INVALID_ID`), marks `keyToSlot` tombstone, shifts `order` suffix via `memory.copy` and updates shifted `slotToVisual` entries ($O(N)$ over flat `u32`s — ~3 µs for 1k rows!), sets `slotToVisual[slot] := INVALID_ID`, sets `isContiguousRange := false`, pushes `slot` to `freeSlots`, returns `[domBase .. domBase + stride - 1]` to `NodeIdAllocator`, and emits `0x15 OP_REMOVE_NODE(domBase)` + `0x16 OP_FREE_NODES(domBase, stride)`.
   - **General Declarative Reconciler (`reconcileKeys(newKeys : UInt32Array)`)**:
     - **Tier 1 (Prefix & Suffix Trim)**: Advance `start` while `oldOrder[start].key == newKeys[start]`, decrement `oldEnd`/`newEnd` while tails match. Handles appends/prepends/edits in $O(1)$ per untouched boundary row.
     - **Tier 2 (2-Element Swap Fast-Path)**: If the remaining middle span has identical boundary swaps (`newKeys[start] == old[oldEnd]` and `newKeys[oldEnd] == old[start]` with unchanged interior, or exact 2-index swap detected via `slotToVisual`), emit a single `0x18 OP_SWAP_NODES` and return—zero hash map allocation!
     - **Tier 3 (Hash Lookup + LIS Move Minimization)**: For arbitrary shuffles/sorts of remaining $M$ items, look up each `newKey` in `keyToSlot` ($O(1)$), mark removals, build `oldIdxSeq[0..M-1]` into a pre-allocated scratch `UInt32Array`, compute the **Longest Increasing Subsequence (LIS)** via patience binary search in $O(M \log M)$ using pre-allocated `lisTails`/`lisPreds` `UInt32Array`s (zero heap allocations!), and walk backward emitting `0x14 OP_INSERT_BEFORE` *only* for elements outside the LIS and `0x03 OP_MOUNT_LIST_BATCH` (non-contiguous mode, bit 16 = `0`) for newly inserted rows.

---

## 3. Sledgehammer-Class WASM ↔ JS/DOM Binary Bridge (`shief-host.js`)

### 3.1 Exact Binary Op-Buffer Wire Format

All DOM mutations in a frame/event turn are serialized into **four parallel, naturally aligned linear-memory streams** inside `shief_bridge.c`:

```
WASM Linear Memory (.bss / reusable buffers)
┌────────────────────────────────────────────────────────────────────────────┐
│ g_op_words  (u32[], 4B aligned): [ op3<<24 | op2<<16 | op1<<8 | op0 ] ...  │
│ g_u32_args  (u32[], 4B aligned): [ arg0, arg1, arg2, ... ]                 │
│ g_f64_args  (f64[], 8B aligned): [ val0, val1, ... ]                       │
│ g_str_buf   (u8[],  1B aligned): [ utf8_bytes_0 | utf8_bytes_1 | ... ]     │
├────────────────────────────────────────────────────────────────────────────┤
│ g_ingress_buf (u8[], 16 KB):     JS -> WASM text input / async payload     │
└────────────────────────────────────────────────────────────────────────────┘
```

#### Auto-Subflush & Dynamic High-Water Buffer Safety
* **Regular op-stream bounds**: `g_op_words` (4,096 words = 16,384 opcodes) and `g_f64_args` (1,024 doubles = 8 KB) auto-subflush cleanly *only between complete opcodes* (`g_in_batch == 0`) via internal `shief_op_flush_raw()` (returning `void`, zero Lean heap allocation).
* **Zero Mid-Batch Truncation on `MOUNT_LIST_BATCH`**: `g_u32_args` starts backed by static `g_u32_inline[32768]` (128 KB) and **grows dynamically via `walloc`** (just like `g_str_buf`, retaining high-water capacity across frames) whenever `mountListBatchHead` reserves `6 + count * wordsPerRow` words upfront (e.g., `07_create10k`'s `40,006` `u32` words = ~160 KB). Coupled with a `g_in_batch` guard, `MOUNT_LIST_BATCH` can **never** be split mid-record, and `07_create10k` executes in **1 single flush and 1 single `TextDecoder.decode()` call**.
* **Growable Ingress Buffer**: `g_ingress_buf` starts backed by `g_ingress_inline[16384]` (16 KB); `shief_ingress_ensure(byteLen)` expands it via `walloc` if a user pastes >16 KB into a `<textarea>` or resolves a large async payload.

#### Complete Locked Opcode Table (`0x00`..`0x1A`)

All Lean `@[extern]` functions reside in `Shief.Runtime.OpBuf`, take borrowed `@& String` where strings appear, and return `BaseIO Unit` (world token erased by LCNF).

| Hex | Opcode Mnemonic | `u32_args` Layout | `f64` / `str_buf` | Lean `@[extern]` Signature | JS Execution (`shief-host.js`) |
| :-: | :--- | :--- | :---: | :--- | :--- |
| `0x00` | `OP_NOP` | *(none)* | — | *(auto word padding)* | No-op (ends word/batch padding) |
| `0x01` | `OP_CLONE_TMPL` | `(tmplId, parentId, baseNodeId)` | — | `cloneTmpl (t : TemplateId) (p base : NodeId)` | `HYDRATE[t](ctx, base, nodes[p], null)` |
| `0x02` | `OP_CLONE_TMPL_BEFORE` | `(tmplId, parentId, anchorId, baseNodeId)` | — | `cloneTmplBefore (t : TemplateId) (p a base : NodeId)` | `HYDRATE[t](ctx, base, nodes[p], anc)` |
| `0x03` | `OP_MOUNT_LIST_BATCH` | `(tmplId, parentId, anchorId, count, flagsAndStride, baseNodeId)` + `count` records | Optional `f64` / `str_buf` | `mountListBatchHead ...` + per-template record writers | `MOUNT_BATCH[t](ctx, nodes[p], anc, count, flagsAndStride, baseNodeId)` *(mutates `ctx.ap`/`ctx.fp`)* |
| `0x04` | `OP_SET_TEXT_STATIC` | `(nodeId, strId)` | — | `setTextStatic (n : NodeId) (s : StrId)` | `nodes[n].data = STRINGS[s]` |
| `0x05` | `OP_SET_TEXT_U32` | `(nodeId, val)` | — | `setTextU32 (n : NodeId) (v : UInt32)` | `nodes[n].data = "" + val` |
| `0x06` | `OP_SET_TEXT_I32` | `(nodeId, val)` | — | `setTextI32 (n : NodeId) (v : Int32)` | `nodes[n].data = "" + (val \| 0)` |
| `0x07` | `OP_SET_TEXT_F64` | `(nodeId)` | `1 f64` | `setTextF64 (n : NodeId) (v : Float)` | `nodes[n].data = "" + f64[fp++]` |
| `0x08` | `OP_SET_TEXT_ASCII` | `(nodeId, strOff, byteLen)` | `str_buf` | `setTextStr (n : NodeId) (s : @& String)` *(auto)* | `nodes[n].data = readAscii(strOff, byteLen)` |
| `0x09` | `OP_SET_TEXT_UTF8` | `(nodeId, strOff, byteLen)` | `str_buf` | `setTextStr (n : NodeId) (s : @& String)` *(auto)* | `nodes[n].data = readUtf8(strOff, byteLen)` |
| `0x0A` | `OP_APPEND_TEXT_STATIC` | `(nodeId, strId)` | — | `appendTextStatic (n : NodeId) (s : StrId)` | `nodes[n].appendData(STRINGS[s])` |
| `0x0B` | `OP_SET_TEXT_PARTS` | `(nodeId, partCount, ...partWords)` | `str_buf` | `setTextPartsBegin (n : NodeId) (k : UInt32)` | Concatenates tagged parts (`0=StrId`, `1=u32`, `2=ASCII slice`, `3=UTF8 slice`) -> `nodes[n].data` |
| `0x0C` | `OP_SET_ATTR_STATIC` | `(nodeId, attrStrId, valStrId)` | — | `setAttrStatic (n : NodeId) (a v : StrId)` | `nodes[n].setAttribute(STRINGS[a], STRINGS[v])` |
| `0x0D` | `OP_SET_ATTR_DYN` | `(nodeId, attrStrId, strOff, lenAndAscii)` | `str_buf` | `setAttrDyn (n : NodeId) (a : StrId) (v : @& String)` | `nodes[n].setAttribute(STRINGS[a], readTaggedStr(off, lenAndAscii))` |
| `0x0E` | `OP_REMOVE_ATTR` | `(nodeId, attrStrId)` | — | `removeAttr (n : NodeId) (a : StrId)` | `nodes[n].removeAttribute(STRINGS[a])` |
| `0x0F` | `OP_SET_CLASS_STATIC` | `(nodeId, strId)` | — | `setClassStatic (n : NodeId) (c : StrId)` | `nodes[n].className = STRINGS[c]` |
| `0x10` | `OP_TOGGLE_CLASS` | `(nodeId, classStrId, enabled)` | — | `toggleClass (n : NodeId) (c : StrId) (on : Bool)` | `nodes[n].classList.toggle(STRINGS[c], enabled !== 0)` |
| `0x11` | `OP_SET_STYLE_PROP` | `(nodeId, propStrId, strOff, lenAndAscii)` | `str_buf` | `setStyleProp (n : NodeId) (p : StrId) (v : @& String)` | `nodes[n].style.setProperty(STRINGS[p], readTaggedStr(...))` |
| `0x12` | `OP_SET_PROP_BOOL` | `(nodeId, propId, val)` | — | `setPropBool (n : NodeId) (p : StrId) (v : Bool)` | `nodes[n][STRINGS[p]] = (v !== 0)` |
| `0x13` | `OP_SET_INPUT_VALUE` | `(nodeId, strOff, lenAndAscii)` | `str_buf` | `setInputValue (n : NodeId) (v : @& String)` | `nodes[n].value = readTaggedStr(off, lenAndAscii)` |
| `0x14` | `OP_INSERT_BEFORE` | `(parentId, nodeId, anchorId)` | — | `insertBefore (p n a : NodeId)` | `nodes[p].insertBefore(nodes[n], a === 0xFFFFFFFF ? null : nodes[a])` |
| `0x15` | `OP_REMOVE_NODE` | `(nodeId)` | — | `removeNode (n : NodeId)` | `nodes[n].remove()` |
| `0x16` | `OP_FREE_NODES` | `(baseNodeId, count)` | — | `freeNodes (base : NodeId) (k : UInt32)` | `for (let i=0; i<k; i++) nodes[base+i] = null` |
| `0x17` | `OP_CLEAR_CHILDREN` | `(parentId, freeBase, freeCount)` | — | `clearChildren (p freeBase : NodeId) (k : UInt32)` | `nodes[p].textContent = ""`; if `k>0` null `[freeBase..freeBase+k-1]` |
| `0x18` | `OP_SWAP_NODES` | `(parentId, nodeA, nodeB)` | — | `swapNodes (p a b : NodeId)` | Swaps `nodes[a]` and `nodes[b]` in `nodes[p]` (handles adjacent & non-adjacent!) |
| `0x19` | `OP_BIND_EVENT` | `(nodeId, packedKindAndHandler, rowSlotId)` | — | `bindEvent (n : NodeId) (k : EventKind) (h : HandlerTag) (s : SlotId)` | `el[H_KEYS[packed >>> 16]] = packed & 0xFFFF; el.__s = rowSlotId` |
| `0x1A` | `OP_FOCUS` | `(nodeId)` | — | `focus (n : NodeId)` | `nodes[n].focus()` *(re-entrancy queued in `shief-host.js`)* |

> **Convention Notes (Locked ABI v1.1)**:
> * In `0x03 OP_MOUNT_LIST_BATCH`, `flagsAndStride`: low 16 bits = `stride` (dynamic handles per row; `3` for benchmark `<tr>`), bit 16 = `1` means rows use contiguous handles `baseNodeId + i * stride`; bit 16 = `0` means each row record starts with its explicit recycled `rowBaseNodeId` **first** (before `rowSlot` and field values).
> * In `0x17 OP_CLEAR_CHILDREN`, `freeCount == 0` skips range-nulling so callers with `isContiguousRange == false` emit separate `0x16 OP_FREE_NODES` chunks without over-nulling live handles.
> * In `0x0D`/`0x11`/`0x13` and `MOUNT_BATCH` string lengths, `lenAndAscii` packs `isAscii` in bit 31 (`(isAscii << 31) | byteLen`); JS tests `(lenAndAscii & 0x80000000) !== 0`.
> * In `0x19 OP_BIND_EVENT`, `HandlerTag = 0` is reserved as none (unbinding an event); application handler tags start at `1`.

#### Concrete C11 `@[extern]` Op-Buffer & Export Trampoline Implementation (`shief_bridge.c`)

```c
// shief_bridge.c — Zero-allocation, zero-RC OpBuffer writer & C WASM export trampolines
#include <lean/lean.h>
#include <stdint.h>
#include <string.h>

#define OP_WORDS_CAP      4096u
#define U32_INLINE_CAP    32768u
#define F64_ARGS_CAP      1024u
#define STR_INLINE_CAP    65536u
#define INGRESS_INIT_CAP  16384u

static uint32_t  g_op_words[OP_WORDS_CAP];
static uint32_t  g_u32_inline[U32_INLINE_CAP];
static uint32_t* g_u32_args    = g_u32_inline;
static uint32_t  g_u32_cap     = U32_INLINE_CAP;
static double    g_f64_args[F64_ARGS_CAP];
static uint8_t   g_str_inline[STR_INLINE_CAP];
static uint8_t*  g_str_buf     = g_str_inline;
static uint32_t  g_str_cap     = STR_INLINE_CAP;
static uint8_t   g_ingress_inline[INGRESS_INIT_CAP];
static uint8_t*  g_ingress_buf = g_ingress_inline;
static uint32_t  g_ingress_cap = INGRESS_INIT_CAP;

static uint32_t  g_op_count    = 0;  // total 1-byte opcodes pushed
static uint32_t  g_u32_pos     = 0;
static uint32_t  g_f64_pos     = 0;
static uint32_t  g_str_pos     = 0;
static uint32_t  g_str_flags   = 1;  // bit 0: allAscii (starts 1, ANDed with each string)
static uint32_t  g_in_batch    = 0;  // 1 while writing MOUNT_LIST_BATCH records (prohibits subflush!)

// Host JS flush import (exactly 1 crossing per flush!)
__attribute__((import_module("env"), import_name("shief_flush")))
extern void host_shief_flush(
    const uint32_t* opPtr, uint32_t opWordLen,
    const uint32_t* u32Ptr, uint32_t u32Len,
    const double*   f64Ptr, uint32_t f64Len,
    const uint8_t*  strPtr, uint32_t strByteLen,
    uint32_t strFlags
);

// Internal raw flush (void return -> zero lean_io_result_mk_ok leak when called from ensure_space!)
// Resets cursors BEFORE invoking host_shief_flush for belt-and-suspenders re-entrancy safety.
static void shief_op_flush_raw(void) {
    if (g_op_count > 0) {
        uint32_t op_words  = (g_op_count + 3u) >> 2;
        uint32_t u32_len   = g_u32_pos;
        uint32_t f64_len   = g_f64_pos;
        uint32_t str_len   = g_str_pos;
        uint32_t str_flags = g_str_flags;

        g_op_count  = 0;
        g_u32_pos   = 0;
        g_f64_pos   = 0;
        g_str_pos   = 0;
        g_str_flags = 1;

        host_shief_flush(
            g_op_words, op_words,
            g_u32_args, u32_len,
            g_f64_args, f64_len,
            g_str_buf,  str_len,
            str_flags
        );
    }
}

LEAN_EXPORT lean_obj_res shief_op_flush(lean_obj_arg w) {
    shief_op_flush_raw();
    return lean_io_result_mk_ok(lean_box(0));
}

static void grow_u32_args(uint32_t needed) {
    uint32_t new_cap = g_u32_cap;
    while (new_cap < needed) new_cap *= 2u;
    uint32_t* next = (uint32_t*)shief_walloc(new_cap * sizeof(uint32_t));
    memcpy(next, g_u32_args, g_u32_pos * sizeof(uint32_t));
    if (g_u32_args != g_u32_inline) shief_wfree(g_u32_args);
    g_u32_args = next;
    g_u32_cap  = new_cap;
}

static inline void reserve_u32_args(uint32_t extra) {
    if (__builtin_expect(g_u32_pos + extra > g_u32_cap, 0)) {
        grow_u32_args(g_u32_pos + extra);
    }
}

static inline void ensure_space(uint32_t ops, uint32_t u32s, uint32_t f64s) {
    if (!g_in_batch && __builtin_expect(
            ((g_op_count + ops + 3u) >> 2) > OP_WORDS_CAP ||
            (g_f64_pos + f64s) > F64_ARGS_CAP, 0)) {
        shief_op_flush_raw(); // void: zero leak, only between complete opcodes!
    }
    reserve_u32_args(u32s);   // grows high-water u32 buffer; never truncates a batch!
}

static inline void push_op(uint8_t op) {
    uint32_t idx = g_op_count++;
    uint32_t word_idx = idx >> 2;
    uint32_t shift = (idx & 3u) << 3;
    if (shift == 0) g_op_words[word_idx] = (uint32_t)op;
    else            g_op_words[word_idx] |= ((uint32_t)op << shift);
}

static inline uint32_t append_lean_str(b_lean_obj_arg s, uint32_t* out_is_ascii) {
    uint32_t byte_len = (uint32_t)(lean_string_size(s) - 1); // excludes NUL
    uint32_t char_len = (uint32_t)lean_string_len(s);
    uint32_t is_ascii = (byte_len == char_len) ? 1u : 0u;    // O(1) header compare!
    *out_is_ascii = is_ascii;
    g_str_flags &= is_ascii;

    if (__builtin_expect(g_str_pos + byte_len > g_str_cap, 0)) {
        grow_str_buf(g_str_pos + byte_len); // doubles backing buffer once & reuses forever
    }
    uint32_t off = g_str_pos;
    memcpy(g_str_buf + off, lean_string_cstr(s), byte_len);  // WASM memory.copy!
    g_str_pos = off + byte_len;
    return off;
}

// @[extern "shief_op_mount_list_batch_head"]
LEAN_EXPORT lean_obj_res shief_op_mount_list_batch_head(
    uint16_t tmplId, uint32_t parentId, uint32_t anchorId,
    uint32_t count, uint32_t flagsAndStride, uint32_t baseNodeId,
    uint32_t wordsPerRow, lean_obj_arg w
) {
    ensure_space(1, 6u + count * wordsPerRow, 0); // reserves full batch upfront (e.g. 40,006 u32s for 10k rows!)
    g_in_batch = 1;
    push_op(0x03); // OP_MOUNT_LIST_BATCH
    g_u32_args[g_u32_pos++] = (uint32_t)tmplId;
    g_u32_args[g_u32_pos++] = parentId;
    g_u32_args[g_u32_pos++] = anchorId;
    g_u32_args[g_u32_pos++] = count;
    g_u32_args[g_u32_pos++] = flagsAndStride;
    g_u32_args[g_u32_pos++] = baseNodeId;
    return lean_io_result_mk_ok(lean_box(0));
}

// @[extern "shief_op_mount_list_batch_end"]
LEAN_EXPORT lean_obj_res shief_op_mount_list_batch_end(lean_obj_arg w) {
    g_in_batch = 0; // re-enables op-boundary auto-subflush after all batch records are written
    return lean_io_result_mk_ok(lean_box(0));
}

// @[extern "shief_op_set_text_str"]
LEAN_EXPORT lean_obj_res shief_op_set_text_str(uint32_t nodeId, b_lean_obj_arg s, lean_obj_arg w) {
    ensure_space(1, 3, 0);
    uint32_t is_ascii = 0;
    uint32_t off = append_lean_str(s, &is_ascii);
    uint32_t byte_len = g_str_pos - off;
    push_op(is_ascii ? 0x08 : 0x09); // OP_SET_TEXT_ASCII vs OP_SET_TEXT_UTF8
    g_u32_args[g_u32_pos++] = nodeId;
    g_u32_args[g_u32_pos++] = off;
    g_u32_args[g_u32_pos++] = byte_len;
    return lean_io_result_mk_ok(lean_box(0));
}

// @[extern "shief_op_set_text_u32"]
LEAN_EXPORT lean_obj_res shief_op_set_text_u32(uint32_t nodeId, uint32_t val, lean_obj_arg w) {
    ensure_space(1, 2, 0);
    push_op(0x05); // OP_SET_TEXT_U32
    g_u32_args[g_u32_pos++] = nodeId;
    g_u32_args[g_u32_pos++] = val;
    return lean_io_result_mk_ok(lean_box(0));
}

// Ingress buffer exports for JS -> WASM string events / async responses
__attribute__((export_name("shief_ingress_ptr")))
uint32_t shief_ingress_ptr(void) { return (uint32_t)(uintptr_t)g_ingress_buf; }

__attribute__((export_name("shief_ingress_cap")))
uint32_t shief_ingress_cap(void) { return g_ingress_cap; }

__attribute__((export_name("shief_ingress_ensure")))
uint32_t shief_ingress_ensure(uint32_t needed) {
    if (needed > g_ingress_cap) {
        uint32_t next_cap = g_ingress_cap;
        while (next_cap < needed) next_cap *= 2u;
        uint8_t* next = (uint8_t*)shief_walloc(next_cap);
        if (g_ingress_buf != g_ingress_inline) shief_wfree(g_ingress_buf);
        g_ingress_buf = next;
        g_ingress_cap = next_cap;
    }
    return (uint32_t)(uintptr_t)g_ingress_buf;
}

// Thin C WASM Export Trampolines wrapping internal Lean `BaseIO Unit` exports
// (Because Lean `BaseIO` functions take an `IO.RealWorld` token and return `lean_io_result`,
//  JS never calls Lean `@[export]` directly; these trampolines bridge the raw i32 -> void ABI!)
extern lean_obj_res shief_lean_init(uint32_t rootNodeId, lean_obj_arg w);
extern lean_obj_res shief_lean_dispatch_event(uint32_t tag, uint32_t slot, uint32_t payload, lean_obj_arg w);
extern lean_obj_res shief_lean_flush_tick(double nowMs, lean_obj_arg w);
extern lean_obj_res shief_lean_on_async_resolve(uint32_t reqId, uint32_t status, uint32_t len, lean_obj_arg w);

__attribute__((export_name("shief_init")))
void shief_init(uint32_t rootNodeId) {
    lean_obj_res r = shief_lean_init(rootNodeId, lean_io_mk_world());
    lean_dec_ref(r);
}

__attribute__((export_name("shief_dispatch_event")))
void shief_dispatch_event(uint32_t tag, uint32_t slot, uint32_t payload) {
    lean_obj_res r = shief_lean_dispatch_event(tag, slot, payload, lean_io_mk_world());
    lean_dec_ref(r);
}

__attribute__((export_name("shief_flush_tick")))
void shief_flush_tick(double nowMs) {
    lean_obj_res r = shief_lean_flush_tick(nowMs, lean_io_mk_world());
    lean_dec_ref(r);
}

__attribute__((export_name("shief_on_async_resolve")))
void shief_on_async_resolve(uint32_t reqId, uint32_t status, uint32_t byteLen) {
    lean_obj_res r = shief_lean_on_async_resolve(reqId, status, byteLen, lean_io_mk_world());
    lean_dec_ref(r);
}
```

---

### 3.2 Dense Monomorphic JS `Node[]` Handle Slab & Synchronous WASM Allocator

To eliminate WASM ← JS synchronous return round-trips during DOM creation, **WASM owns the `NodeId` namespace**:

* **JS Side**: A single dense array `const nodes = [rootEl];` (`nodes[0]` is always the mount root). V8 optimizes `nodes` as a monomorphic `PACKED_ELEMENTS` array because every index is a dense non-negative integer and freed slots are set to `null` (never `delete nodes[i]`, which would deoptimize the array into a slow hash-table dictionary!).
* **WASM Side (`NodeIdAllocator`)**:
  - `nextId : UInt32` (starts at `1`).
  - `freeRunsBase : UInt32Array`, `freeRunsLen : UInt32Array` (free contiguous intervals—e.g. when `clear1k` frees `[10 .. 4009]`, that entire 4,000-handle block is pushed as **1 interval** or reclaimed immediately by decrementing `nextId` if `base + count == nextId`!).
  - `allocContiguous(count : UInt32) : NodeId`: checks top-of-stack tail trim or first-fit run in `freeRuns`, otherwise bumps `nextId += count` in $O(1)$.
  - `freeRange(base : NodeId, count : UInt32)`: if `base + count == nextId`, rewinds `nextId := base` immediately ($O(1)$, keeping `nodes.length` bounded across repeated `replace1k`/`clear1k`!); otherwise pushes `(base, count)` to `freeRuns`.
* **TypedArray View Caching**: `shief-host.js` caches `u32`, `f64`, and `u8` views over `wasmMemory.buffer`, refreshing them *only* when `wasmMemory.buffer !== cachedBuf` (after `memory.grow`). Steady-state flushes allocate **zero** TypedArray wrappers.

---

### 3.3 The 4-Layer String Bridge

UTF-8 (Lean linear memory) → UTF-16 (DOM) transcoding is the #1 hazard where WASM frameworks lose to SolidJS (`01_run1k`, `03_update10th1k_x16`, `07_create10k`). Shief neutralizes this tax via four ordered layers selected automatically by `MetaM` + `shief_bridge.c`:

| Layer | Trigger Condition | Mechanism | Cost per Update |
| :---: | :--- | :--- | :--- |
| **Layer 0: Compile-Time Interned Table** | Static literals, CSS classes (`"danger"`, `""`), attr names, static suffixes (`" !!!"`) | `MetaM` extracts into `STRINGS[id]`; WASM emits 16-bit `StrId` (`0x04`/`0x0F`/`0x0C`). | **0 bytes copied, 0 decoding** (~2 ns JS lookup) |
| **Layer 1: Raw Primitive & Compositional Opcodes** | `UInt32`/`Int32`/`Float` splices, suffix appends (`s := s ++ " !!!"`), multi-part interpolations (`"{a} {b}"`) | `0x05 SET_TEXT_U32` (`"" + val`), `0x07 SET_TEXT_F64`, `0x0A APPEND_TEXT_STATIC` (`node.appendData(STRINGS[id])`), `0x0B SET_TEXT_PARTS`. | **0 UTF-8 formatting in WASM, 0 `TextDecoder`** (~8–15 ns) |
| **Layer 2: Short-ASCII `fromCharCode` Fast-Path** | Dynamic ASCII string (`byteLen <= 24`) when total batch `strByteLen < 128` | Inline JS loop `String.fromCharCode(...)` directly over `u8[ptr..ptr+len]` (no `TextDecoder` call overhead!). | **~10–20 ns** (beats `TextDecoder`'s ~50–150 ns setup floor on single edits) |
| **Layer 3: Single-Batch `TextDecoder.decode()` + $O(1)$ `.slice()`** | Dynamic string batches (`strByteLen >= 128`, e.g., 100–10,000 row labels) | Exploits Lean's `lean_string_object` storing *both* `m_size` (UTF-8 bytes + 1) and `m_length` (Unicode scalars) for $O(1)$ `is_ascii` without scanning. When `strFlags & 1 == 1` (`allAscii`), JS executes **1 `decoder.decode(u8.subarray(strPtr, strPtr + strByteLen))`** for the entire batch and slices substrings via `batchStr.slice(off, off + byteLen)` (since ASCII UTF-8 byte offset === UTF-16 code unit offset!). Non-ASCII ops (`0x09`) decode individually via `decoder.decode(u8.subarray(strPtr + off, strPtr + off + byteLen))`. | **1 `TextDecoder` call total** + ~8 ns V8 sliced-string creation per row! |

> **Honesty Note on `03_update10th1k_x16`**: In Shief's headline comparison (**Mode A**), user code writes idiomatic `r.label ++ " !!!"` and transmits all 100 full mutated strings per click over `g_str_buf` (averaging ~5.4 KB/click as labels grow from ~22 B to ~86 B across 16 clicks, ~86 KB total). Layer 3 decodes each click's entire 100-string batch in **1** `TextDecoder.decode()` call (~15–25 µs) + 100 `.slice()` calls, tying or narrowly beating SolidJS with zero special APIs. Separately, **Mode B** shows the optional compiler-fused optimization where `MetaM` recognizes a pure suffix append `r.label ++ <strLit>` on an otherwise unshared text sink and lowers it to `0x0A OP_APPEND_TEXT_STATIC` (`CharacterData.appendData`)—a general DOM primitive useful for log viewers and streaming text. Both modes are reported transparently in Section 4.2.

---

### 3.4 `MOUNT_LIST_BATCH`, `CLEAR_CHILDREN`, and Root Event Delegation (`shief-host.js`)

Below is the complete, monomorphic, re-entrancy-safe runtime bridge (`shief-host.js`, ~2.0 KB brotli) paired with a compiler-emitted `MOUNT_BATCH` entry in `shief-manifest.js`:

```javascript
// shief-host.js — Sledgehammer-class monomorphic binary DOM interpreter (~2.0 KB brotli)
const H_KEYS = ["__h0", "__h1", "__h2", "__h3", "__h4", "__h5", "__h6"]; // per-EventKind expandos

export async function mountShief(wasmUrl, rootEl, manifest) {
  const { TEMPLATES, STRINGS, HYDRATE, MOUNT_BATCH, DELEGATED_EVENTS } = manifest;
  const decoder = new TextDecoder("utf-8", { fatal: false });
  const nodes = [rootEl]; // Monomorphic PACKED_ELEMENTS slab; nodes[0] = root

  // Re-entrancy guard: queues synchronous DOM events (e.g. focus/blur from OP_FOCUS) until flush finishes
  let inFlush = false;
  const pendingEvents = [];

  // Lazy-parsed <template> DOM cache (first-use innerHTML parse, C++ cloneNode(true) thereafter)
  const tmplCache = new Array(TEMPLATES.length);
  const getTmpl = (id) => {
    let t = tmplCache[id];
    if (t === undefined) {
      const el = document.createElement("template");
      el.innerHTML = TEMPLATES[id];
      t = tmplCache[id] = el.content.firstChild;
    }
    return t;
  };

  let memory, wasm, cachedBuf, u32, f64, u8;
  const syncViews = () => {
    if (memory.buffer !== cachedBuf) {
      cachedBuf = memory.buffer;
      u32 = new Uint32Array(cachedBuf);
      f64 = new Float64Array(cachedBuf);
      u8  = new Uint8Array(cachedBuf);
    }
  };

  const dispatchOrQueue = (handlerTag, rowSlotId, payload) => {
    if (inFlush) {
      pendingEvents.push(handlerTag, rowSlotId, payload);
    } else {
      wasm.shief_dispatch_event(handlerTag, rowSlotId, payload);
    }
  };

  // Layer 2: Short-ASCII fast path (zero TextDecoder setup tax)
  const decodeShortAscii = (base, len) => {
    let s = "";
    for (let i = 0; i < len; i++) s += String.fromCharCode(u8[base + i]);
    return s;
  };

  // Swap two sibling nodes safely (handles both adjacent and non-adjacent cases)
  const swapNodes = (parent, a, b) => {
    if (a === b) return;
    const aNext = a.nextSibling;
    const bNext = b.nextSibling;
    if (aNext === b) {
      parent.insertBefore(b, a);
    } else if (bNext === a) {
      parent.insertBefore(a, b);
    } else {
      parent.insertBefore(b, aNext);
      parent.insertBefore(a, bNext);
    }
  };

  // Single-flush binary command interpreter (env.shief_flush)
  const shief_flush = (
    opPtr, opWordLen, u32Ptr, u32Len, f64Ptr, f64Len, strPtr, strByteLen, strFlags
  ) => {
    inFlush = true;
    try {
      syncViews();
      let opIdx   = opPtr >>> 2;
      const opEnd = opIdx + opWordLen;
      let ap      = u32Ptr >>> 2;
      let fp      = f64Ptr >>> 3;

      // Layer 3: Single bulk TextDecoder call for entire ASCII batch (>= 128 B)
      const allAscii = (strFlags & 1) !== 0;
      const batchStr = (allAscii && strByteLen >= 128)
        ? decoder.decode(u8.subarray(strPtr, strPtr + strByteLen))
        : null;

      const readAscii = (off, len) =>
        batchStr !== null ? batchStr.slice(off, off + len)
        : (len <= 24 ? decodeShortAscii(strPtr + off, len)
                     : decoder.decode(u8.subarray(strPtr + off, strPtr + off + len)));

      const readUtf8 = (off, len) =>
        decoder.decode(u8.subarray(strPtr + off, strPtr + off + len));

      // IMPORTANT: u32 elements are unsigned [0..2^32-1], so test bit 31 with bitwise AND (never `< 0`!)
      const readTaggedStr = (off, lenAndAscii) => {
        const len = lenAndAscii & 0x7FFFFFFF;
        return (lenAndAscii & 0x80000000) !== 0 ? readAscii(off, len) : readUtf8(off, len);
      };

      // Shared mutable cursor ctx passed to HYDRATE / MOUNT_BATCH (zero per-batch return object alloc!)
      const ctx = { nodes, STRINGS, getTmpl, readAscii, readUtf8, u32, f64, ap, fp };

      // Tight packed-4-opcode decoder loop
      while (opIdx < opEnd) {
        let word = u32[opIdx++];
        for (let shift = 0; shift < 32; shift += 8) {
          const op = (word >>> shift) & 0xFF;
          switch (op) {
            case 0x00: break; // OP_NOP
            case 0x01: { // OP_CLONE_TMPL
              const t = u32[ap++], p = u32[ap++], base = u32[ap++];
              HYDRATE[t](ctx, base, nodes[p], null);
              break;
            }
            case 0x02: { // OP_CLONE_TMPL_BEFORE
              const t = u32[ap++], p = u32[ap++], anc = u32[ap++], base = u32[ap++];
              HYDRATE[t](ctx, base, nodes[p], anc === 0xFFFFFFFF ? null : nodes[anc]);
              break;
            }
            case 0x03: { // OP_MOUNT_LIST_BATCH
              const t = u32[ap++], p = u32[ap++], anc = u32[ap++];
              const count = u32[ap++], flagsStride = u32[ap++], base = u32[ap++];
              ctx.ap = ap; ctx.fp = fp;
              MOUNT_BATCH[t](
                ctx, nodes[p], anc === 0xFFFFFFFF ? null : nodes[anc],
                count, flagsStride, base
              );
              ap = ctx.ap; fp = ctx.fp;
              break;
            }
            case 0x04: nodes[u32[ap++]].data = STRINGS[u32[ap++]]; break;
            case 0x05: nodes[u32[ap++]].data = "" + u32[ap++]; break;
            case 0x06: nodes[u32[ap++]].data = "" + (u32[ap++] | 0); break;
            case 0x07: nodes[u32[ap++]].data = "" + f64[fp++]; break;
            case 0x08: {
              const n = u32[ap++], off = u32[ap++], len = u32[ap++];
              nodes[n].data = readAscii(off, len);
              break;
            }
            case 0x09: {
              const n = u32[ap++], off = u32[ap++], len = u32[ap++];
              nodes[n].data = readUtf8(off, len);
              break;
            }
            case 0x0A: nodes[u32[ap++]].appendData(STRINGS[u32[ap++]]); break;
            case 0x0B: { // OP_SET_TEXT_PARTS
              const n = u32[ap++], k = u32[ap++];
              let out = "";
              for (let i = 0; i < k; i++) {
                const tag = u32[ap++];
                if (tag === 0) out += STRINGS[u32[ap++]];
                else if (tag === 1) out += u32[ap++];
                else if (tag === 2) { const o = u32[ap++], l = u32[ap++]; out += readAscii(o, l); }
                else { const o = u32[ap++], l = u32[ap++]; out += readUtf8(o, l); }
              }
              nodes[n].data = out;
              break;
            }
            case 0x0C: {
              const n = u32[ap++], a = u32[ap++], v = u32[ap++];
              nodes[n].setAttribute(STRINGS[a], STRINGS[v]);
              break;
            }
            case 0x0D: {
              const n = u32[ap++], a = u32[ap++], o = u32[ap++], la = u32[ap++];
              nodes[n].setAttribute(STRINGS[a], readTaggedStr(o, la));
              break;
            }
            case 0x0E: nodes[u32[ap++]].removeAttribute(STRINGS[u32[ap++]]); break;
            case 0x0F: nodes[u32[ap++]].className = STRINGS[u32[ap++]]; break;
            case 0x10: {
              const n = u32[ap++], c = u32[ap++], on = u32[ap++];
              nodes[n].classList.toggle(STRINGS[c], on !== 0);
              break;
            }
            case 0x11: {
              const n = u32[ap++], p = u32[ap++], o = u32[ap++], la = u32[ap++];
              nodes[n].style.setProperty(STRINGS[p], readTaggedStr(o, la));
              break;
            }
            case 0x12: {
              const n = u32[ap++], p = u32[ap++], v = u32[ap++];
              nodes[n][STRINGS[p]] = (v !== 0);
              break;
            }
            case 0x13: {
              const n = u32[ap++], o = u32[ap++], la = u32[ap++];
              nodes[n].value = readTaggedStr(o, la);
              break;
            }
            case 0x14: {
              const p = u32[ap++], n = u32[ap++], anc = u32[ap++];
              nodes[p].insertBefore(nodes[n], anc === 0xFFFFFFFF ? null : nodes[anc]);
              break;
            }
            case 0x15: nodes[u32[ap++]].remove(); break;
            case 0x16: {
              const base = u32[ap++], k = u32[ap++];
              for (let i = 0; i < k; i++) nodes[base + i] = null;
              break;
            }
            case 0x17: { // OP_CLEAR_CHILDREN
              const p = u32[ap++], base = u32[ap++], k = u32[ap++];
              nodes[p].textContent = "";
              for (let i = 0; i < k; i++) nodes[base + i] = null;
              break;
            }
            case 0x18: {
              const p = u32[ap++], a = u32[ap++], b = u32[ap++];
              swapNodes(nodes[p], nodes[a], nodes[b]);
              break;
            }
            case 0x19: { // OP_BIND_EVENT (per-kind expando so multi-event elements never clobber!)
              const el = nodes[u32[ap++]];
              const packed = u32[ap++];
              el[H_KEYS[packed >>> 16]] = packed & 0xFFFF; // HandlerTag (0 = none, >= 1 = active)
              el.__s = u32[ap++];                          // rowSlotId
              break;
            }
            case 0x1A: nodes[u32[ap++]].focus(); break;
          }
        }
      }
    } finally {
      inFlush = false;
    }
    // Drain any synchronous DOM events (e.g. focus/blur fired by OP_FOCUS) safely post-flush
    while (pendingEvents.length > 0) {
      const h = pendingEvents.shift(), s = pendingEvents.shift(), p = pendingEvents.shift();
      wasm.shief_dispatch_event(h, s, p);
    }
  };

  // Streaming compilation + instantiation (V8 Liftoff compiles during network download)
  const { instance } = await WebAssembly.instantiateStreaming(fetch(wasmUrl), {
    env: {
      shief_flush,
      shief_panic: (ptr, len) => {
        syncViews();
        console.error("Shief panic:", decoder.decode(u8.subarray(ptr, ptr + len)));
      },
    },
  });
  wasm = instance.exports;
  memory = wasm.memory;

  // Root-level single-listener Event Delegation (0 per-row addEventListener calls!)
  const encoder = new TextEncoder();
  const EVENT_KIND_MAP = { click: 0, input: 1, change: 2, keydown: 3, submit: 4, focus: 5, blur: 6 };
  for (const evtName of DELEGATED_EVENTS) {
    const kind = EVENT_KIND_MAP[evtName];
    const hKey = H_KEYS[kind];
    const isNonBubbling = (kind === 5 || kind === 6); // focus / blur: check e.target only!
    rootEl.addEventListener(evtName, (e) => {
      let el = e.target;
      while (el && el !== rootEl) {
        const handlerTag = el[hKey];
        if (handlerTag) { // HandlerTag >= 1 (0 is reserved as none)
          if (!el.isConnected) return; // guard against stale detached-node dispatch!
          const rowSlotId = el.__s | 0;
          let payload = 0;
          if (kind === 1 || kind === 2) { // input / change -> write UTF-8 to growable ingress buffer
            if (el.type === "checkbox") {
              payload = el.checked ? 1 : 0;
            } else {
              const val = el.value;
              const maxBytes = val.length * 3;
              const cap = wasm.shief_ingress_cap();
              const ptr = maxBytes > cap ? wasm.shief_ingress_ensure(maxBytes) : wasm.shief_ingress_ptr();
              syncViews(); // refresh u8 if shief_ingress_ensure triggered memory.grow
              const { written } = encoder.encodeInto(val, u8.subarray(ptr, ptr + wasm.shief_ingress_cap()));
              payload = written;
            }
          } else if (kind === 3) {
            payload = e.keyCode | 0;
          } else if (kind === 4) {
            e.preventDefault();
          }
          dispatchOrQueue(handlerTag, rowSlotId, payload);
          return;
        }
        if (isNonBubbling) return; // preserve standard non-bubbling focus/blur semantics!
        el = el.parentNode;
      }
    }, isNonBubbling);
  }

  wasm.shief_init(0); // Mount root component into nodes[0]
  return { wasm };
}
```

#### Example Compiler-Emitted `MOUNT_BATCH[0]` (`shief-manifest.js` for `js-framework-benchmark` Row)

For the benchmark row template (`<tr><td class="col-md-1"> </td><td class="col-md-4"><a> </a></td><td class="col-md-1"><a><span class="glyphicon glyphicon-remove" aria-hidden="true"></span></a></td><td class="col-md-6"></td></tr>`), `MetaM` emits **one** monomorphic JS batch factory (`stride = 3`: `+0 = <tr>`, `+1 = id TextNode`, `+2 = label TextNode`; event targets don't even need `nodes[]` slots because their per-kind expandos `el.__h0` / `el.__s` are stamped right here during hydration!):

```javascript
// Compiler-emitted in shief-manifest.js — zero per-row closures, zero return-object alloc!
// Locked ABI v1.1: mutates ctx.ap (and ctx.fp if floats) in place; reads non-contiguous base FIRST.
MOUNT_BATCH[0] = (ctx, parent, anchor, count, flagsStride, firstBase) => {
  const { nodes, getTmpl, readAscii, readUtf8, u32 } = ctx;
  const tmpl = getTmpl(0);
  const contiguous = (flagsStride & 0x10000) !== 0;
  const stride = flagsStride & 0xFFFF; // 3 dynamic handles/row: [tr, idText, labelText]
  const useFrag = count > 1;
  const frag = useFrag ? document.createDocumentFragment() : null;
  let base = firstBase;
  let ap = ctx.ap;

  for (let i = 0; i < count; i++) {
    if (!contiguous) base = u32[ap++]; // non-contiguous recycled rowBaseNodeId FIRST
    const rowSlot   = u32[ap++];
    const rowId     = u32[ap++];
    const strOff    = u32[ap++];
    const lenAscii  = u32[ap++];

    const tr      = tmpl.cloneNode(true);       // 1 C++ Blink deep clone
    const tdId    = tr.firstChild;              // static walk path (precomputed by MetaM!)
    const idText  = tdId.firstChild;
    const tdLbl   = tdId.nextSibling;
    const aSelect = tdLbl.firstChild;
    const lblText = aSelect.firstChild;
    const aRemove = tdLbl.nextSibling.firstChild;

    idText.data  = "" + rowId;                  // Layer 1: raw u32 -> string
    const len    = lenAscii & 0x7FFFFFFF;
    // Unsigned bit-31 ASCII test (never `< 0` on Uint32Array!)
    lblText.data = (lenAscii & 0x80000000) !== 0 ? readAscii(strOff, len) : readUtf8(strOff, len);

    // Per-EventKind click expando (__h0); HandlerTag >= 1 (0 reserved as none)
    aSelect.__h0 = 1; aSelect.__s = rowSlot;    // click -> TAG_SELECT_ROW
    aRemove.__h0 = 2; aRemove.__s = rowSlot;    // click -> TAG_REMOVE_ROW

    nodes[base]     = tr;
    nodes[base + 1] = idText;
    nodes[base + 2] = lblText;
    if (contiguous) base += stride;
    if (useFrag) frag.appendChild(tr);
    else         parent.insertBefore(tr, anchor); // handles count === 1 with non-null anchor!
  }
  if (useFrag) parent.insertBefore(frag, anchor);
  ctx.ap = ap;
};
```

Look at what that inner loop accomplishes on `07_create10k`:
* **0** JS closures allocated across 10,000 rows.
* **0** reactive `Owner` / `Signal` / `Computation` / `Link` objects allocated.
* **0** `addEventListener` calls.
* **1** `TextDecoder.decode()` call for all 10,000 labels combined.
* **1** WASM → JS flush call for the entire 10,000-row creation.
* **3** monomorphic `nodes[]` array writes per row (matching `vanillajs-1`!).

---

## 4. Quantitative Performance Model vs. SolidJS

### 4.1 Methodology & Hard Browser Floor Calibration

All projections below are grounded in the Chrome 130–150+ M-series reference baseline established in [03-solidjs-perf-research.md](file:///Users/milo/Desktop/js/shief/03-solidjs-perf-research.md). Every scenario separates:
1. **Blink Render Floor (Immovable)**: C++ `Recalculate Style` + `Layout` + `Paint` + `Composite` + unavoidable Blink DOM tree construction (`cloneNode`, `appendChild`, `insertBefore`, `CharacterData.data`, `textContent = ""`). Identical across VanillaJS, SolidJS, and Shief for identical DOM mutations.
2. **Framework Overhead Slice (Competable)**: State mutations, reactive graph setup/propagation/teardown, WASM↔JS boundary crossings, UTF-8→UTF-16 string transcoding, and V8 GC pauses.

### 4.2 Operation-by-Operation Accounting Across Every `js-framework-benchmark` Scenario

#### Master Accounting Table (Allocations, Crossings, OpBuf Bytes, DOM Ops)

| Scenario (Weight) | WASM Heap Allocs (Steady-State) | JS Heap Allocs (Shief vs. SolidJS) | WASM↔JS Crossings | OpBuffer Payload | DOM WebIDL Ops |
| :--- | :--- | :--- | :---: | :--- | :--- |
| **`01_run1k`** (0.64) | 1,000 fused `String` labels (`join3` pre-sized buffer, 1 alloc/row vs 4× `s!"..."`); 0 closures; 0 Owners | **~1,000 sliced strings** vs. **~10,000–12,000** JS reactive objs+closures+strings | **2** (1 evt + 1 flush) | 1 `MOUNT_LIST_BATCH` + 16 KB args + 22–25 KB ASCII `str_buf` | 1k `cloneNode`, 2k `.data`, 1k `appendChild` (frag) + 1 `insertBefore` |
| **`02_replace1k`** (0.56) | 1,000 fused `String` labels (slab-reused from freed 1k!); 0 Owners | **~1,000 sliced strings** vs. **~10k–12k** new + **10k–12k** disposed (V8 GC!) | **2** | 1 `CLEAR_CHILDREN` + 1 `MOUNT_LIST_BATCH` + 41 KB | 1 `textContent=""` + same as `01_run1k` |
| **`03_update10th1k_x16`** (0.56) | **Mode A (Headline, idiomatic `++ " !!!"`)**: 100 `String` appends/click (FBIP moved out of `col_label` before `++`)<br>**Mode B (Compiler-fused `APPEND_TEXT_STATIC`)**: 100 `String` appends (or 0 if rope-backed) | **Mode A**: 100 sliced strings/click<br>**Mode B**: **0** JS strings/click<br>vs. SolidJS: ~100–300 ConsStrings + 100 signal/effect runs | **2** / click (32 total) | **Mode A**: 100 `SET_TEXT_ASCII` + **~5.4 KB/click avg** (22 B → 86 B across 16 clicks, ~86 KB total)<br>**Mode B**: 100 `APPEND_TEXT_STATIC` (825 B/click) | **Mode A**: 100 `.data = s` (1 `TextDecoder`/click)<br>**Mode B**: 100 `.appendData(" !!!")` |
| **`04_select1k`** (0.19) | **0** | **0** vs. SolidJS: `Map` lookup + 2 effect re-runs | **2** | 2 `SET_CLASS_STATIC` (20 B total!) | 2 `tr.className = ...` |
| **`05_swap1k`** (0.13) | **0** | **0** vs. SolidJS: array diff + swap path | **2** | 1 `SWAP_NODES` (16 B total!) | 2 `insertBefore` |
| **`06_remove-one-1k`** (0.53) | **0** (frees 1 `String` to slab) | **0** vs. SolidJS: 1 `Owner` disposer + `Map.delete` | **2** | 1 `REMOVE_NODE` + 1 `FREE_NODES` (16 B) | 1 `tr.remove()` |
| **`07_create10k`** (0.56) | 10,000 fused `String` labels (`join3`); 0 closures; 0 Owners | **~10,000 sliced strings** vs. **~80,000–120,000** JS objs (triggers V8 Scavenge/Major GC!) | **2** | 1 `MOUNT_LIST_BATCH` + 160 KB growable args + 220–250 KB `str_buf` (1 `TextDecoder`!) | 10k `cloneNode`, 20k `.data`, 10k `appendChild` + 1 `insertBefore` |
| **`08_create1k-after1k_x2`** (0.55) | 1,000 fused `String` labels/click (in-place array append) | **~1,000 sliced strings** vs. **~10k–12k** JS objs + prefix scan | **2** / click | 1 `MOUNT_LIST_BATCH` + 41 KB | 1k `cloneNode`, 2k `.data`, 1 `insertBefore` |
| **`09_clear1k_x8`** (0.42) | **0** (1k `String`s returned to slab in ~40 µs; $O(1)$ table reset) | **0** vs. SolidJS: **1,000 `disposer()`** calls + `cleanNode` + `Map.delete` × 8 | **2** / click | 1 `CLEAR_CHILDREN` (16 B!) | 1 `tbody.textContent = ""` + 3k `nodes[i]=null` |

#### Quantitative Wall-Clock Timing & Weighted Geometric Mean Model

Timings anchored to Chrome 130–150+ M-series reference measurements from `03-solidjs-perf-research.md`, calibrated honestly against bare-metal Rust Sledgehammer (`1.03–1.05×`, `07_create10k`: 395–420 ms) so Shief does not undercount WASM string construction, JS dispatch, or Blink reflow floors:

| Benchmark ID (Weight) | Blink Render + Core DOM Floor (ms) | VanillaJS (`1.00×`) | SolidJS (`1.03–1.12×`) | **Shief Modeled (ms)** | **Shief / Vanilla Ratio** | **Shief vs. SolidJS Assessment** |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **`01_run1k`** (0.64) | ~26.5 | 28.8 | 29.9 (`1.04×`) | **29.3–29.6** *(+0.4–0.6 ms WASM+join3 + 0.1 ms TextDec)* | **`1.02–1.03×`** | **Modest win (~1–2% faster)** |
| **`02_replace1k`** (0.56) | ~29.0 | 32.0 | 34.8 (`1.09×`) | **32.6–33.2** *(O(1) clear + slab reuse, 0 GC)* | **`1.02–1.04×`** | **Clear win (~4.5–6.5% faster)** |
| **`03_update10th1k_x16`** (0.56) | ~12.5 | 15.0 | 17.0 (`1.13×`) | **15.8–16.8 (Mode A, headline)**<br>**15.1–15.6 (Mode B, fused)** | **`1.05–1.12×` (A)**<br>**`1.01–1.04×` (B)** | **Mode A: Tie / slim win (~1–7%)**<br>**Mode B: Clear win (~8–11%)** |
| **`04_select1k`** (0.19) | ~3.0 | 3.3 | 4.0 (`1.21×`) | **3.45–3.75** *(~15 ns WASM + JS dispatch + 2 className writes)* | **`1.05–1.14×`** | **Tie / tiny win** *(90% Blink floor)* |
| **`05_swap1k`** (0.13) | ~21.8 | 22.6 | 24.8 (`1.10×`) | **22.9–23.8** *(~20 ns WASM + 1 SWAP_NODES)* | **`1.01–1.05×`** | **Tie / tiny win** *(95% Blink reflow)* |
| **`06_remove-one-1k`** (0.53) | ~14.0 | 15.2 | 16.4 (`1.08×`) | **15.4–15.8** *($O(N)$ `u32` `memmove` + `slotToVisual` fixup ~3 µs + 1 remove)* | **`1.01–1.04×`** | **Tie / slim win** *(90% Blink floor)* |
| **`07_create10k`** (0.56) | ~345.0 | 387.0 | 420.0 (`1.09×`) | **395–405** *(+5–10 ms WASM+join3 + 1.5 ms bulk TextDec; 0 GC!)* | **`1.02–1.05×`** | **Strongest win (~3.5–6% faster)** |
| **`08_create1k-after1k_x2`** (0.55) | ~27.5 | 30.2 | 32.8 (`1.09×`) | **30.8–31.4** *(in-place append + MOUNT_BATCH)* | **`1.02–1.04×`** | **Clear win (~4–6% faster)** |
| **`09_clear1k_x8`** (0.42) | ~13.0 | 14.5 | 16.8 (`1.16×`) | **14.7–15.1** *(O(1) table reset + `textContent=""`)* | **`1.01–1.04×`** | **Clear win (~10–12% faster)** |
| **Weighted Geometric Mean (CPU)** | — | **`1.00×`** | **`1.09×`** *(1.03–1.12× range)* | — | **`1.02×–1.05×` (Mode A)**<br>**`1.01×–1.04×` (Mode B)** | **Measurable, honest win over SolidJS (~4%–7% GeoMean)** |

#### Startup, Bundle Size & Memory Model

| Metric | VanillaJS | SolidJS | **Shief Modeled** | Assessment |
| :--- | :---: | :---: | :---: | :--- |
| **Transfer Size (brotli)** | ~2.5 KB | ~6–8 KB | **24–33 KB** best-case *(realistic `24–42 KB`)* | Higher than SolidJS (WASM runtime floor), squarely inside `< 30–50 KB` budget; ~1–2 ms network delta on 4G. |
| **Streaming Bootup Time** | ~1.0× | ~1.05× | **~1.12–1.20×** *(+2–4 ms Liftoff compile)* | **Honest trade-off**: WASM instantiation has a fixed ~2–4 ms floor vs. 7 KB JS parse. Mitigated via `WebAssembly.instantiateStreaming`. |
| **`ready memory`** | ~2.5 MB | ~2.7 MB | **~3.0–3.2 MB** *(256 KB initial WASM + JS host)* | Slightly above SolidJS (+0.3–0.5 MB) due to initial 4-page linear memory + module instance. |
| **`run1k` / `create10k` Memory** | Baseline | +1.5–4.5 MB (reactive objects + nursery) | **+0.6–1.4 MB** *(flat SoA + `nodes[]` slab)* | **Beats SolidJS on active data memory!** Zero per-row JS reactive objects (`80k–120k` objects eliminated). |
| **`repeated clear memory` (Leak Test)** | Flat | Slight GC sawtooth | **Strictly Flat** *(slab reuse + `nodes[i]=null`)* | **Matches VanillaJS / beats SolidJS**; deterministic Perceus RC frees `String`s immediately with zero GC pauses. |

---

### 4.3 Honest Floor, Bottleneck & Sensitivity Analysis

1. **Where Shief Wins Decisively**:
   - **`07_create10k`, `02_replace1k`, `09_clear1k_x8`, `01_run1k`, `08_create1k-after1k_x2`**: Eliminating 8–12 JS reactive objects per row, per-row `Owner` disposers, and V8 Scavenge/Mark-Compact pauses removes ~60%–80% of SolidJS's slowdown over VanillaJS. Here Shief aligns closely with bare-metal Sledgehammer (`1.02–1.05×`) and beats SolidJS by **2%–12%**.
   - **Compute-Intensive Reactive Graphs (`js-reactivity-benchmark` / trading grids / CAD / dashboards)**: Where Blink's render floor is 0%, compile-time static DAG bitmasks + unboxed WASM `i32`/`f64` math + zero-GC FBIP beat JS dynamic signal graphs by **2×–10×**.
2. **Where Blink Dominates (Hard Physical Floor)**:
   - **`04_select1k` (~90% Blink)**, **`05_swap1k` (~95% Blink table reflow)**, **`06_remove-one-1k` (~90% Blink)**: Even reducing framework time from ~1.0 ms to <0.1 ms yields only 0.3–1.0 ms total delta. Expect a **tie / tiny win** over SolidJS within run-to-run Chrome paint variance.
3. **Where WASM Is Most Vulnerable (Sensitivity Break-Even)**:
   - **`03_update10th1k_x16` String Transcoding Sensitivity**: In Mode A (headline, full dynamic strings), 100 strings × 16 clicks = 1,600 string updates averaging ~5.4 KB/click (~86 KB total across 16 clicks as labels grow from ~22 B to ~86 B). With Layer 3's single-batch `TextDecoder.decode()`, total transcoding overhead across all 16 clicks is **~0.35–0.50 ms** (`15.8–16.8 ms` total, tying or narrowly beating SolidJS's `17.0 ms`). **If Layer 3 were broken** and `TextDecoder.decode()` were called per-string (1,600 calls × ~200 ns + glue = ~1.5–3.0 ms), Shief would drop to `18.5+ ms` and **lose to SolidJS**! Thus the $O(1)$ `m_size - 1 == m_length` ASCII flag + unsigned bit-31 check + single-batch `TextDecoder` is a hard load-bearing invariant.
   - **Cold Startup (`bootup`)**: At 24–42 KB brotli, `WebAssembly.instantiateStreaming` still pays ~2–4 ms of fixed browser WASM compilation/instantiation overhead compared to SolidJS's 6–8 KB JS bundle. Shief accepts a modest ~3 ms cold-boot delta in exchange for superior steady-state frame times, zero GC pauses, and Lean 4 compile-time safety.

---

### 4.4 Top Engineering Risks & Concrete Mitigations

| # | Risk | Severity | Failure Mode | Concrete Engineering Mitigation & CI Guardrail |
| :-: | :--- | :---: | :--- | :--- |
| **1** | **Accidental `wasm32` `UInt32`/`Float` Boxing** | **Critical** | A single polymorphic `Array UInt32` or unspecialized `Signal α` silently emits `lean_box_uint32` -> 10k heap allocs per frame. | Enforce `UInt32Array`/`UInt64Array` in all runtime tables, `@[specialize]` on all public combinators, and a CI check grepping emitted hot C units for `lean_box_uint32`/`lean_box_float` (`== 0`). |
| **2** | **Accidental `ST.Ref` `rc == 2` Copy-on-Write** | **Critical** | Calling `rtRef.get` instead of `rtRef.take`/`modify` bumps `Runtime.m_rc` to `2`, turning $O(1)$ `UInt32Array.uset` into $O(N)$ full array copies! | Expose `Runtime` *only* through `runEventTurn`'s `ST.Ref.take`/`set` harness; assert `lean_is_exclusive` in debug builds (`-DSHIEF_ASSERT_EXCLUSIVE`) on every `KeyedTable` and `ReactiveArena` write. |
| **3** | **Non-ASCII Mixed-Batch String Regression** | **High** | A single emoji in a 10,000-row batch clears `g_str_flags` bit 0 (`allAscii = 0`), forcing 10,000 per-row `TextDecoder.decode()` calls! | Upgrade Layer 3 for mixed batches: keep `0x08 OP_SET_TEXT_ASCII` (for the 9,999 ASCII rows) packed in a **separate ASCII-only sub-range** (or emit a compact `utf16Len` side-channel for non-ASCII strings) so `allAscii` never degrades the entire batch due to one Unicode row. |
| **4** | **Transitive Lean `Init` Bundle Bloat** | **High** | User code accidentally importing `Std.Format` or `deriving Repr` pulls in 250+ KB of dead module initializers. | `shief-prune` `.trace` dead-initializer stripper + `--gc-sections` + CI bundle-size gate failing if benchmark `app.wasm.br > 35 KB`. |
| **5** | **`libleanrt-web` ABI Drift Across Lean 4 Releases** | **High** | Upstream Lean 4 updates `lean.h` object tags or LCNF C emitter helpers, breaking `libleanrt-web`. | Pin upstream `lean.h` struct layout assertions (`_Static_assert(sizeof(lean_object) == 8)`) and run an automated upstream ABI conformance test suite on every Lean toolchain bump. |
| **6** | **JS Manifest Size Growth on Large Apps** | **Medium** | Generating a custom `MOUNT_BATCH[t]` JS function for 200 different templates could bloat `shief-manifest.js`. | Emit specialized inline `MOUNT_BATCH[t]` JS loops *only* for templates inside `KeyedTable`/`For` hot loops; compile cold one-off page templates to a compact data-driven bytecode walk descriptor (~15 bytes/template) interpreted by a single shared 40-line `HYDRATE` walker. |
| **7** | **V8 `nodes[]` Array Deoptimization / Memory Retention** | **Medium** | Using `delete nodes[id]` turns `nodes` into slow dictionary mode; failing to null removed handles leaks detached Blink DOM subtrees. | Strictly enforce `nodes[i] = null` in `OP_FREE_NODES` / `OP_CLEAR_CHILDREN`, plus periodic `nodes.length = highWater` shrinking when `NodeIdAllocator.nextId` rewinds after bulk clears (guaranteeing flat `repeated clear memory`). |
