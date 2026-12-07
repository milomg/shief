# Lean 4 Compiler, Runtime, Metaprogramming & WebAssembly Research Report

> **Target Goal**: Inform the architecture of a new Lean 4 -> WebAssembly web UI framework that is both ergonomically clean and **measurably faster than SolidJS**.

---

## Executive Summary & Key Findings

Compiling a Lean 4 web framework to WebAssembly that can realistically beat SolidJS is **technically feasible**, but only if the framework avoids three major traps of naive Lean-to-WASM compilation and exploits three unique superpowers of Lean 4:

### Three Traps to Avoid (Mandatory Engineering Constraints)
1. **Never ship stock `libleanrt` + Emscripten**: Stock `libleanrt` pulls in C++ exceptions (`-fexceptions`), `libuv`, `pthreads`, `GMP`, and `mimalloc`, producing multi-megabyte bundles and atomic RC overhead. A browser UI framework must target **`wasm32-unknown-unknown`** with a **minimal pure-C11 runtime (`libleanrt-web`)** (single-threaded non-atomic RC, no `libuv`, no C++ exceptions, no `GMP` in hot paths), targeting **25–60 KB brotli** for real apps.
2. **Never hit the `wasm32` 32-bit pointer-tagging trap**: On 32-bit `wasm32` (`sizeof(void*) == 4`), Lean's tagged immediates hold only 31 bits (`LEAN_MAX_SMALL_NAT = 2^31 - 1`). Boxing a `UInt32`, `USize`, or `Float` into a polymorphic slot (`Array UInt32`, unspecialized `Signal α`) **heap-allocates a `lean_ctor_object`**. Hot UI structures must use unboxed scalar struct fields, `@[specialize]`/`@[inline]`, small `Nat`/31-bit handles, and packed scalar arrays (`ByteArray`, `FloatArray`, and custom `UInt32Array` backed by `lean_sarray_object`).
3. **Never make per-DOM-operation WASM->JS calls**: Naive per-op FFI (like standard `web-sys`) loses badly to SolidJS due to boundary crossings and per-string `TextDecoder.decode()` overhead. The framework must use a **Sledgehammer-style binary command buffer** in linear memory written directly from Lean via `@[extern]` C shims, flushed in **one single WASM->JS call per frame/event**, combined with `<template>` cloning, packed `u32` opcode streams, static string interning, and integer DOM node handles.

### Three Lean 4 Superpowers That Can Beat SolidJS
1. **Zero-GC, Non-Atomic Perceus RC + FBIP (`reset`/`reuse`)**: With `LEAN_MULTI_THREAD` disabled on single-threaded `wasm32`, Lean's reference counting becomes plain non-atomic `i32` arithmetic with zero stop-the-world GC pauses. Combined with borrow inference, `reset`/`reuse` recycling, and `ST.Ref` (`lean_st_ref_take`/`set`) exclusive in-place array updates, state churn avoids V8 nursery scavenging spikes.
2. **Type-Aware `MetaM` Metaprogramming as a Zero-Runtime UI Compiler**: Unlike SolidJS's type-unaware Babel AST transform, Lean 4's `syntax`/`elab`/`MetaM` elaborator has full access to types and expressions at compile time. It can extract static `<template>` HTML strings, precompute DOM walk paths, **statically unroll dependency graphs into monomorphic update functions** (eliminating SolidJS's runtime subscriber tracking lists and per-row closure allocations), and fold static bindings to zero-cost opcodes.
3. **Compile-Time Formal Guarantees**: Lean 4 can statically verify glitch-free topological update ordering (via `decide`/proof obligations at elaboration time), enforce strongly typed DOM nesting/attributes and leak-free scoped lifetimes, and formally verify the keyed list reconciliation algorithm and binary command-buffer codec.

---

## 1. Lean 4 -> WASM Compilation Pipeline (2025–2026 Status)

### 1.1 Current Ecosystem Landscape

Lean 4 compiles source code through its **LCNF (Lean Compiler Normal Form)** optimization pipeline (which replaced the legacy IR pipeline for simplification, closure conversion, borrow inference, and RC/reuse insertion) and emits **standard C11 code** (`emitC`) as its primary backend. While Lean 4 also maintains an **LLVM backend** (upgraded to modern LLVM toolchains up to LLVM 22 in recent releases), there is **no turnkey upstream standalone Lean -> raw WASM codegen** without going through C or LLVM + runtime linking.

In 2025–2026, community Lean-to-WASM efforts fall into two distinct categories:

| Category | Representative Projects | Pipeline | Typical Footprint | Suitability for Web UI Framework |
| :--- | :--- | :--- | :--- | :--- |
| **Browser Compiler / IDE** | `Qedium/lean4-wasm`, `@live-codes/lean-wasm`, `leanlab`, `cauli/lean4-wasm-in-browser` | Full Lean C++ compiler + kernel + LSP cross-compiled via **Emscripten** (`wasm32`/`wasm64`), Web Workers, split asset manifests (`Init` upfront, `Std`/`Mathlib` on demand) | **45–75 MB** (with `.olean` libraries) | **Not suitable** for end-user web apps; proves Emscripten/WASM runtime viability only. |
| **AOT Application Compilation** | **`Millillion/lasm`**, `T-Brick/lean2wasm` | Lean 4 LCNF -> C -> **Clang / `wasm-ld` / Binaryen** (or Emscripten), reading Lake `.trace` files to link *only reachable C objects* against target-specific prebuilt runtime archives | Hundreds of KB (Node/WASI) down to tens of KB with stripped edge/browser runtimes + `wasm-opt` | **Strong architectural blueprint** for an AOT Lean 4 web framework. |

**Key lesson from `Millillion/lasm`**: Intercepting Lake's `.trace` dependency graph so that only transitively reachable Lean-emitted `.c` units are compiled and linked with `--gc-sections` and Binaryen (`wasm-opt`) is essential. Furthermore, `lasm` explicitly splits runtimes between heavy multi-threaded Node.js targets and stripped single-threaded Edge/Browser targets without OS sockets/processes.

### 1.2 Target Selection: `wasm32` vs. `wasm64`

Although compiler-in-the-browser forks (`Qedium/lean4-wasm`, `lasm` Node builds) use `wasm64` (`-sMEMORY64=1`) to accommodate multi-gigabyte proof environments, a high-performance browser UI framework **must target `wasm32-unknown-unknown`**:

* **Half the pointer footprint**: Every `lean_array_object`, `lean_ctor_object`, and `lean_closure_object` stores `lean_object*` pointers. On `wasm32`, pointers are 4 bytes instead of 8 bytes, doubling L1/L2 cache density and halving memory bandwidth during list updates.
* **No `wasm64` bounds-check penalty**: Browsers optimize `wasm32` linear memory accesses using virtual-memory 4 GB guard pages (zero software bounds checks). `wasm64` loses this optimization in V8/SpiderMonkey and incurs explicit 64-bit bounds checks on memory loads/stores.
* **Universal browser compatibility**: `wasm32` works identically across all desktop and mobile browsers without flags or `SharedArrayBuffer`/`COOP`/`COEP` headers.
* **Header efficiency**: On 32-bit `wasm32`, `lean_object` remains 8 bytes and its 32-bit `m_rc` field alone can thread the iterative deallocation free-list without 64-bit 48-bit pointer packing.

### 1.3 Dissecting `libleanrt` Dependencies & Minimal Browser Runtime (`libleanrt-web`)

Stock `libleanrt` is written in C++ and drags in heavy native dependencies that are unnecessary or actively harmful in a browser UI bundle:

| Stock `libleanrt` Dependency | Role in Native Lean 4 | Browser WASM Cost | Action for `libleanrt-web` |
| :--- | :--- | :--- | :--- |
| **C++ stdlib & C++ Exceptions** (`lean::exception`) | Internal error unwinding, runtime panics | Forces Emscripten `-fexceptions` / JS exception trampolines or Wasm EH overhead + large `libc++` footprint | **Eliminate completely.** Write `libleanrt-web` in **pure C11** (`-fno-exceptions -fno-rtti`); route `lean_panic_fn` to a JS console error + `wasm trap`. |
| **`libuv`** | Async I/O, timers, sockets, FS, event loop | Relies on POSIX/epoll/kqueue; huge Emscripten emulation shim | **Eliminate completely.** The browser's native event loop, `requestAnimationFrame`, `fetch`, and WebSockets are bridged directly via thin JS imports. |
| **`pthreads` / `LEAN_MULTI_THREAD`** | `Task.spawn`, thread pools, atomic RC | Requires `SharedArrayBuffer` + `COOP`/`COEP` headers; adds atomic RMW overhead to *every* RC op | **Disable (`#undef LEAN_MULTI_THREAD`).** UI runs single-threaded on the browser main thread; emit zero atomic instructions. |
| **`GMP` (`USE_GMP=ON`)** | Arbitrary-precision `Nat` / `Int` | Requires cross-compiling GMP ≥ 6.3.0 (~150–300 KB+ bloat) | **Disable (`USE_GMP=OFF`).** Use 31-bit tagged small `Nat` + either a tiny (~3 KB) pure-C fallback bignum implementation for rare `Nat` overflows or fixed-width `UInt32`/`Int32`/`UInt64` throughout the framework. |
| **`mimalloc` (`USE_MIMALLOC=ON`)** | Concurrent multi-threaded general allocator | ~80–150 KB binary size; thread-local heap machinery unused in single-threaded WASM | **Replace.** Implement a tiny (~2–4 KB) single-threaded **size-class slab/freelist allocator** (inspired by `LEAN_SMALL_ALLOCATOR`) for 8/16/24/32/48/64-byte `lean_object`s backed by `walloc`/`dlmalloc` for variable arrays + a bump scratch arena for per-frame DOM command buffers. |

#### What Emitted Lean C Code Actually Calls
Crucially, **Lean 4's emitted C files are pure C**, not C++. They `#include <lean/lean.h>` and call a small, well-defined ABI surface:
* Object lifecycle: `lean_alloc_ctor`, `lean_alloc_small_object`, `lean_inc_ref`, `lean_dec_ref`, `lean_dec_ref_cold`, `lean_free_small_object`, `lean_mark_persistent`
* Closures: `lean_alloc_closure`, `lean_apply_1`..`lean_apply_16`, `lean_apply_n`, `lean_apply_m`
* Containers: `lean_alloc_array`, `lean_array_push`, `lean_array_uset`, `lean_alloc_sarray`, `lean_byte_array_push`, `lean_mk_string_from_bytes`, `lean_string_append`, `lean_string_eq`
* Mutable state: `lean_st_mk_ref`, `lean_st_ref_get`, `lean_st_ref_set`, `lean_st_ref_take`, `lean_st_ref_swap`
* Small scalars & panic: `lean_nat_add`/`sub`/`mul`/`dec_eq`/`dec_lt` (fast-path inline on small tagged `Nat`), `lean_uint32_*`, `lean_panic_fn`

A purpose-built **pure-C11 `libleanrt-web`** implementing this ABI surface takes ~1,000–1,500 lines of C, compiles cleanly with `clang --target=wasm32-unknown-unknown -O3 -flto`, and links with `wasm-ld --no-entry --gc-sections --strip-all` followed by Binaryen `wasm-opt -Oz` (or `-O3` for maximum throughput).

### 1.4 Realistic Binary Size Targets

| Build Strategy | Uncompressed `.wasm` | Brotli-Compressed (`.wasm.br`) | Notes |
| :--- | :--- | :--- | :--- |
| Stock Emscripten + full `libleanrt` + `Init` | 2,000–10,000 KB | 500–2,500 KB | Unacceptable for public web apps |
| Stripped C++ `libleanrt` (`USE_GMP=OFF`, `USE_MIMALLOC=OFF`, no `libuv`, LTO + trace pruning) | 150–400 KB | 50–120 KB | Good prototype path (`lasm`-style) |
| **Custom pure-C `libleanrt-web` + pruned `Init` + `wasm-opt -Oz`** | **40–150 KB** | **18–55 KB** (+ 2–4 KB JS glue) | **Target production profile**; comparable to Rust Leptos/Dioxus, `< 5 ms` streaming compile |

> **Hidden Bloat Warning (`Init` Module Initializers)**: Lean 4 generates `initialize_<ModuleName>()` functions that eagerly construct module-level constants and pull in transitive imports (`Init.Data.Format`, `Std.Format`, `IO.FS`, `Repr` instances). The web framework's core library should depend only on minimal `Init.Core` / `Init.Data.Array.Basic` / `Init.Data.ByteArray` / `Init.Data.UInt` primitives and avoid `Repr`/`ToString` formatting machinery unless explicitly used.

---

## 2. Lean 4 Runtime Performance Characteristics on WASM

### 2.1 Exact `lean_object` Memory Layout on `wasm32`

Every heap-allocated Lean value begins with an 8-byte header (`lean.h`):

```c
typedef struct {
    int      m_rc;       // 4 bytes: reference count (0 = persistent/static, >0 = local RC)
    unsigned m_cs_sz:16; // 2 bytes: compact object size (for small allocator slab lookup)
    unsigned m_other:8;  // 1 byte:  num object fields (ctor) or elem_size (sarray)
    unsigned m_tag:8;    // 1 byte:  constructor tag (0..243) or special kind (Array=246, SArray=248, String=249, Closure=245, Ref=251)
} lean_object;           // Total: 8 bytes (perfectly aligned on wasm32)
```

Key concrete layouts on `wasm32` (`sizeof(void*) == 4`, `sizeof(size_t) == 4`):

* **`lean_ctor_object`**: `8B header + (num_objs * 4B pointers) + scalar_sz bytes`. Unboxed scalar fields (`UInt8`, `UInt16`, `UInt32`, `UInt64`, `Float`, `Bool`) are packed contiguously *after* `m_objs[]` with **zero individual heap allocations**.
* **`lean_array_object`**: `8B header + 4B m_size + 4B m_capacity + (capacity * 4B lean_object*)`.
* **`lean_sarray_object`** (`ByteArray`, `FloatArray`, and custom `UInt32Array`): `8B header + 4B m_size + 4B m_capacity + raw contiguous bytes`. `m_other` holds element byte width (`1` for `ByteArray`, `8` for `FloatArray`, `4` for a custom `UInt32Array`).
* **`lean_string_object`**: `8B header + 4B m_size (UTF-8 byte len + NUL) + 4B m_capacity + 4B m_length (Unicode scalar count) + char m_data[]`. **Strings are already UTF-8 in contiguous linear memory!**
* **`lean_closure_object`**: `8B header + 4B m_fun (WASM table index) + 2B m_arity + 2B m_num_fixed + (num_fixed * 4B captured args)`.

### 2.2 CRITICAL FINDING: The 32-Bit Pointer-Tagging Trap on `wasm32`

Lean 4 uses the lowest bit (`ptr & 1 == 1`) to distinguish immediate unboxed scalars from heap pointers:
* `LEAN_MAX_SMALL_NAT = SIZE_MAX >> 1` = **$2^{31} - 1$** (`2,147,483,647`) on `wasm32`.
* **`Bool`, `UInt8`, `UInt16`, nullary enum tags, and small `Nat` (`< 2^31`)** fit directly inside a 32-bit tagged immediate via `lean_box(v)` — **zero heap allocation everywhere**, even inside polymorphic `Array α` or `Option α`.
* **THE TRAP**: Because a `UInt32` or `USize` requires 32 full bits and a `wasm32` pointer only has 31 payload bits after the tag bit, `lean.h` defines:
  ```c
  // When sizeof(void*) == 4 (wasm32!):
  static inline lean_obj_res lean_box_uint32(uint32_t v) {
      lean_object * r = lean_alloc_ctor(0, 0, sizeof(uint32_t)); // HEAP ALLOCATES 12+ BYTES!
      lean_ctor_set_uint32(r, 0, v);
      return r;
  }
  ```
  The exact same heap allocation occurs for `lean_box_usize`, `lean_box_uint64`, and `lean_box_float` whenever they cross a **polymorphic boundary** (e.g., `Array UInt32`, `Option UInt32`, unspecialized `Signal UInt32`, or closures capturing a `UInt32` in `m_objs[]`).

#### Mandatory Mitigations for `wasm32` Performance
1. **Unboxed Struct Fields**: Store `UInt32`/`Float`/`Bool` as concrete fields in a `structure` (e.g., `structure RowData where id : UInt32; selected : Bool; label : String`) — Lean packs them inline in the constructor's scalar tail without boxing.
2. **Packed Scalar Arrays (`lean_sarray_object`)**: Never use `Array UInt32` for dense tables (signal slots, DOM handles, dirty bitsets, adjacency lists). Provide a framework-level **`UInt32Array`** (`@[extern]` over `lean_alloc_sarray(4, ...)`) alongside `ByteArray` and `FloatArray` for 100% unboxed, cache-contiguous storage.
3. **Aggressive `@[specialize]` and `@[inline]`**: Mark reactive combinators and update loops `@[specialize]` / `@[inline]` so LCNF specializes polymorphic `Signal α` / `For` / `Index` functions to concrete scalar types, keeping `uint32_t`/`double` in raw WASM `i32`/`f64` registers.
4. **31-Bit Small `Nat` / `Handle31` When Polymorphic Storage Is Needed**: Where an ID *must* live in a generic `lean_object*` slot, a small `Nat` (`< 2^31`) or `UInt16` boxes with **zero allocation** on `wasm32`.

### 2.3 Single-Threaded Non-Atomic RC, Borrow Inference & FBIP (`reset`/`reuse`)

In native multi-threaded Lean 4, `m_rc` can be positive (single-threaded), negative (multi-threaded atomic), or zero (persistent). Every `lean_inc`/`lean_dec` must check whether `m_rc > 0` before using non-atomic math.

**Single-Threaded WASM Optimization**: Because `libleanrt-web` never spawns threads (`#undef LEAN_MULTI_THREAD`), **no object is ever multi-threaded**. Every object is either persistent (`m_rc == 0`) or local (`m_rc > 0`):

```c
// Single-threaded libleanrt-web RC fast paths (compiles to ~4 WASM instructions, zero atomics!)
static inline void lean_inc_ref(lean_object * o) {
    if (LEAN_LIKELY(o->m_rc > 0)) {
        o->m_rc++;
    }
}

static inline void lean_dec_ref(lean_object * o) {
    if (LEAN_LIKELY(o->m_rc > 1)) {
        o->m_rc--;
    } else if (o->m_rc != 0) {
        lean_dec_ref_cold(o); // frees object + iterative child dec loop
    }
}

static inline bool lean_is_exclusive(lean_object * o) {
    return o->m_rc == 1; // Single integer compare!
}
```

Combined with Lean 4's Perceus-style compiler passes (*Counting Immutable Beans*):
* **Borrow Inference (`@&`)**: LCNF automatically infers borrowed parameters for functions that only inspect values (reading state, comparing keys, writing string bytes to the command buffer), **eliminating `inc`/`dec` pairs entirely** on read-only hot paths.
* **`reset`/`reuse` (FBIP)**: When a uniquely owned constructor (`m_rc == 1`) is pattern-matched and a same-sized constructor is allocated on the same path, LCNF emits `lean_reset` + `lean_reuse`, overwriting the existing memory block in place with **zero allocator calls**.
* **Exclusive In-Place Mutations via `ST.Ref` (`lean_st_ref_take` / `lean_st_ref_set`)**: A subtle RC pitfall in Lean 4 is calling `ref.get` and then mutating an `Array` — `ref.get` increments the array's `m_rc` to `2`, causing Copy-on-Write (`O(n)` copy)! Using `ref.modify` (which compiles to `lean_st_ref_take` — moving the value out and replacing the ref with a placeholder so `m_rc` stays `1` — followed by `Array.uset`/`Array.swapAt!`/`ByteArray.push` and `lean_st_ref_set`) guarantees **`lean_is_exclusive == true`**, giving **true `O(1)` in-place mutation** of reactive state stores and arenas!

### 2.4 Closure Allocation & Indirect Call Hazard

On WASM, `lean_closure_object` has a double cost:
1. Heap allocation of the closure object (`8 + 8 + 4*k` bytes) + RC traffic on captured variables.
2. Dispatch through `lean_apply_n` -> arity check -> WASM `call_indirect` (which performs a runtime function-table signature check and blocks LLVM/V8 inlining).

**Design Imperative**: Never allocate per-row closures for 1,000–10,000 list items (which is one of SolidJS's largest hidden costs on `create 10,000 rows`!). Instead, store row state in flat Struct-of-Arrays (SoA) tables and dispatch updates via **compile-time generated monomorphic functions** indexed by integer `TemplateId` / `SlotId` (defunctionalization).

### 2.5 Comparative Runtime Analysis for UI Workloads

| Workload Characteristic | JS / V8 Tracing GC (SolidJS) | Rust Arena / Ownership (Leptos / Dioxus) | Lean 4 `wasm32` Non-Atomic RC + FBIP + SoA |
| :--- | :--- | :--- | :--- |
| **Small short-lived state updates** (e.g., partial update every 10th row) | Fast V8 inline caches, but allocates short-lived closures/strings in young gen; dynamic dependency Set/link traversal | Zero-allocation in-place slot writes (`Copy` types in `Vec` arenas) | **Matches Rust** when using `UInt32Array`/`FloatArray` + `ST.Ref.take` + `@[specialize]` monomorphic updates; zero dynamic dependency tracking |
| **10k Row Create / Replace / Clear Churn** | Allocates 10k JS closures + 10k signal objects + 10k Owner disposal objects; triggers **V8 minor/major GC pauses** during clear/replace | Bulk `Vec` clear/truncate in `O(1)`–`O(n)` with zero GC pauses | **Deterministic immediate freeing** via small-object slab freelist + `Array` truncation; **zero GC pauses** if per-row closures are eliminated |
| **Keyed List Mutations (Swap / Remove / Sort)** | Pointer swaps in JS arrays + reactive `Owner` bookkeeping | `O(1)` index/handle swaps in flat `Vec` | `O(1)` in-place `Array.swapAt!` / `UInt32Array` swaps via `ST.Ref.take` (`lean_is_exclusive == true`) |
| **Reactive Graph Storage** | Heap-allocated JS objects (`{ value, observers, observerSlots, ... }`), megamorphic property lookups when signal types vary | Flat slotmap/arena (`Vec<Slot>`) with integer `NodeId` | Flat SoA arrays (`UInt32Array` + `ByteArray` dirty flags + typed value arrays); compile-time static graphs need **zero runtime graph nodes at all**! |
| **Tail Latency (p99 frame time)** | Spiky under GC pressure | Flat and predictable | **Flat and predictable** (no stop-the-world pauses; iterative `lean_dec_ref_cold` avoids stack overflow) |

---

## 3. WASM <-> JS/DOM Interop Architecture

### 3.1 Why Naive WASM -> JS DOM FFI Loses to SolidJS

Every individual call across the WASM -> JS boundary (as in naive `wasm-bindgen`/`web-sys`) pays:
1. **Call trampoline overhead**: Transitioning from WASM machine code into the V8/SpiderMonkey JS runtime (and preventing TurboFan from inlining DOM calls).
2. **Per-string `TextDecoder.decode()` overhead**: `TextDecoder.decode()` has a fixed setup/allocation overhead (~20–50 ns per call). For short UI strings (< 18–25 characters, like row IDs, CSS classes, or short labels), repeated `TextDecoder` calls alone can exceed the entire JS execution time of SolidJS.
3. **JS handle table / `externref` churn**: Passing individual `Node` references back and forth creates wrapper overhead and GC pressure in JS.

### 3.2 High-Performance Architecture: Batched Binary Command Buffer (Sledgehammer Pattern)

To match or beat SolidJS on DOM-heavy benchmarks (`js-framework-benchmark`), the framework must adopt and extend the architecture proven by **Sledgehammer / `sledgehammer_bindgen` / Dioxus**:

#### 1. Single-Flush Binary Command Buffer in Linear Memory
Instead of calling JS for each DOM mutation, Lean appends compact binary opcodes into a pre-allocated linear-memory buffer. At the end of a render/event turn, **one single WASM->JS call** (`flush_dom(opPtr, opLen, strPtr, strLen)`) hands JS direct typed-array views (`Uint32Array` / `Uint8Array`) into `wasm.memory.buffer`, and a tight JS switch loop executes all mutations synchronously in one pass.

#### 2. Packed `u32` Opcode Streams (4 Opcodes per Memory Load)
Reading individual bytes (`Uint8Array`) in a JS loop incurs repeated bounds checks and memory loads. Following Sledgehammer's key micro-optimization:
* Pack **4 one-byte opcodes into a single `u32`** in a dedicated `op_words` stream (`Uint32Array`), and store 32-bit operands (node IDs, string offsets/lengths, template IDs, integer values) in a parallel `args` stream (`Uint32Array`)!
* In JS, reading one `u32` gives 4 opcodes (`op & 0xFF`, `(op >>> 8) & 0xFF`, ...), keeping the decoder loop tightly pipelined and monomorphic in V8 TurboFan.

#### 3. Dense Integer DOM Node Handle Table (Synchronous WASM-Side ID Allocation)
* JS maintains a single flat dense array `const nodes = [rootEl];`.
* **Lean owns the `NodeId` allocator** (a simple monotonic `u32` counter + `UInt32Array` free-list). Lean assigns a `NodeId` *before* JS ever creates the DOM node — eliminating all WASM <- JS return round-trips!
* When cloning a template with $K$ dynamic slots (e.g., a table row with 3 dynamic elements: `<td>` id, `<a>` label, `<tr>` class), Lean reserves a **contiguous block `[baseId .. baseId + K]`** in one `O(1)` increment, and emits **one single opcode**: `CLONE_TMPL(tmplId, parentId, baseId)`.

#### 4. Precompiled `<template>` Cloning + JS-Side Slot Hydrators
SolidJS's biggest weapon on `create 1,000 / 10,000 rows` is `tmpl.cloneNode(true)` followed by inline `.firstChild`/`.nextSibling` navigation. Our Lean framework matches AND beats this by:
* Having Lean's compile-time UI elaborator emit a static template descriptor table (HTML string + compact walk-path bytecode or tiny generated JS hydrator function per template).
* On `CLONE_TMPL(tmplId, parentId, baseId)`, JS executes `const root = templates[tmplId].cloneNode(true)` and populates `nodes[baseId + 0] = root; nodes[baseId + 1] = root.firstChild; ...` in pure, monomorphic JS — **requiring only 1 opcode per entire row** instead of 10+ navigation opcodes!
* For bulk list creation (`create 1,000 rows`), a single **fused `BATCH_CREATE_ROWS` or `DocumentFragment` append** opcode lets JS clone and hydrate 1,000 rows inside one tight JS loop and attach them to `<tbody>` in one DOM insertion.

#### 5. Zero-Overhead String Strategy (4 Tiers)
To neutralize the UTF-8 (WASM) <-> UTF-16 (DOM) tax:
1. **Tier 0 — Static String Interning (Zero Runtime Cost)**: All tag names, attribute names, event names, CSS classes (e.g., `"danger"`, `"col-md-1"`), and static text literals are extracted at compile time into a JS `const STRINGS = [...]` table and referenced by `u16` index.
2. **Tier 1 — Raw Primitive Text Opcodes (Zero Encoding/Decoding)**: For `Int32`/`UInt32`/`Float64` text nodes (like row IDs or counters), emit `SET_TEXT_U32(nodeId, val)` directly as a `u32` argument. JS executes `nodes[id].data = "" + val` (or `val.toString()`), completely bypassing UTF-8 formatting in Lean AND `TextDecoder` in JS!
3. **Tier 2 — Concatenated Single-Decode String Buffer + Short-ASCII Fast Path**:
   * All dynamic UTF-8 strings mutated in a single frame are copied contiguously into one `str_buf` in linear memory.
   * For **very short ASCII strings** (`len <= 24`, high-bit clear), an inline JS loop (`String.fromCharCode`) avoids `TextDecoder` setup overhead.
   * For **batches of many dynamic strings** (e.g., 1,000 row labels), JS calls `TextDecoder.decode(u8.subarray(strStart, strEnd))` **once for the entire batch** (with a sentinel separator or known UTF-16 lengths when ASCII-flagged) and slices substrings via `.slice(off, off + len)` — amortizing `TextDecoder` invocation cost to **1 call per frame**!
   * Even better: if Lean tracks a 1-bit `isAscii` flag (trivially `s.utf8ByteSize == s.length` — **already stored in `lean_string_object` (`m_size - 1 == m_length`) in O(1)!**), JS knows byte offset == UTF-16 code unit offset without scanning!
4. **Tier 3 — Progressive Enhancement (`wasm:js-string` Builtins)**: Supported in Chrome 130+ and Firefox 134+ (Safari lagging in 2025–2026). Can be optionally used for opaque JS string handles held in JS-managed tables, while keeping the linear-memory command buffer as the fast cross-browser baseline.

> **Lean 4 `String` Superpower**: Because `lean_string_object` stores *both* `m_size` (UTF-8 byte length + 1) and `m_length` (Unicode scalar count), checking `is_ascii(s)` is an **`O(1)` integer comparison (`m_size - 1 == m_length`)** with zero scanning! That directly unlocks the batched `TextDecoder` + O(1) `.slice()` optimization in JS!

#### 6. Delegated Event Handling with Integer Expandos
* Attach **one delegated listener per event type** (`click`, `input`, `keydown`, etc.) on the root mount element.
* Bindings attach integer metadata directly as JS expando properties on the DOM element (`el.__h = handlerId; el.__k = rowKey;`) via a single opcode during template hydration — avoiding DOM `addEventListener` per row and avoiding string parsing of `data-*` attributes.
* On event dispatch, JS walks `e.target` upward looking for `el.__h !== undefined`, calls a single WASM export `dispatch_event(eventKind, handlerId, key, extraArg)`, and immediately flushes the resulting command buffer returned by WASM.

### 3.3 Zero-Copy Lean 4 Command Buffer Implementation (`@[extern]` C Shims)

Because Lean's `String` (`lean_string_object`) and `ByteArray` (`lean_sarray_object`) live directly in the same WASM linear memory, `@[extern]` C inline shims can write straight into a static linear-memory command arena with **zero Lean heap allocations per DOM operation**:

```c
// C shim linked directly into wasm32 module (zero allocation, zero RC overhead!)
static uint32_t g_op_words[4096];   // Packed 4x u8 opcodes per word
static uint32_t g_args[16384];      // Parallel u32 arguments
static uint8_t  g_str_buf[131072];  // Contiguous UTF-8 dynamic string arena
static uint32_t g_op_count, g_arg_pos, g_str_pos;

// Lean signature: @[extern "dom_emit_set_text"]
// opaque emitSetText (nodeId : UInt32) (s : @& String) : BaseIO Unit
// Note `@& String`: borrowed parameter -> ZERO inc/dec!
LEAN_EXPORT lean_obj_res dom_emit_set_text(uint32_t nodeId, b_lean_obj_arg s, lean_obj_arg w) {
    size_t byte_len = lean_string_size(s) - 1;       // excludes NUL
    size_t char_len = lean_string_len(s);
    uint32_t is_ascii = (byte_len == char_len) ? 1u : 0u;
    const char* ptr = lean_string_cstr(s);           // direct linear memory ptr!

    uint32_t str_off = g_str_pos;
    memcpy(g_str_buf + str_off, ptr, byte_len);      // single WASM memory.copy!
    g_str_pos += (uint32_t)byte_len;

    push_opcode(is_ascii ? OP_SET_TEXT_ASCII : OP_SET_TEXT_UTF8);
    g_args[g_arg_pos++] = nodeId;
    g_args[g_arg_pos++] = str_off;
    g_args[g_arg_pos++] = (uint32_t)byte_len;
    return lean_io_result_mk_ok(lean_box(0));
}
```

**Why this is extraordinarily fast**:
* `nodeId` arrives as an unboxed WASM `i32`.
* `s : @& String` is **borrowed** — zero reference counting!
* `lean_string_cstr(s)` requires zero conversion; `memcpy` compiles to WASM's bulk-memory `memory.copy` instruction.
* `is_ascii` is computed in `O(1)` from `lean_string_object` header fields.
* Returning `Unit` (`lean_box(0)`) allocates nothing (and in a dedicated `DomM` / `ST` monad with inline `IO.RealWorld` erasure, the world token `w` is completely erased by LCNF!).

---

## 4. Lean 4 Metaprogramming as a Zero-Runtime UI Compiler

### 4.1 Why Lean 4's Compiler Pipeline Outclasses SolidJS (Babel) and Svelte 5

SolidJS uses a Babel JS AST transform (`babel-preset-solid`) that sees only untyped syntax. Because Babel doesn't know whether an expression is static, which signals it reads, or what types flow through it, SolidJS must still construct **runtime reactive graphs** (dynamic subscriber arrays, `Computation` objects, `Owner` cleanup trees, and JS closures for every dynamic binding and every `<For>` row).

Lean 4's metaprogramming system (`declare_syntax_cat`, `syntax`, `macro`, `elab` in `TermElabM` / `MetaM`) runs **inside the full typechecker with access to typed core `Expr`s, local contexts, and compile-time evaluation**:

```
Declarative Lean UI Syntax (JSX/RSX-like DSL, proven by ProofWidgets4 & Verso)
        │
        ▼  [1. Custom `syntax` category & hygienic parser]
   Lean `Syntax` AST (with full LSP hover, autocomplete, type errors)
        │
        ▼  [2. `TermElabM` / `MetaM` UI Compiler Pass]
   ├── Static HTML Template Extractor ──► Constant `<template>` string + `TemplateId`
   ├── Static DOM Path Analyzer       ──► Precomputed `firstChild`/`nextSibling` slot offsets
   ├── Typed Dependency Analyzer      ──► Inspects elaborated `Expr` to find exact Signal/Field deps
   └── Code Specialization Emitter    ──► Monomorphic update fns + direct `@[extern]` op-buffer writes
        │
        ▼  [3. Lean 4 LCNF Optimizer (`@[specialize]`, `@[inline]`, borrow inference, RC/reuse)]
   Specialized C11 -> `clang -O3 -flto` -> `wasm-ld` -> `wasm-opt` -> `app.wasm`
```

### 4.2 What the `MetaM` UI Compiler Eliminates at Compile Time

1. **Static `<template>` Extraction & Slot Table Generation**:
   From a declarative template like:
   ```lean
   ui! {
     <tr class={if row.selected then "danger" else ""}>
       <td class="col-md-1">{row.id}</td>
       <td class="col-md-4"><a on:click={Select row.id}>{row.label}</a></td>
       <td class="col-md-1"><a on:click={Remove row.id}><span class="glyphicon glyphicon-remove" /></a></td>
     </tr>
   }
   ```
   The elaborator splits this at compile time into:
   * **Static HTML**: `"<tr><td class=\"col-md-1\"></td><td class=\"col-md-4\"><a></a></td><td class=\"col-md-1\"><a><span class=\"glyphicon glyphicon-remove\"></span></a></td></tr>"`
   * **Static Slot Walk Descriptor**: `[slot 0 = root (<tr>), slot 1 = child(0) (<td>), slot 2 = child(1).child(0) (<a>), slot 3 = child(2).child(0) (<a>)]`.
   * **Zero runtime virtual DOM nodes**, **zero runtime attribute parsing**, **zero runtime string concatenation**.

2. **Type-Directed Opcode Specialization**:
   Because `TermElabM` knows the exact Lean type of every `{expr}` splice:
   * `{row.id}` has type `UInt32` -> compiles directly to `dom_emit_set_text_u32(baseId + 1, row.id)` (skipping `Nat.repr` / `ToString` AND UTF-8 decoding!).
   * `{if row.selected then "danger" else ""}` is recognized as a boolean class toggle -> compiles to `dom_emit_toggle_class(baseId + 0, CLASS_DANGER_ID, row.selected)` (1 opcode, static class ID, zero string allocation!).
   * `{row.label}` has type `String` -> compiles to `dom_emit_set_text(baseId + 2, row.label)` (borrowed `@& String`, zero RC!).

3. **Static Dependency Graph Unrolling (Beating SolidJS's Runtime Reactivity Overhead)**:
   When a component's state schema is a Lean `structure` (or a fixed set of `Signal` fields), `MetaM` inspects the elaborated `Expr` of every dynamic slot and builds the **dependency adjacency map at compile time**:
   * Field `selectedId` changes -> compile-time compiler knows *only* `tr.class` depends on `selectedId` -> emits a direct, unrolled monomorphic function `onSelectedIdChanged(oldRow, newRow)` that directly calls `dom_emit_toggle_class` on the 2 affected rows!
   * **Result**: Zero runtime `observers` arrays, zero dynamic dependency tracking on reads, zero closure allocations per row, zero `Owner` trees for static subtrees. Dynamic reactivity (runtime subscriber sets) is only emitted where topology is genuinely dynamic (e.g., runtime-composed plugin components).

4. **Compile-Time Partial Evaluation & Constant Folding**:
   Static attributes, conditional branches on compile-time config, and pure sub-expressions are evaluated during elaboration (via `MetaM` reduction / `whnf` or compile-time staging), shrinking both code size and runtime work.

### 4.3 Compile-Time Guarantees Unique to Lean 4

Beyond raw speed, Lean 4's dependent type system enables correctness guarantees that neither JS/TS nor Rust frameworks offer:

| Guarantee | Mechanism in Lean 4 | Practical Impact |
| :--- | :--- | :--- |
| **Valid HTML Nesting & Typed Attributes** | Indexed element types (`Elem ContentModel`) + typeclass-checked attribute/event maps | Prevents invalid DOM trees (`<div>` inside `<tbody>`, duplicate IDs) and mismatched event handler payloads at compile time |
| **XSS Safety by Type** | Distinct `SafeText` vs `TrustedHtml` / `SafeUrl` types | Impossible to accidentally inject raw HTML via `{expr}` splices |
| **Static Subscription Lifetime / Leak Freedom** | Region/scope-indexed handles (`MountScope s`) or structured component ownership checked by the elaborator | Guarantees event handlers and dynamic subscriptions cannot outlive their DOM subtree — zero listener leaks |
| **Verified Glitch-Free Topological Ordering** | Compile-time DAG construction with `decide` / proof check of acyclicity and static topological rank assignment | Guarantees every derived computation runs **at most once** per state transaction with zero runtime cycle detection and zero inconsistent intermediate states (glitches) |
| **Formally Verified Keyed Reconciliation** | Prove once in Lean 4 that the keyed diff (e.g., two-pointer prefix/suffix + Longest Increasing Subsequence move minimization) transforms `oldKeys` into `newKeys` preserving DOM node identity | Eliminates an entire class of subtle keyed-list corruption bugs while compiling to fast unboxed `UInt32Array` loops |
| **Verified Command-Buffer Codec Framing** | Shared opcode schema in Lean generating *both* Lean/C encoder constants and the JS decoder switch table | Guarantees encoder/decoder opcode IDs and arities can never drift out of sync |

---

## 5. Concrete Constraints, Risks & Architectural Recommendations

### Hard Constraints & Engineering Risks
1. **Maintenance of Custom `libleanrt-web`**: Writing a pure-C11 subset of `libleanrt` decouples us from C++ exceptions/`libuv`/`GMP`, but tracks Lean 4's `lean.h` ABI across Lean compiler upgrades. *Mitigation*: Keep `libleanrt-web` strictly compliant with upstream `lean.h` structs (`lean_object`, `lean_ctor_object`, etc.) and automate ABI conformance tests against each Lean toolchain release.
2. **Transitive `Init` Code Bloat**: Accidental imports of `Std.Format`, `Repr`, or `IO.FS` can inflate `.wasm` by hundreds of KB. *Mitigation*: Implement Lake `.trace`-guided dead-code pruning (as in `lasm`), use `-ffunction-sections -fdata-sections` + `wasm-ld --gc-sections`, and enforce a CI bundle-size budget check.
3. **Accidental `UInt32` / `Float` Boxing on `wasm32`**: A single unspecialized polymorphic call or `Array UInt32` inside a 10k-row loop silently inserts `lean_alloc_ctor` heap allocations. *Mitigation*: Provide first-class unboxed `UInt32Array` / `Int32Array` / `BitVecArray`, mark all hot framework combinators `@[specialize]`/`@[inline]`, and add a CI IR/C-output audit checking that hot benchmarks emit zero `lean_box_uint32` calls.
4. **Heavy Dynamic String Updates Floor**: Even with batched `TextDecoder` and ASCII fast-paths, mutating 10,000 unique multi-word strings requires copying UTF-8 bytes and converting to JS UTF-16 strings inside the browser engine. *Mitigation*: Optimize for the common case with static string interning, `SET_TEXT_U32`/`F64` raw primitive opcodes, O(1) `is_ascii` checks from `lean_string_object`, and single-batch `TextDecoder` decoding + `.slice()`.

### Summary Architectural Blueprint for the Design Phase
1. **Compilation Target**: Lean 4 (LCNF -> C11) -> `clang --target=wasm32-unknown-unknown -O3 -flto` -> pure-C11 **`libleanrt-web`** (single-threaded non-atomic RC, small-object slab allocator, no C++ exceptions, no `libuv`, no `GMP`) -> `wasm-ld --gc-sections` -> `wasm-opt`.
2. **Memory & State Data Layout**: Struct-of-Arrays (SoA) using unboxed `UInt32Array` / `FloatArray` / `ByteArray` mutated in-place via `ST.Ref` (`lean_st_ref_take`/`set`), completely eliminating per-row heap closures and `wasm32` `UInt32` boxing.
3. **DOM Bridge**: Single-flush packed-`u32` binary command buffer written via `@[extern]` C shims with borrowed `@& String` zero-copy `memcpy`, synchronous WASM-allocated dense `NodeId` handles, compile-time `<template>` cloning + JS slot hydrators, 4-tier string fast-paths (interned / raw `i32` / short-ASCII / single-batch `TextDecoder`), and delegated root events with integer DOM expandos.
4. **Compiler Frontend**: Lean 4 `syntax`/`elab`/`MetaM` UI compiler that extracts static templates, generates the JS template/opcode tables from the single Lean source of truth, unrolls static reactive dependency graphs into monomorphic update functions, and statically verifies HTML safety and glitch-free topological update order.
