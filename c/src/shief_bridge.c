/*
 * Shief Generic WASM↔JS Wire Transport Bridge (ABI v1.1)
 *
 * Framework-agnostic 4-stream linear-memory transport (op bytes, u32 args,
 * f64 args, UTF-8 string bytes), growable ingress buffer, and thin WASM export
 * trampolines. All DOM opcodes live in pure Lean 4 (`Shief/Runtime/OpBuf.lean`).
 */
#include <lean/lean.h>

extern void * shief_walloc(size_t sz);
extern void   shief_wfree(void * ptr);

#define OP_WORDS_CAP      4096u
#define U32_INLINE_CAP    32768u
#define F64_INLINE_CAP    1024u
#define STR_INLINE_CAP    65536u
#define INGRESS_INIT_CAP  16384u

static uint32_t   g_op_words[OP_WORDS_CAP];
static uint32_t   g_u32_inline[U32_INLINE_CAP];
static uint32_t * g_u32_args    = g_u32_inline;
static uint32_t   g_u32_cap     = U32_INLINE_CAP;
static double     g_f64_inline[F64_INLINE_CAP];
static double *   g_f64_args    = g_f64_inline;
static uint32_t   g_f64_cap     = F64_INLINE_CAP;
static uint8_t    g_str_inline[STR_INLINE_CAP];
static uint8_t *  g_str_buf     = g_str_inline;
static uint32_t   g_str_cap     = STR_INLINE_CAP;
static uint8_t    g_ingress_inline[INGRESS_INIT_CAP];
static uint8_t *  g_ingress_buf = g_ingress_inline;
static uint32_t   g_ingress_cap = INGRESS_INIT_CAP;

static uint32_t   g_op_count    = 0;
static uint32_t   g_u32_pos     = 0;
static uint32_t   g_f64_pos     = 0;
static uint32_t   g_str_pos     = 0;
static uint32_t   g_str_flags   = 1; /* bit 0: allAscii */
static uint32_t   g_in_batch    = 0;

__attribute__((import_module("env"), import_name("shief_flush")))
extern void host_shief_flush(
    const uint32_t * opPtr,  uint32_t opWordLen,
    const uint32_t * u32Ptr, uint32_t u32Len,
    const double   * f64Ptr, uint32_t f64Len,
    const uint8_t  * strPtr, uint32_t strByteLen,
    uint32_t strFlags
);

static void wire_flush_raw(void) {
    if (g_op_count > 0) {
        uint32_t op_words  = (g_op_count + 3u) >> 2;
        uint32_t u32_len   = g_u32_pos;
        uint32_t f64_len   = g_f64_pos;
        uint32_t str_len   = g_str_pos;
        uint32_t str_flags = g_str_flags;
        g_op_count = g_u32_pos = g_f64_pos = g_str_pos = 0;
        g_str_flags = 1;
        host_shief_flush(g_op_words, op_words, g_u32_args, u32_len,
                         g_f64_args, f64_len, g_str_buf, str_len, str_flags);
    }
}

static void grow_u32(uint32_t needed) {
    uint32_t cap = g_u32_cap;
    while (cap < needed) cap *= 2u;
    uint32_t * next = (uint32_t*)shief_walloc((size_t)cap * sizeof(uint32_t));
    if (g_u32_pos > 0) __builtin_memcpy(next, g_u32_args, (size_t)g_u32_pos * sizeof(uint32_t));
    if (g_u32_args != g_u32_inline) shief_wfree(g_u32_args);
    g_u32_args = next; g_u32_cap = cap;
}

static void grow_f64(uint32_t needed) {
    uint32_t cap = g_f64_cap;
    while (cap < needed) cap *= 2u;
    double * next = (double*)shief_walloc((size_t)cap * sizeof(double));
    if (g_f64_pos > 0) __builtin_memcpy(next, g_f64_args, (size_t)g_f64_pos * sizeof(double));
    if (g_f64_args != g_f64_inline) shief_wfree(g_f64_args);
    g_f64_args = next; g_f64_cap = cap;
}

static void grow_str(uint32_t needed) {
    uint32_t cap = g_str_cap;
    while (cap < needed) cap *= 2u;
    uint8_t * next = (uint8_t*)shief_walloc((size_t)cap);
    if (g_str_pos > 0) __builtin_memcpy(next, g_str_buf, (size_t)g_str_pos);
    if (g_str_buf != g_str_inline) shief_wfree(g_str_buf);
    g_str_buf = next; g_str_cap = cap;
}

static inline void reserve_u32(uint32_t n) { if (LEAN_UNLIKELY(g_u32_pos + n > g_u32_cap)) grow_u32(g_u32_pos + n); }
static inline void reserve_f64(uint32_t n) { if (LEAN_UNLIKELY(g_f64_pos + n > g_f64_cap)) grow_f64(g_f64_pos + n); }

static inline uint32_t append_str(b_lean_obj_arg s, uint32_t * out_ascii, uint32_t * out_len) {
    uint32_t byte_len = (uint32_t)(lean_string_size(s) - 1u);
    uint32_t is_ascii = (byte_len == (uint32_t)lean_string_len(s)) ? 1u : 0u;
    *out_ascii = is_ascii; *out_len = byte_len;
    g_str_flags &= is_ascii;
    if (LEAN_UNLIKELY(g_str_pos + byte_len > g_str_cap)) grow_str(g_str_pos + byte_len);
    uint32_t off = g_str_pos;
    if (byte_len > 0) __builtin_memcpy(g_str_buf + off, lean_string_cstr(s), byte_len);
    g_str_pos = off + byte_len;
    return off;
}

/* Generic Wire Transport @[extern] Primitives */

LEAN_EXPORT lean_obj_res shief_wire_flush(void) { wire_flush_raw(); return lean_box(0); }

LEAN_EXPORT lean_obj_res shief_wire_reserve(uint32_t ops, uint32_t u32s, uint32_t f64s) {
    if (!g_in_batch && LEAN_UNLIKELY(((g_op_count + ops + 3u) >> 2) > OP_WORDS_CAP)) wire_flush_raw();
    if (u32s > 0) reserve_u32(u32s);
    if (f64s > 0) reserve_f64(f64s);
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res shief_wire_op(uint8_t op) {
    uint32_t idx = g_op_count++;
    uint32_t w = idx >> 2, sh = (idx & 3u) << 3;
    if (sh == 0) g_op_words[w] = (uint32_t)op; else g_op_words[w] |= ((uint32_t)op << sh);
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res shief_wire_u32(uint32_t v) { reserve_u32(1); g_u32_args[g_u32_pos++] = v; return lean_box(0); }
LEAN_EXPORT lean_obj_res shief_wire_f64(double v)   { reserve_f64(1); g_f64_args[g_f64_pos++] = v; return lean_box(0); }

LEAN_EXPORT uint8_t shief_str_is_ascii(b_lean_obj_arg s) {
    return (uint8_t)((lean_string_size(s) - 1u) == lean_string_len(s));
}

LEAN_EXPORT lean_obj_res shief_wire_str_bytes(b_lean_obj_arg s) {
    reserve_u32(2);
    uint32_t is_ascii = 0, byte_len = 0;
    uint32_t off = append_str(s, &is_ascii, &byte_len);
    g_u32_args[g_u32_pos++] = off;
    g_u32_args[g_u32_pos++] = byte_len;
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res shief_wire_str_tagged(b_lean_obj_arg s) {
    reserve_u32(2);
    uint32_t is_ascii = 0, byte_len = 0;
    uint32_t off = append_str(s, &is_ascii, &byte_len);
    g_u32_args[g_u32_pos++] = off;
    g_u32_args[g_u32_pos++] = (is_ascii << 31) | (byte_len & 0x7FFFFFFFu);
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res shief_wire_batch_begin(void) { g_in_batch = 1; return lean_box(0); }
LEAN_EXPORT lean_obj_res shief_wire_batch_end(void)   { g_in_batch = 0; return lean_box(0); }

LEAN_EXPORT lean_obj_res shief_ingress_read_str(uint32_t byteLen) {
    if (byteLen > g_ingress_cap) byteLen = g_ingress_cap;
    return lean_mk_string_from_bytes((const char*)g_ingress_buf, (size_t)byteLen);
}

/* Ingress Buffer & Thin WASM Export Trampolines */

__attribute__((export_name("shief_ingress_ptr")))
uint32_t shief_ingress_ptr(void) { return (uint32_t)(uintptr_t)g_ingress_buf; }

__attribute__((export_name("shief_ingress_cap")))
uint32_t shief_ingress_cap(void) { return g_ingress_cap; }

__attribute__((export_name("shief_ingress_ensure")))
uint32_t shief_ingress_ensure(uint32_t needed) {
    if (needed > g_ingress_cap) {
        uint32_t cap = g_ingress_cap;
        while (cap < needed) cap *= 2u;
        uint8_t * next = (uint8_t*)shief_walloc((size_t)cap);
        if (g_ingress_buf != g_ingress_inline) shief_wfree(g_ingress_buf);
        g_ingress_buf = next; g_ingress_cap = cap;
    }
    return (uint32_t)(uintptr_t)g_ingress_buf;
}

/* Compile-time-only module stubs (ZERO Lean/MetaM code enters WASM) */
extern lean_obj_res initialize_shief_Shief_Runtime_Types(uint8_t builtin);
extern lean_obj_res initialize_shief_Shief_Runtime_OpBuf(uint8_t builtin);
extern lean_obj_res initialize_shief_Shief_Collection(uint8_t builtin);

LEAN_EXPORT lean_obj_res initialize_shief_Shief_Compiler(uint8_t builtin) {
    lean_obj_res r = initialize_shief_Shief_Runtime_Types(builtin);
    if (lean_io_result_is_error(r)) return r; lean_dec_ref(r);
    r = initialize_shief_Shief_Runtime_OpBuf(builtin);
    if (lean_io_result_is_error(r)) return r; lean_dec_ref(r);
    return initialize_shief_Shief_Collection(builtin);
}
LEAN_EXPORT lean_obj_res initialize_shief_Shief_Compiler_Store(uint8_t b)        { (void)b; return lean_io_result_mk_ok(lean_box(0)); }
LEAN_EXPORT lean_obj_res initialize_shief_Shief_Compiler_ViewAst(uint8_t b)      { (void)b; return lean_io_result_mk_ok(lean_box(0)); }
LEAN_EXPORT lean_obj_res initialize_shief_Shief_Compiler_ManifestEmit(uint8_t b) { (void)b; return lean_io_result_mk_ok(lean_box(0)); }
LEAN_EXPORT lean_obj_res initialize_shief_Shief_Compiler_App(uint8_t b)          { (void)b; return lean_io_result_mk_ok(lean_box(0)); }
LEAN_EXPORT lean_obj_res initialize_shief_Shief_View(uint8_t b)                  { (void)b; return lean_io_result_mk_ok(lean_box(0)); }
LEAN_EXPORT lean_obj_res initialize_shief_Shief_Reactive(uint8_t b)              { (void)b; return lean_io_result_mk_ok(lean_box(0)); }

#ifndef SHIEF_APP_INIT
#define SHIEF_APP_INIT initialize_shief_Bench_Main
#endif
extern lean_obj_res SHIEF_APP_INIT(uint8_t builtin);
extern lean_obj_res shief_lean_init(uint32_t rootNodeId);
extern lean_obj_res shief_lean_dispatch_event(uint32_t tag, uint32_t slot, uint32_t payload);
extern lean_obj_res shief_lean_flush_tick(double nowMs);
extern lean_obj_res shief_lean_on_async_resolve(uint32_t reqId, uint32_t status, uint32_t len);

static bool g_shief_inited = false;

__attribute__((export_name("shief_init")))
void shief_init(uint32_t rootNodeId) {
    if (!g_shief_inited) { g_shief_inited = true; lean_dec(SHIEF_APP_INIT(1)); }
    lean_dec(shief_lean_init(rootNodeId));
}

__attribute__((export_name("shief_dispatch_event")))
void shief_dispatch_event(uint32_t tag, uint32_t slot, uint32_t payload) {
    lean_dec(shief_lean_dispatch_event(tag, slot, payload));
}

__attribute__((export_name("shief_flush_tick")))
void shief_flush_tick(double nowMs) { lean_dec(shief_lean_flush_tick(nowMs)); }

__attribute__((export_name("shief_on_async_resolve")))
void shief_on_async_resolve(uint32_t reqId, uint32_t status, uint32_t byteLen) {
    lean_dec(shief_lean_on_async_resolve(reqId, status, byteLen));
}
