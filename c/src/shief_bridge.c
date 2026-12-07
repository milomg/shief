/*
 * Shief Generic WASM↔JS Wire Transport Bridge (ABI v1.3)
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

/* Global DOM handle allocator (index 0 is the host root element) */

static uint32_t g_node_top = 1;

/* Released blocks of `count < FREE_BUCKETS` handles are kept per size and reused by
 * `shief_nodes_alloc_reuse` (component instances); bulk row ranges always bump. */
#define FREE_BUCKETS 64u
static uint32_t * g_fl_data[FREE_BUCKETS];
static uint32_t   g_fl_len[FREE_BUCKETS];
static uint32_t   g_fl_cap[FREE_BUCKETS];

static void free_lists_purge_above(uint32_t top) {
    for (uint32_t c = 1; c < FREE_BUCKETS; c++) {
        uint32_t w = 0;
        for (uint32_t i = 0; i < g_fl_len[c]; i++) {
            uint32_t b = g_fl_data[c][i];
            if (b + c <= top) g_fl_data[c][w++] = b;
        }
        g_fl_len[c] = w;
    }
}

LEAN_EXPORT uint32_t shief_nodes_alloc(uint32_t count) { uint32_t b = g_node_top; g_node_top += count; return b; }
LEAN_EXPORT uint32_t shief_nodes_top(void) { return g_node_top; }
LEAN_EXPORT lean_obj_res shief_nodes_set_top(uint32_t top) {
    if (top < g_node_top) free_lists_purge_above(top);
    g_node_top = top;
    return lean_box(0);
}

LEAN_EXPORT uint32_t shief_nodes_alloc_reuse(uint32_t count) {
    if (count > 0 && count < FREE_BUCKETS && g_fl_len[count] > 0) return g_fl_data[count][--g_fl_len[count]];
    return shief_nodes_alloc(count);
}

LEAN_EXPORT lean_obj_res shief_nodes_release(uint32_t base, uint32_t count) {
    if (count == 0) return lean_box(0);
    if (base + count == g_node_top) { g_node_top = base; return lean_box(0); }
    if (count < FREE_BUCKETS) {
        if (g_fl_len[count] == g_fl_cap[count]) {
            uint32_t cap = g_fl_cap[count] ? g_fl_cap[count] * 2u : 16u;
            uint32_t * next = (uint32_t*)shief_walloc((size_t)cap * sizeof(uint32_t));
            if (g_fl_len[count] > 0) __builtin_memcpy(next, g_fl_data[count], (size_t)g_fl_len[count] * sizeof(uint32_t));
            if (g_fl_data[count]) shief_wfree(g_fl_data[count]);
            g_fl_data[count] = next; g_fl_cap[count] = cap;
        }
        g_fl_data[count][g_fl_len[count]++] = base;
    }
    return lean_box(0);
}

/* Dispatch input, written by the host right before `shief_dispatch_event`:
 *   - the payload, encoded by the manifest's generated encoder into the ingress buffer and
 *     read back with a cursor (`shief_in_*`; layout in `Shief/Runtime/Host.lean`);
 *   - the route: the `<For>` component instances enclosing the dispatching element,
 *     outermost first, as pairs (the list's tag in its owner's tag space, the slot):
 *     [0] pair count, [1 + 2k] tag, [2 + 2k] slot.
 * Handler tags are relative to the innermost list instance (or the root), so the tag an
 * instance sees at its level is the next pair's list tag, or the handler tag once the
 * route is used up (`shief_level_tag`). */
#define ROUTE_MAX 128u
static uint32_t g_route[1u + 2u * ROUTE_MAX];
static uint32_t g_route_cursor = 0;
static uint32_t g_handler_tag = 0;
static uint32_t g_in_pos = 0;

LEAN_EXPORT uint32_t shief_route_next(void) {
    uint32_t c = g_route_cursor;
    if (c < g_route[0] && c < ROUTE_MAX) { g_route_cursor = c + 1u; return g_route[2u + 2u * c]; }
    return 0xFFFFFFFFu;
}

LEAN_EXPORT uint32_t shief_level_tag(void) {
    uint32_t c = g_route_cursor;
    if (c < g_route[0] && c < ROUTE_MAX) return g_route[1u + 2u * c];
    return g_handler_tag;
}

__attribute__((export_name("shief_route_ptr")))
uint32_t shief_route_ptr(void) { return (uint32_t)(uintptr_t)g_route; }

LEAN_EXPORT lean_obj_res shief_in_reset(void) { g_in_pos = 0; return lean_box(0); }

LEAN_EXPORT uint32_t shief_in_u32(void) {
    uint32_t v = 0;
    if (LEAN_LIKELY(g_in_pos + 4u <= g_ingress_cap)) __builtin_memcpy(&v, g_ingress_buf + g_in_pos, 4);
    g_in_pos += 4u;
    return v;
}

LEAN_EXPORT double shief_in_f64(void) {
    double v = 0.0;
    if (LEAN_LIKELY(g_in_pos + 8u <= g_ingress_cap)) __builtin_memcpy(&v, g_ingress_buf + g_in_pos, 8);
    g_in_pos += 8u;
    return v;
}

LEAN_EXPORT lean_obj_res shief_in_str(void) {
    uint32_t len = shief_in_u32();
    uint32_t off = g_in_pos;
    if (off > g_ingress_cap) off = g_ingress_cap;
    if (len > g_ingress_cap - off) len = g_ingress_cap - off;
    g_in_pos = off + len;
    return lean_mk_string_from_bytes((const char*)g_ingress_buf + off, (size_t)len);
}

/* Handle ids (0 means none) */
static uint32_t g_fx_next_id = 0;
LEAN_EXPORT uint32_t shief_fx_next_id(void) { if (++g_fx_next_id == 0) g_fx_next_id = 1; return g_fx_next_id; }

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

/* `Shief.Runtime.firstLine` / `afterFirstLine`: the text before / after the first '\n'
 * (the whole string / "" when there is none). Init's String functions aren't linked. */
static size_t first_nl(b_lean_obj_arg s, size_t n) {
    const char * p = lean_string_cstr(s);
    for (size_t i = 0; i < n; i++) if (p[i] == '\n') return i;
    return n;
}
LEAN_EXPORT lean_obj_res shief_str_first_line(b_lean_obj_arg s) {
    size_t n = lean_string_size(s) - 1u;
    return lean_mk_string_from_bytes(lean_string_cstr(s), first_nl(s, n));
}
LEAN_EXPORT lean_obj_res shief_str_after_first_line(b_lean_obj_arg s) {
    size_t n = lean_string_size(s) - 1u, i = first_nl(s, n);
    return i >= n ? lean_mk_string_from_bytes("", 0) : lean_mk_string_from_bytes(lean_string_cstr(s) + i + 1, n - i - 1);
}

LEAN_EXPORT lean_obj_res shief_wire_batch_begin(void) { g_in_batch = 1; return lean_box(0); }
LEAN_EXPORT lean_obj_res shief_wire_batch_end(void)   { g_in_batch = 0; return lean_box(0); }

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
        __builtin_memcpy(next, g_ingress_buf, g_ingress_cap); /* keep what the host wrote so far */
        if (g_ingress_buf != g_ingress_inline) shief_wfree(g_ingress_buf);
        g_ingress_buf = next; g_ingress_cap = cap;
    }
    return (uint32_t)(uintptr_t)g_ingress_buf;
}

/* Compile-time-only module stubs are generated per app by `lake exe shief-wasm`. */

#ifndef SHIEF_APP_INIT
#define SHIEF_APP_INIT initialize_shief_Bench_Main
#endif
extern lean_obj_res SHIEF_APP_INIT(uint8_t builtin);
extern lean_obj_res shief_lean_init(uint32_t rootNodeId);
extern lean_obj_res shief_lean_dispatch_event(uint32_t tag);

static bool g_shief_inited = false;

__attribute__((export_name("shief_init")))
void shief_init(uint32_t rootNodeId) {
    if (!g_shief_inited) { g_shief_inited = true; lean_dec(SHIEF_APP_INIT(1)); }
    lean_dec(shief_lean_init(rootNodeId));
}

__attribute__((export_name("shief_dispatch_event")))
void shief_dispatch_event(uint32_t tag) {
    g_route_cursor = 0;
    g_handler_tag = tag;
    g_in_pos = 0;
    lean_dec(shief_lean_dispatch_event(tag));
}

