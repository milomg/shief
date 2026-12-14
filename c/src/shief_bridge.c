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

/* Reads what reader `name` makes of the event being dispatched: the host writes its values into the ingress
 * buffer (tagged as `wVal` writes them) and returns how many. */
__attribute__((import_module("env"), import_name("shief_read")))
extern uint32_t host_shief_read(const uint8_t * name, uint32_t nameLen);

__attribute__((import_module("env"), import_name("shief_flush")))
extern void host_shief_flush(
    const uint32_t * opPtr,  uint32_t opWordLen,
    const uint32_t * u32Ptr, uint32_t u32Len,
    const double   * f64Ptr, const uint8_t * strPtr
);

static void hand_over_freed(void);

static void wire_flush_raw(void) {
    if (g_op_count > 0) {
        hand_over_freed();
        uint32_t op_words  = (g_op_count + 3u) >> 2;
        uint32_t u32_len   = g_u32_pos;
        g_op_count = g_u32_pos = g_f64_pos = g_str_pos = 0;
        host_shief_flush(g_op_words, op_words, g_u32_args, u32_len, g_f64_args, g_str_buf);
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
    if (LEAN_UNLIKELY(g_str_pos + byte_len > g_str_cap)) grow_str(g_str_pos + byte_len);
    uint32_t off = g_str_pos;
    shief_copy(g_str_buf + off, lean_string_cstr(s), byte_len);
    g_str_pos = off + byte_len;
    return off;
}

/* Handle 0 is the host root element */

static uint32_t g_node_top = 1;

/* Freed blocks of `count < FREE_BUCKETS` handles are reused by size; larger blocks go to an overflow list */
#define FREE_BUCKETS 64u
static uint32_t * g_fl_data[FREE_BUCKETS];
static uint32_t   g_fl_len[FREE_BUCKETS];
static uint32_t   g_fl_cap[FREE_BUCKETS];

typedef struct { uint32_t base; uint32_t count; } shief_big_block;
static shief_big_block * g_fl_big = NULL;
static uint32_t          g_fl_big_len = 0;
static uint32_t          g_fl_big_cap = 0;

LEAN_EXPORT uint32_t shief_nodes_alloc_reuse(uint32_t count) {
    if (count > 0 && count < FREE_BUCKETS && g_fl_len[count] > 0) return g_fl_data[count][--g_fl_len[count]];
    if (count >= FREE_BUCKETS) {
        for (uint32_t i = g_fl_big_len; i > 0; i--) {
            if (g_fl_big[i - 1u].count == count) {
                uint32_t base = g_fl_big[i - 1u].base;
                g_fl_big[i - 1u] = g_fl_big[--g_fl_big_len];
                return base;
            }
        }
    }
    uint32_t b = g_node_top;
    g_node_top += count;
    return b;
}

/* Blocks released since the last flush, (base, count) pairs. A flush hands them to the host after its ops'
 * arguments, and the host drops its references to them once the ops are applied; only then are they reused. */
static uint32_t * g_freed = NULL;
static uint32_t   g_freed_len = 0;
static uint32_t   g_freed_cap = 0;

LEAN_EXPORT lean_obj_res shief_nodes_release(uint32_t base, uint32_t count) {
    if (count == 0) return lean_box(0);
    if (g_freed_len + 2u > g_freed_cap) {
        uint32_t cap = g_freed_cap ? g_freed_cap * 2u : 256u;
        uint32_t * next = (uint32_t*)shief_walloc((size_t)cap * sizeof(uint32_t));
        if (g_freed_len > 0) __builtin_memcpy(next, g_freed, (size_t)g_freed_len * sizeof(uint32_t));
        if (g_freed) shief_wfree(g_freed);
        g_freed = next; g_freed_cap = cap;
    }
    g_freed[g_freed_len++] = base;
    g_freed[g_freed_len++] = count;
    return lean_box(0);
}

static void recycle(uint32_t base, uint32_t count) {
    if (base + count == g_node_top) { g_node_top = base; return; }
    if (count < FREE_BUCKETS) {
        if (g_fl_len[count] == g_fl_cap[count]) {
            uint32_t cap = g_fl_cap[count] ? g_fl_cap[count] * 2u : 16u;
            uint32_t * next = (uint32_t*)shief_walloc((size_t)cap * sizeof(uint32_t));
            if (g_fl_len[count] > 0) __builtin_memcpy(next, g_fl_data[count], (size_t)g_fl_len[count] * sizeof(uint32_t));
            if (g_fl_data[count]) shief_wfree(g_fl_data[count]);
            g_fl_data[count] = next; g_fl_cap[count] = cap;
        }
        g_fl_data[count][g_fl_len[count]++] = base;
    } else {
        if (g_fl_big_len == g_fl_big_cap) {
            uint32_t cap = g_fl_big_cap ? g_fl_big_cap * 2u : 16u;
            shief_big_block * next = (shief_big_block*)shief_walloc((size_t)cap * sizeof(shief_big_block));
            if (g_fl_big_len > 0) __builtin_memcpy(next, g_fl_big, (size_t)g_fl_big_len * sizeof(shief_big_block));
            if (g_fl_big) shief_wfree(g_fl_big);
            g_fl_big = next; g_fl_big_cap = cap;
        }
        g_fl_big[g_fl_big_len++] = (shief_big_block){ base, count };
    }
}

/* Appends the blocks released since the last flush to the ops' arguments, adjacent ones joined, and makes
 * them free for reuse. */
static void hand_over_freed(void) {
    if (g_freed_len == 0) return;
    reserve_u32(g_freed_len);
    uint32_t start = g_u32_pos;
    for (uint32_t i = 0; i < g_freed_len; i += 2u) {
        uint32_t base = g_freed[i], count = g_freed[i + 1u];
        uint32_t * last = g_u32_args + g_u32_pos - 2u;
        if (g_u32_pos > start && last[0] + last[1] == base) last[1] += count;
        else if (g_u32_pos > start && base + count == last[0]) { last[0] = base; last[1] += count; }
        else { g_u32_args[g_u32_pos++] = base; g_u32_args[g_u32_pos++] = count; }
        recycle(base, count);
    }
    g_freed_len = 0;
}

/* Route, written by the host before dispatch: [0] pair count, then (list tag, slot) pairs of the
 * enclosing list rows, outermost first. Handler tags are relative to the innermost instance. */
#define ROUTE_MAX 128u
static uint32_t g_route[1u + 2u * ROUTE_MAX];
static uint32_t g_route_cursor = 0;
static uint32_t g_handler_tag = 0;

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

LEAN_EXPORT lean_obj_res shief_wire_flush(void) { wire_flush_raw(); return lean_box(0); }

LEAN_EXPORT lean_obj_res shief_wire_reserve(uint32_t ops, uint32_t u32s, uint32_t f64s) {
    if (LEAN_UNLIKELY(((g_op_count + ops + 3u) >> 2) > OP_WORDS_CAP)) wire_flush_raw();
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

LEAN_EXPORT lean_obj_res shief_wire_str_tagged(b_lean_obj_arg s) {
    reserve_u32(2);
    uint32_t is_ascii = 0, byte_len = 0;
    uint32_t off = append_str(s, &is_ascii, &byte_len);
    g_u32_args[g_u32_pos++] = off;
    g_u32_args[g_u32_pos++] = (is_ascii << 31) | (byte_len & 0x7FFFFFFFu);
    return lean_box(0);
}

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

/* The event being dispatched: its token (`Ev`, a small `Nat`, so boxed for free), 0 while there is none. Tokens
 * count up, so a token kept from an earlier event does not match. */
static uint32_t g_ev_cur = 0;
static uint32_t g_ev_next = 0;

static inline uint32_t in_u32(uint32_t * pos) {
    uint32_t v = 0;
    if (LEAN_LIKELY(*pos + 4u <= g_ingress_cap)) __builtin_memcpy(&v, g_ingress_buf + *pos, 4);
    *pos += 4u;
    return v;
}

/* Ev.read: reader `name`'s values for the event `tok`, as `Array Arg` (str 0, num 1, null 2); none if `tok` is not
 * the event being dispatched. The host may move the ingress buffer while it writes, so it is found after the call. */
LEAN_EXPORT lean_obj_res shief_ev_read(b_lean_obj_arg tok, b_lean_obj_arg name) {
    if (g_ev_cur == 0 || tok != lean_box(g_ev_cur)) return lean_mk_empty_array();
    uint32_t n = host_shief_read((const uint8_t*)lean_string_cstr(name), (uint32_t)(lean_string_size(name) - 1u));
    lean_object * out = lean_alloc_array(n, n);
    uint32_t pos = 0;
    for (uint32_t i = 0; i < n; i++) {
        lean_object * a;
        switch (in_u32(&pos)) {
            case 0: {
                uint32_t len = in_u32(&pos), off = pos > g_ingress_cap ? g_ingress_cap : pos;
                if (len > g_ingress_cap - off) len = g_ingress_cap - off;
                pos = off + len;
                lean_object * s = lean_mk_string_from_bytes((const char*)g_ingress_buf + off, (size_t)len);
                a = lean_alloc_ctor(0, 1, 0);
                lean_ctor_set(a, 0, s);
                break;
            }
            case 5: {
                double v = 0.0;
                if (LEAN_LIKELY(pos + 8u <= g_ingress_cap)) __builtin_memcpy(&v, g_ingress_buf + pos, 8);
                pos += 8u;
                a = lean_alloc_ctor(1, 0, sizeof(double));
                lean_ctor_set_float(a, 0, v);
                break;
            }
            default: a = lean_box(2);
        }
        lean_array_set_core(out, i, a);
    }
    return out;
}

/* SHIEF_APP_INIT, the app module's initializer, is defined by ShiefTools/Build.lean */
extern lean_obj_res SHIEF_APP_INIT(uint8_t builtin);
extern lean_obj_res shief_lean_init(uint32_t rootNodeId);
extern lean_obj_res shief_lean_dispatch_event(lean_obj_arg ev, uint8_t more);

static bool g_shief_inited = false;

__attribute__((export_name("shief_init")))
void shief_init(uint32_t rootNodeId) {
    if (!g_shief_inited) { g_shief_inited = true; lean_dec(SHIEF_APP_INIT(1)); }
    lean_dec(shief_lean_init(rootNodeId));
}

/* An event for handler `tag` (a reply: a call's id with the top bit), on the route the host wrote; `more`: further
 * replies follow at once, so the ops wait for the last. */
__attribute__((export_name("shief_dispatch_event")))
void shief_dispatch_event(uint32_t tag, uint32_t more) {
    g_route_cursor = 0;
    g_handler_tag = tag;
    if (++g_ev_next > 0x3FFFFFFFu) g_ev_next = 1;
    g_ev_cur = g_ev_next;
    lean_dec(shief_lean_dispatch_event(lean_box(g_ev_cur), more != 0));
    g_ev_cur = 0;
}
