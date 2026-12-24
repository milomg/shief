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
static uint32_t   g_patch_tid   = 0;
static uint32_t   g_patch_base  = 0;
static uint32_t   g_next_call   = 1u;

__attribute__((import_module("env"), import_name("shief_read")))
extern uint32_t host_shief_read(const uint8_t * name, uint32_t nameLen);

#define NUM_STR_CAP 32u
__attribute__((import_module("env"), import_name("shief_num_str")))
extern uint32_t host_shief_num_str(double v, char * out);

__attribute__((import_module("env"), import_name("shief_flush")))
extern void host_shief_flush(
    const uint32_t * opPtr,  uint32_t opWordLen,
    const uint32_t * u32Ptr, uint32_t u32Len,
    const double   * f64Ptr, const uint8_t * strPtr
);

__attribute__((import_module("env"), import_name("shief_js_drop")))
extern void host_shief_js_drop(uint32_t id);

__attribute__((import_module("env"), import_name("shief_js_op")))
extern uint32_t host_shief_js_op(
    uint32_t op, uint32_t target, uint32_t argc,
    const uint8_t * inPtr, uint32_t inCap
);

#ifndef SHIEF_FLUSH_LENS
#define SHIEF_FLUSH_LENS(f64s, strBytes)
#endif

static void wire_flush_raw(void) {
    if (g_op_count > 0 || g_u32_pos > 0) {
        uint32_t op_words  = (g_op_count + 3u) >> 2;
        uint32_t u32_len   = g_u32_pos;
        SHIEF_FLUSH_LENS(g_f64_pos, g_str_pos);
        g_op_count = g_u32_pos = g_f64_pos = g_str_pos = 0;
        host_shief_flush(g_op_words, op_words, g_u32_args, u32_len, g_f64_args, g_str_buf);
    }
}

static __attribute__((noinline)) void grow_buf(
    void ** ptr, uint32_t * cap, void * inline_buf,
    uint32_t used, uint32_t needed, uint32_t init_cap, size_t elem_sz
) {
    uint32_t c = *cap ? *cap : init_cap;
    while (c < needed) c *= 2u;
    void * next = shief_walloc((size_t)c * elem_sz);
    if (used > 0) __builtin_memcpy(next, *ptr, (size_t)used * elem_sz);
    if (*ptr && *ptr != inline_buf) shief_wfree(*ptr);
    *ptr = next;
    *cap = c;
}

static inline void reserve_u32(uint32_t n) {
    if (LEAN_UNLIKELY(g_u32_pos + n > g_u32_cap))
        grow_buf((void**)&g_u32_args, &g_u32_cap, g_u32_inline, g_u32_pos, g_u32_pos + n, U32_INLINE_CAP, sizeof(uint32_t));
}
static inline void reserve_f64(uint32_t n) {
    if (LEAN_UNLIKELY(g_f64_pos + n > g_f64_cap))
        grow_buf((void**)&g_f64_args, &g_f64_cap, g_f64_inline, g_f64_pos, g_f64_pos + n, F64_INLINE_CAP, sizeof(double));
}

static __attribute__((noinline)) void append_str_pair(b_lean_obj_arg s, uint32_t * dst) {
    uint32_t byte_len = (uint32_t)(lean_string_size(s) - 1u);
    uint32_t is_ascii = (byte_len == (uint32_t)lean_string_len(s)) ? 1u : 0u;
    if (LEAN_UNLIKELY(g_str_pos + byte_len > g_str_cap))
        grow_buf((void**)&g_str_buf, &g_str_cap, g_str_inline, g_str_pos, g_str_pos + byte_len, STR_INLINE_CAP, 1u);
    uint32_t off = g_str_pos;
    shief_copy(g_str_buf + off, lean_string_cstr(s), byte_len);
    g_str_pos = off + byte_len;
    dst[0] = off;
    dst[1] = (is_ascii << 31) | (byte_len & 0x7FFFFFFFu);
}

static uint32_t g_node_top = 1;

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

static uint32_t * g_freed = NULL;
static uint32_t   g_freed_len = 0;
static uint32_t   g_freed_cap = 0;

LEAN_EXPORT lean_obj_res shief_nodes_release(uint32_t base, uint32_t count) {
    if (count == 0) return lean_box(0);
    if (LEAN_UNLIKELY(g_freed_len + 2u > g_freed_cap))
        grow_buf((void**)&g_freed, &g_freed_cap, NULL, g_freed_len, g_freed_len + 2u, 256u, sizeof(uint32_t));
    g_freed[g_freed_len++] = base;
    g_freed[g_freed_len++] = count;
    return lean_box(0);
}

static void recycle(uint32_t base, uint32_t count) {
    if (base + count == g_node_top) { g_node_top = base; return; }
    if (count < FREE_BUCKETS) {
        if (LEAN_UNLIKELY(g_fl_len[count] == g_fl_cap[count]))
            grow_buf((void**)&g_fl_data[count], &g_fl_cap[count], NULL, g_fl_len[count], g_fl_len[count] + 1u, 16u, sizeof(uint32_t));
        g_fl_data[count][g_fl_len[count]++] = base;
    } else {
        if (LEAN_UNLIKELY(g_fl_big_len == g_fl_big_cap))
            grow_buf((void**)&g_fl_big, &g_fl_big_cap, NULL, g_fl_big_len, g_fl_big_len + 1u, 16u, sizeof(shief_big_block));
        g_fl_big[g_fl_big_len++] = (shief_big_block){ base, count };
    }
}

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

#define ROUTE_INLINE_CAP 256u
static uint32_t   g_route_inline[ROUTE_INLINE_CAP];
static uint32_t * g_route        = g_route_inline;
static uint32_t   g_route_cap    = ROUTE_INLINE_CAP;
static uint32_t g_route_cursor = 0;
static uint32_t g_handler_tag = 0;

LEAN_EXPORT uint32_t shief_route_next(void) {
    uint32_t c = g_route_cursor;
    if (c < g_route[0]) { g_route_cursor = c + 1u; return g_route[2u + 2u * c]; }
    return 0xFFFFFFFFu;
}

LEAN_EXPORT uint32_t shief_level_tag(void) {
    uint32_t c = g_route_cursor;
    if (c < g_route[0]) return g_route[1u + 2u * c];
    return g_handler_tag;
}

__attribute__((export_name("shief_route_ptr")))
uint32_t shief_route_ptr(uint32_t words) {
    if (LEAN_UNLIKELY(words > g_route_cap))
        grow_buf((void**)&g_route, &g_route_cap, g_route_inline, 0, words, ROUTE_INLINE_CAP, sizeof(uint32_t));
    return (uint32_t)(uintptr_t)g_route;
}

static inline void reserve_ops(uint32_t ops) {
    if (LEAN_UNLIKELY(((g_op_count + ops + 3u) >> 2) > OP_WORDS_CAP)) wire_flush_raw();
}

static inline void put_op(uint8_t op) {
    uint32_t idx = g_op_count++;
    uint32_t w = idx >> 2, sh = (idx & 3u) << 3;
    if (sh == 0) g_op_words[w] = (uint32_t)op; else g_op_words[w] |= ((uint32_t)op << sh);
}

static inline uint32_t * wire_begin(uint8_t op, uint32_t u32s) {
    reserve_ops(1);
    reserve_u32(u32s);
    put_op(op);
    uint32_t * p = g_u32_args + g_u32_pos;
    g_u32_pos += u32s;
    return p;
}

/* Freed ids go to the host only here: after a flush in the middle of an update, later ops may still name them. */
LEAN_EXPORT lean_obj_res shief_wire_flush(void) {
    if (g_op_count > 0 || g_freed_len > 0) {
        hand_over_freed();
        wire_flush_raw();
    }
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res shief_wire_reserve(uint32_t ops, uint32_t u32s, uint32_t f64s) {
    reserve_ops(ops);
    if (u32s > 0) reserve_u32(u32s);
    if (f64s > 0) reserve_f64(f64s);
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res shief_wire_op(uint8_t op) { put_op(op); return lean_box(0); }

LEAN_EXPORT lean_obj_res shief_wire_u32(uint32_t v) { reserve_u32(1); g_u32_args[g_u32_pos++] = v; return lean_box(0); }

LEAN_EXPORT lean_obj_res shief_wire_str_tagged(b_lean_obj_arg s) {
    reserve_u32(2);
    append_str_pair(s, g_u32_args + g_u32_pos);
    g_u32_pos += 2u;
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res shief_wire_mount(uint32_t tid, uint32_t base, uint32_t place, uint32_t slot, uint32_t tag) {
    uint32_t * p = wire_begin(2, 5);
    p[0] = tid; p[1] = base; p[2] = place; p[3] = slot; p[4] = tag;
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res shief_patch_target(uint32_t tid, uint32_t base) {
    g_patch_tid = tid;
    g_patch_base = base;
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res shief_wire_set(uint32_t bind) {
    uint32_t * p = wire_begin(5, 3);
    p[0] = g_patch_tid; p[1] = g_patch_base; p[2] = bind;
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res shief_wire_move(uint32_t node, uint32_t before) {
    uint32_t * p = wire_begin(4, 2);
    p[0] = node; p[1] = before;
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res shief_wire_detach(uint32_t base) {
    uint32_t * p = wire_begin(3, 1);
    p[0] = base;
    return lean_box(0);
}

LEAN_EXPORT uint32_t shief_wire_call(uint32_t base, uint32_t flags, b_lean_obj_arg fn, uint32_t argc) {
    uint32_t id = (flags == 1u) ? 0u : g_next_call++;
    uint32_t * p = wire_begin(9, 7);
    p[0] = id;
    p[1] = base;
    p[2] = flags;
    append_str_pair(fn, p + 3);
    p[5] = 6u;
    p[6] = argc;
    return id;
}

LEAN_EXPORT lean_obj_res shief_wire_cancel(uint32_t id) {
    uint32_t * p = wire_begin(10, 1);
    p[0] = id;
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res shief_wire_val_str(b_lean_obj_arg s) {
    reserve_u32(3);
    uint32_t * p = g_u32_args + g_u32_pos;
    p[0] = 0u;
    append_str_pair(s, p + 1);
    g_u32_pos += 3u;
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res shief_wire_val_u32(uint32_t v) {
    reserve_u32(2);
    uint32_t * p = g_u32_args + g_u32_pos;
    p[0] = 1u; p[1] = v;
    g_u32_pos += 2u;
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res shief_wire_val_f64(double v) {
    reserve_u32(1); reserve_f64(1);
    g_u32_args[g_u32_pos++] = 5u;
    g_f64_args[g_f64_pos++] = v;
    return lean_box(0);
}

__attribute__((export_name("shief_ingress_ptr")))
uint32_t shief_ingress_ptr(void) { return (uint32_t)(uintptr_t)g_ingress_buf; }

__attribute__((export_name("shief_ingress_cap")))
uint32_t shief_ingress_cap(void) { return g_ingress_cap; }

__attribute__((export_name("shief_ingress_ensure")))
uint32_t shief_ingress_ensure(uint32_t needed) {
    if (LEAN_UNLIKELY(needed > g_ingress_cap))
        grow_buf((void**)&g_ingress_buf, &g_ingress_cap, g_ingress_inline, g_ingress_cap, needed, INGRESS_INIT_CAP, 1u);
    return (uint32_t)(uintptr_t)g_ingress_buf;
}

static uint32_t g_ev_cur = 0;
static uint32_t g_ev_next = 0;

static inline uint32_t in_u32(uint32_t * pos) {
    uint32_t v = 0;
    if (LEAN_LIKELY(*pos + 4u <= g_ingress_cap)) __builtin_memcpy(&v, g_ingress_buf + *pos, 4);
    *pos += 4u;
    return v;
}

static lean_object * ex_read_str(uint32_t * pos) {
    uint32_t raw_len = in_u32(pos), is_ascii = raw_len >> 31, len = raw_len & 0x7FFFFFFFu;
    uint32_t off = *pos > g_ingress_cap ? g_ingress_cap : *pos;
    if (len > g_ingress_cap - off) len = g_ingress_cap - off;
    *pos = off + len;
    return is_ascii
        ? lean_mk_string_unchecked((const char*)g_ingress_buf + off, (size_t)len, (size_t)len)
        : lean_mk_string_from_bytes((const char*)g_ingress_buf + off, (size_t)len);
}

static inline uint32_t ev_begin_read(b_lean_obj_arg tok, b_lean_obj_arg name) {
    if (g_ev_cur == 0 || tok != lean_box(g_ev_cur)) return 0;
    return host_shief_read((const uint8_t*)lean_string_cstr(name), (uint32_t)(lean_string_size(name) - 1u));
}

LEAN_EXPORT lean_obj_res shief_ev_read_str(b_lean_obj_arg tok, b_lean_obj_arg name) {
    if (ev_begin_read(tok, name) == 0) return lean_mk_string_unchecked("", 0, 0);
    uint32_t pos = 0;
    if (in_u32(&pos) != 0) return lean_mk_string_unchecked("", 0, 0);
    return ex_read_str(&pos);
}

LEAN_EXPORT double shief_ev_read_num(b_lean_obj_arg tok, b_lean_obj_arg name) {
    if (ev_begin_read(tok, name) == 0) return 0.0;
    uint32_t pos = 0;
    if (in_u32(&pos) != 5) return 0.0;
    double v = 0.0;
    if (LEAN_LIKELY(pos + 8u <= g_ingress_cap)) __builtin_memcpy(&v, g_ingress_buf + pos, 8);
    return v;
}

LEAN_EXPORT lean_obj_res shief_ev_read(b_lean_obj_arg tok, b_lean_obj_arg name) {
    uint32_t n = ev_begin_read(tok, name);
    if (n == 0) return lean_mk_empty_array();
    lean_object * out = lean_alloc_array(n, n);
    uint32_t pos = 0;
    for (uint32_t i = 0; i < n; i++) {
        lean_object * a;
        switch (in_u32(&pos)) {
            case 0: {
                lean_object * s = ex_read_str(&pos);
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

LEAN_EXPORT lean_obj_res shief_float_repr(double v) {
    char buf[NUM_STR_CAP];
    uint32_t n = host_shief_num_str(v, buf);
    return lean_mk_string_unchecked(buf, n, n);
}

static lean_external_class * g_js_ref_class = NULL;

static void js_ref_finalize(void * data) {
    uint32_t id = (uint32_t)(uintptr_t)data;
    if (id != 0) host_shief_js_drop(id);
}

static void js_ref_foreach(void * data, b_lean_obj_arg f) {
    (void)data; (void)f;
}

static lean_object * mk_js_ref(uint32_t id) {
    if (LEAN_UNLIKELY(g_js_ref_class == NULL)) {
        g_js_ref_class = lean_register_external_class(js_ref_finalize, js_ref_foreach);
    }
    return lean_alloc_external(g_js_ref_class, (void*)(uintptr_t)id);
}

LEAN_EXPORT lean_obj_res shief_js_ref_null(lean_obj_arg unit) {
    (void)unit;
    return mk_js_ref(0);
}

LEAN_EXPORT uint32_t shief_js_ref_id(b_lean_obj_arg r) {
    return (uint32_t)(uintptr_t)lean_get_external_data(r);
}

static inline void ex_u32(uint32_t * pos, uint32_t v) {
    shief_ingress_ensure(*pos + 4u);
    __builtin_memcpy(g_ingress_buf + *pos, &v, 4);
    *pos += 4u;
}

static inline void ex_f64(uint32_t * pos, double v) {
    shief_ingress_ensure(*pos + 8u);
    __builtin_memcpy(g_ingress_buf + *pos, &v, 8);
    *pos += 8u;
}

static inline void ex_str(uint32_t * pos, b_lean_obj_arg s) {
    uint32_t len = (uint32_t)(lean_string_size(s) - 1u);
    shief_ingress_ensure(*pos + 4u + len);
    __builtin_memcpy(g_ingress_buf + *pos, &len, 4);
    *pos += 4u;
    if (len > 0) shief_copy(g_ingress_buf + *pos, lean_string_cstr(s), len);
    *pos += len;
}

static void ex_write_jsval(uint32_t * pos, b_lean_obj_arg v) {
    switch (lean_obj_tag(v)) {
        case 0: ex_u32(pos, 4u); break;
        case 1: ex_u32(pos, 8u); break;
        case 2: ex_u32(pos, lean_ctor_get_uint8(v, 0) ? 3u : 2u); break;
        case 3: ex_u32(pos, 5u); ex_f64(pos, lean_ctor_get_float(v, 0)); break;
        case 4: ex_u32(pos, 0u); ex_str(pos, lean_ctor_get(v, 0)); break;
        case 5: ex_u32(pos, 7u); ex_u32(pos, shief_js_ref_id(lean_ctor_get(v, 0))); break;
        default: ex_u32(pos, 8u); break;
    }
}

static lean_object * ex_read_jsval(uint32_t * pos) {
    uint32_t tag = in_u32(pos);
    switch (tag) {
        case 0: {
            lean_object * s = ex_read_str(pos);
            lean_object * v = lean_alloc_ctor(4, 1, 0);
            lean_ctor_set(v, 0, s);
            return v;
        }
        case 2: case 3: {
            lean_object * v = lean_alloc_ctor(2, 0, 1);
            lean_ctor_set_uint8(v, 0, tag == 3);
            return v;
        }
        case 4: return lean_box(0);
        case 5: {
            double d = 0.0;
            if (LEAN_LIKELY(*pos + 8u <= g_ingress_cap)) __builtin_memcpy(&d, g_ingress_buf + *pos, 8);
            *pos += 8u;
            lean_object * v = lean_alloc_ctor(3, 0, sizeof(double));
            lean_ctor_set_float(v, 0, d);
            return v;
        }
        case 7: {
            uint32_t id = in_u32(pos);
            lean_object * r = mk_js_ref(id);
            lean_object * v = lean_alloc_ctor(5, 1, 0);
            lean_ctor_set(v, 0, r);
            return v;
        }
        default: return lean_box(1);
    }
}

LEAN_EXPORT lean_obj_res shief_js_call_op(uint32_t op, uint32_t target, b_lean_obj_arg args) {
    uint32_t argc = (uint32_t)lean_array_size(args);
    uint32_t pos = 0;
    for (uint32_t i = 0; i < argc; i++) {
        ex_write_jsval(&pos, lean_array_get_core(args, i));
    }
    uint32_t status = host_shief_js_op(op, target, argc, g_ingress_buf, g_ingress_cap);
    pos = 0;
    if (LEAN_UNLIKELY(status != 0)) {
        lean_object * msg = ex_read_str(&pos);
        lean_object * err = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(err, 0, msg);
        return err;
    }
    lean_object * val = ex_read_jsval(&pos);
    lean_object * ok = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(ok, 0, val);
    return ok;
}

LEAN_EXPORT lean_obj_res shief_array_splice(lean_obj_arg rows, uint32_t a, uint32_t ol, lean_obj_arg mid, uint8_t rev) {
    size_t rsz = lean_array_size(rows);
    size_t msz = lean_array_size(mid);
    if (a > rsz) a = (uint32_t)rsz;
    size_t tail = (size_t)a + (size_t)ol;
    if (tail > rsz) tail = rsz;
    size_t rem = rsz - tail;
    size_t nsz = (size_t)a + msz + rem;
    lean_object ** mp = lean_array_cptr(mid);
    bool mid_excl = lean_is_exclusive(mid);
    if (lean_is_exclusive(rows) && nsz <= lean_array_capacity(rows)) {
        lean_object ** rp = lean_array_cptr(rows);
        for (size_t i = a; i < tail; i++) lean_dec(rp[i]);
        if (rem > 0 && a + msz != tail) __builtin_memmove(rp + a + msz, rp + tail, rem * sizeof(lean_object *));
        for (size_t i = 0; i < msz; i++) {
            lean_object * v = mp[rev ? (msz - 1u - i) : i];
            if (!mid_excl) lean_inc(v);
            rp[a + i] = v;
        }
        lean_to_array(rows)->m_size = nsz;
        if (mid_excl) lean_free_object(mid); else lean_dec_ref(mid);
        return rows;
    }
    lean_object * out = lean_alloc_array(nsz, nsz);
    lean_object ** op = lean_array_cptr(out);
    lean_object ** rp = lean_array_cptr(rows);
    bool rows_excl = lean_is_exclusive(rows);
    for (size_t i = 0; i < a; i++) {
        lean_object * v = rp[i];
        if (!rows_excl) lean_inc(v);
        op[i] = v;
    }
    if (rows_excl) {
        for (size_t i = a; i < tail; i++) lean_dec(rp[i]);
    }
    for (size_t i = 0; i < msz; i++) {
        lean_object * v = mp[rev ? (msz - 1u - i) : i];
        if (!mid_excl) lean_inc(v);
        op[a + i] = v;
    }
    for (size_t i = 0; i < rem; i++) {
        lean_object * v = rp[tail + i];
        if (!rows_excl) lean_inc(v);
        op[a + msz + i] = v;
    }
    if (rows_excl) lean_free_object(rows); else lean_dec_ref(rows);
    if (mid_excl) lean_free_object(mid); else lean_dec_ref(mid);
    return out;
}

LEAN_EXPORT lean_obj_res shief_u32arr_index(b_lean_obj_arg old) {
    uint32_t n = (uint32_t)lean_sarray_size(old);
    uint32_t cap = 8u;
    while (cap < 2u * n) cap <<= 1;
    uint32_t mask = cap - 1u;
    lean_object * tab_obj = lean_alloc_sarray(sizeof(uint32_t), cap, cap);
    uint32_t * tab = (uint32_t*)lean_sarray_cptr(tab_obj);
    __builtin_memset(tab, 0, (size_t)cap * sizeof(uint32_t));
    const uint32_t * op = (const uint32_t*)lean_sarray_cptr(old);
    for (uint32_t i = 0; i < n; i++) {
        uint32_t p = op[i] & mask;
        while (tab[p] != 0u) p = (p + 1u) & mask;
        tab[p] = i + 1u;
    }
    return tab_obj;
}

LEAN_EXPORT lean_obj_res shief_u32arr_taken(b_lean_obj_arg src, uint32_t ol) {
    uint32_t n = (uint32_t)lean_sarray_size(src);
    const uint32_t * sp = (const uint32_t*)lean_sarray_cptr(src);
    uint32_t any = 0u;
    for (uint32_t i = 0; i < n; i++) {
        if (sp[i] != 0xFFFFFFFFu) { any = 1u; break; }
    }
    if (!any) return lean_alloc_sarray(sizeof(uint32_t), 0, 0);
    lean_object * out_obj = lean_alloc_sarray(sizeof(uint32_t), ol, ol);
    uint32_t * out = (uint32_t*)lean_sarray_cptr(out_obj);
    __builtin_memset(out, 0, (size_t)ol * sizeof(uint32_t));
    for (uint32_t i = 0; i < n; i++) {
        uint32_t v = sp[i];
        if (v < ol) out[v] = 1u;
    }
    return out_obj;
}

LEAN_EXPORT lean_obj_res shief_u32arr_lis(b_lean_obj_arg src) {
    uint32_t n = (uint32_t)lean_sarray_size(src);
    const uint32_t * sp = (const uint32_t*)lean_sarray_cptr(src);
    lean_object * keep_obj = lean_alloc_sarray(sizeof(uint32_t), n, n);
    uint32_t * keep = (uint32_t*)lean_sarray_cptr(keep_obj);
    __builtin_memset(keep, 0, (size_t)n * sizeof(uint32_t));
    if (n == 0u) return keep_obj;
    uint32_t stack_buf[512];
    uint32_t * tmp = (2u * n <= 512u) ? stack_buf : (uint32_t*)shief_walloc((size_t)(2u * n) * sizeof(uint32_t));
    uint32_t * tails = tmp;
    uint32_t * prev = tmp + n;
    uint32_t tlen = 0u;
    for (uint32_t i = 0; i < n; i++) {
        uint32_t v = sp[i];
        if (v == 0xFFFFFFFFu) continue;
        uint32_t lo = 0u, hi = tlen;
        while (lo < hi) {
            uint32_t mid = (lo + hi) >> 1;
            if (sp[tails[mid]] < v) lo = mid + 1u; else hi = mid;
        }
        prev[i] = lo > 0u ? tails[lo - 1u] : 0xFFFFFFFFu;
        tails[lo] = i;
        if (lo == tlen) tlen++;
    }
    if (tlen > 0u) {
        for (uint32_t j = tails[tlen - 1u]; j != 0xFFFFFFFFu; j = prev[j]) keep[j] = 1u;
    }
    if (tmp != stack_buf) shief_wfree(tmp);
    return keep_obj;
}

extern lean_obj_res SHIEF_APP_INIT(uint8_t builtin);
extern lean_obj_res shief_lean_init(uint32_t rootNodeId);
extern lean_obj_res shief_lean_dispatch_event(lean_obj_arg ev, uint8_t more);

static bool g_shief_inited = false;

__attribute__((export_name("shief_init")))
void shief_init(uint32_t rootNodeId) {
    if (!g_shief_inited) { g_shief_inited = true; lean_dec(SHIEF_APP_INIT(1)); }
    lean_dec(shief_lean_init(rootNodeId));
}

__attribute__((export_name("shief_dispatch_event")))
void shief_dispatch_event(uint32_t tag, uint32_t more) {
    g_route_cursor = 0;
    g_handler_tag = tag;
    if (++g_ev_next > 0x3FFFFFFFu) g_ev_next = 1;
    g_ev_cur = g_ev_next;
    lean_dec(shief_lean_dispatch_event(lean_box(g_ev_cur), more != 0));
    g_ev_cur = 0;
}

