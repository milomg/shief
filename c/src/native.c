#include <lean/lean.h>
#include <stdlib.h>
#include <string.h>

void * shief_walloc(size_t sz) { return malloc(sz); }
void   shief_wfree(void * p) { free(p); }
static inline void shief_copy(void * d, const void * s, size_t n) { memcpy(d, s, n); }

static uint32_t g_flush_f64 = 0, g_flush_str = 0;
#define SHIEF_FLUSH_LENS(f64s, strBytes) (g_flush_f64 = (f64s), g_flush_str = (strBytes))
#define SHIEF_APP_INIT shief_native_app_init

#include "shief_bridge.c"

lean_obj_res shief_native_app_init(uint8_t builtin) { (void)builtin; return lean_box(0); }

LEAN_EXPORT uint8_t shief_ptr_eq(b_lean_obj_arg a, b_lean_obj_arg b) { return a == b; }

static lean_object * u32arr_copy(lean_object * a, size_t cap) {
    size_t sz = lean_sarray_size(a);
    lean_object * r = lean_alloc_sarray(sizeof(uint32_t), sz, cap);
    memcpy(lean_sarray_cptr(r), lean_sarray_cptr(a), sz * sizeof(uint32_t));
    lean_dec_ref(a);
    return r;
}

LEAN_EXPORT lean_obj_res shief_u32arr_mk_empty(uint32_t cap) {
    return lean_alloc_sarray(sizeof(uint32_t), 0, (size_t)cap);
}
LEAN_EXPORT uint32_t shief_u32arr_size(b_lean_obj_arg a) { return (uint32_t)lean_sarray_size(a); }
LEAN_EXPORT uint32_t shief_u32arr_uget(b_lean_obj_arg a, uint32_t i) { return ((uint32_t*)lean_sarray_cptr(a))[i]; }
LEAN_EXPORT lean_obj_res shief_u32arr_uset(lean_obj_arg a, uint32_t i, uint32_t v) {
    lean_object * r = lean_is_exclusive(a) ? a : u32arr_copy(a, lean_sarray_capacity(a));
    ((uint32_t*)lean_sarray_cptr(r))[i] = v;
    return r;
}
LEAN_EXPORT lean_obj_res shief_u32arr_push(lean_obj_arg a, uint32_t v) {
    size_t sz = lean_sarray_size(a), cap = lean_sarray_capacity(a);
    lean_object * r = (lean_is_exclusive(a) && sz < cap) ? a : u32arr_copy(a, sz >= cap ? (cap == 0 ? 16u : cap * 2u) : cap);
    ((uint32_t*)lean_sarray_cptr(r))[sz] = v;
    lean_to_sarray(r)->m_size = sz + 1;
    return r;
}

LEAN_EXPORT lean_obj_res shief_array_erase_range(lean_obj_arg a, uint32_t lo, uint32_t hi) {
    size_t sz = lean_array_size(a);
    if (hi > sz) hi = (uint32_t)sz;
    if (lo >= hi) return a;
    if (!lean_is_exclusive(a)) a = lean_copy_expand_array(a, false);
    lean_object ** p = lean_array_cptr(a);
    for (uint32_t i = lo; i < hi; i++) lean_dec(p[i]);
    memmove(p + lo, p + hi, (sz - hi) * sizeof(lean_object *));
    lean_to_array(a)->m_size = sz - (hi - lo);
    return a;
}


static uint8_t * g_cap = NULL;
static size_t    g_cap_len = 0, g_cap_size = 0;

static void cap_put(const void * src, size_t n) {
    if (g_cap_len + n > g_cap_size) {
        size_t size = g_cap_size ? g_cap_size : 65536u;
        while (size < g_cap_len + n) size *= 2u;
        g_cap = (uint8_t*)realloc(g_cap, size);
        g_cap_size = size;
    }
    if (n > 0) memcpy(g_cap + g_cap_len, src, n);
    g_cap_len += n;
}

void host_shief_flush(const uint32_t * opPtr, uint32_t opWords, const uint32_t * u32Ptr, uint32_t u32Len,
                      const double * f64Ptr, const uint8_t * strPtr) {
    uint32_t head[4] = { opWords, u32Len, g_flush_f64, g_flush_str };
    cap_put(head, sizeof head);
    cap_put(opPtr, (size_t)opWords * 4u);
    cap_put(u32Ptr, (size_t)u32Len * 4u);
    cap_put(f64Ptr, (size_t)g_flush_f64 * 8u);
    cap_put(strPtr, g_flush_str);
    static const uint8_t pad[8] = { 0 };
    cap_put(pad, (8u - (g_flush_str & 7u)) & 7u);
}

LEAN_EXPORT lean_obj_res shief_studio_take(void) {
    lean_object * r = lean_alloc_sarray(1, g_cap_len, g_cap_len);
    if (g_cap_len > 0) memcpy(lean_sarray_cptr(r), g_cap, g_cap_len);
    g_cap_len = 0;
    return r;
}


static uint8_t * g_reads = NULL;
static size_t    g_reads_len = 0;

LEAN_EXPORT lean_obj_res shief_studio_set_reads(b_lean_obj_arg blob) {
    size_t n = lean_sarray_size(blob);
    g_reads = (uint8_t*)realloc(g_reads, n ? n : 1u);
    if (n > 0) memcpy(g_reads, lean_sarray_cptr(blob), n);
    g_reads_len = n;
    return lean_box(0);
}

static uint32_t rd32(const uint8_t * p) { uint32_t v; memcpy(&v, p, 4); return v; }

uint32_t host_shief_read(const uint8_t * name, uint32_t nameLen) {
    size_t at = 0;
    while (at + 4u <= g_reads_len) {
        uint32_t len = rd32(g_reads + at);
        if (at + 4u + len + 8u > g_reads_len) break;
        const uint8_t * key = g_reads + at + 4u;
        uint32_t count = rd32(key + len), bytes = rd32(key + len + 4u);
        const uint8_t * data = key + len + 8u;
        if (data + bytes > g_reads + g_reads_len) break;
        if (len == nameLen && memcmp(key, name, len) == 0) {
            shief_ingress_ensure(bytes);
            memcpy(g_ingress_buf, data, bytes);
            return count;
        }
        at = (size_t)(data - g_reads) + bytes;
    }
    return 0;
}

LEAN_EXPORT lean_obj_res shief_studio_begin(b_lean_obj_arg route, uint32_t tag) {
    size_t words = lean_sarray_size(route) / 4u;
    if (words > 2u * ROUTE_MAX) words = 2u * ROUTE_MAX;
    g_route[0] = (uint32_t)(words / 2u);
    memcpy(g_route + 1, lean_sarray_cptr(route), words * 4u);
    g_route_cursor = 0;
    g_handler_tag = tag;
    if (++g_ev_next > 0x3FFFFFFFu) g_ev_next = 1;
    g_ev_cur = g_ev_next;
    return lean_box(g_ev_cur);
}

LEAN_EXPORT lean_obj_res shief_studio_end(void) { g_ev_cur = 0; return lean_box(0); }

void host_shief_js_drop(uint32_t id) { (void)id; }

uint32_t host_shief_js_op(uint32_t op, uint32_t target, uint32_t argc, const uint8_t * inPtr, uint32_t inCap) {
    (void)op; (void)target; (void)argc; (void)inPtr; (void)inCap;
    static const char msg[] = "JsRef is not available in the editor preview";
    uint32_t len = (uint32_t)(sizeof msg - 1u);
    shief_ingress_ensure(4u + len);
    memcpy(g_ingress_buf, &len, 4);
    memcpy(g_ingress_buf + 4, msg, len);
    return 1;
}
