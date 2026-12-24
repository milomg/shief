#include <lean/lean.h>

__attribute__((import_module("env"), import_name("shief_panic")))
extern void host_shief_panic(const char * ptr, uint32_t len);

LEAN_EXPORT __attribute__((noinline)) void shief_copy(void * dst, const void * src, size_t n) {
    if (n > 64u) { __builtin_memcpy(dst, src, n); return; }
    unsigned char * d = (unsigned char *)dst;
    const unsigned char * s = (const unsigned char *)src;
    while (n >= 8u) { uint64_t x; __builtin_memcpy(&x, s, 8); __builtin_memcpy(d, &x, 8); d += 8; s += 8; n -= 8u; }
    while (n > 0u) { *d++ = *s++; n--; }
}

__attribute__((no_builtin("memcpy", "memset", "memmove")))
void * memcpy(void * dst, const void * src, size_t n) {
    uint8_t * d = (uint8_t*)dst;
    const uint8_t * s = (const uint8_t*)src;
    for (size_t i = 0; i < n; i++) d[i] = s[i];
    return dst;
}

__attribute__((no_builtin("memcpy", "memset", "memmove")))
void * memmove(void * dst, const void * src, size_t n) {
    uint8_t * d = (uint8_t*)dst;
    const uint8_t * s = (const uint8_t*)src;
    if (d < s) {
        for (size_t i = 0; i < n; i++) d[i] = s[i];
    } else if (d > s) {
        for (size_t i = n; i > 0; i--) d[i - 1] = s[i - 1];
    }
    return dst;
}

__attribute__((no_builtin("memcpy", "memset", "memmove")))
void * memset(void * dst, int c, size_t n) {
    uint8_t * d = (uint8_t*)dst;
    uint8_t v = (uint8_t)c;
    for (size_t i = 0; i < n; i++) d[i] = v;
    return dst;
}

int memcmp(const void * a, const void * b, size_t n) {
    const uint8_t * p = (const uint8_t*)a;
    const uint8_t * q = (const uint8_t*)b;
    for (size_t i = 0; i < n; i++) {
        if (p[i] != q[i]) return (int)p[i] - (int)q[i];
    }
    return 0;
}

size_t strlen(const char * s) {
    size_t n = 0;
    while (s[n] != 0) n++;
    return n;
}

static LEAN_NORETURN void panic_cstr(const char * msg) {
    host_shief_panic(msg, (uint32_t)strlen(msg));
    __builtin_trap();
}

LEAN_EXPORT void lean_set_exit_on_panic(bool flag) { (void)flag; }
LEAN_EXPORT void lean_set_panic_messages(bool flag) { (void)flag; }
LEAN_EXPORT void lean_panic(char const * msg, bool force_stderr) {
    (void)force_stderr;
    host_shief_panic(msg, (uint32_t)strlen(msg));
}
LEAN_EXPORT lean_object * lean_panic_fn(lean_object * default_val, lean_object * msg) {
    host_shief_panic(lean_string_cstr(msg), (uint32_t)(lean_string_size(msg) - 1));
    lean_dec_ref(msg);
    return default_val;
}
LEAN_EXPORT lean_object * lean_panic_fn_borrowed(b_lean_obj_arg default_val, lean_object * msg) {
    host_shief_panic(lean_string_cstr(msg), (uint32_t)(lean_string_size(msg) - 1));
    lean_dec_ref(msg);
    lean_inc(default_val);
    return default_val;
}
LEAN_EXPORT LEAN_NORETURN void lean_internal_panic(char const * msg) { panic_cstr(msg); }
LEAN_EXPORT LEAN_NORETURN void lean_internal_panic_out_of_memory(void) { panic_cstr("out of memory"); }
LEAN_EXPORT LEAN_NORETURN void lean_internal_panic_unreachable(void) { panic_cstr("unreachable"); }
LEAN_EXPORT LEAN_NORETURN void lean_internal_panic_rc_overflow(void) { panic_cstr("rc overflow"); }
LEAN_EXPORT LEAN_NORETURN void lean_internal_panic_overflow(void) { panic_cstr("size overflow"); }
LEAN_EXPORT void lean_initialize(void) {}
LEAN_EXPORT void lean_initialize_runtime_module(void) {}
LEAN_EXPORT void lean_inc_heartbeat(void) {}
LEAN_EXPORT void lean_io_mark_end_initialization(void) {}
LEAN_EXPORT void lean_io_result_show_error(b_lean_obj_arg r) { (void)r; panic_cstr("io error"); }

extern unsigned char __heap_base;

static uintptr_t g_heap_brk = 0;
static uintptr_t g_heap_end = 0;

static void heap_init(void) {
    if (LEAN_UNLIKELY(g_heap_brk == 0)) {
        g_heap_brk = ((uintptr_t)&__heap_base + 15u) & ~(uintptr_t)15u;
        g_heap_end = (uintptr_t)__builtin_wasm_memory_size(0) * 65536u;
    }
}

static void * heap_sbrk(size_t bytes) {
    heap_init();
    bytes = (bytes + 7u) & ~(size_t)7u;
    if (LEAN_UNLIKELY(g_heap_brk + bytes > g_heap_end)) {
        size_t deficit = (g_heap_brk + bytes) - g_heap_end;
        size_t pages = (deficit + 65535u) >> 16;
        if (pages < 4u) pages = 4u; /* grow at least 256 KB to amortize memory.grow */
        int prev = __builtin_wasm_memory_grow(0, pages);
        if (LEAN_UNLIKELY(prev < 0)) {
            lean_internal_panic_out_of_memory();
        }
        g_heap_end = ((uintptr_t)prev + pages) * 65536u;
    }
    void * res = (void*)g_heap_brk;
    g_heap_brk += bytes;
    return res;
}

#define NUM_SMALL_CLASSES 8u
static const uint16_t g_small_class_sz[NUM_SMALL_CLASSES] = {
    8, 16, 24, 32, 48, 64, 96, 128
};
static const uint8_t g_sz_to_small_class[129] = {
    0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 1, 1, 1, 1, 1, 1, 1,
    2, 2, 2, 2, 2, 2, 2, 2,
    3, 3, 3, 3, 3, 3, 3, 3,
    4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
    5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
    6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
    6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
    7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
    7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7
};

static void * g_slab_free[NUM_SMALL_CLASSES];

static void * slab_refill(unsigned cls) {
    uint32_t stride = g_small_class_sz[cls];
    uint32_t slab_bytes = 4096u;
    uint8_t * page = (uint8_t*)heap_sbrk(slab_bytes);
    uint32_t count = slab_bytes / stride;
    for (uint32_t i = 0; i + 1 < count; i++) {
        *(void**)(page + i * stride) = (void*)(page + (i + 1) * stride);
    }
    *(void**)(page + (count - 1) * stride) = NULL;
    g_slab_free[cls] = (count > 1) ? (void*)(page + stride) : NULL;
    return (void*)page;
}

typedef struct {
    uint32_t size; /* total block size including 8B header */
    uint32_t cls;  /* 0..17: segregated bin; 0xFF: huge block */
} BigHdr;

#define NUM_MED_BINS 18u
static const uint32_t g_med_bin_sz[NUM_MED_BINS] = {
    192, 256, 384, 512, 768, 1024, 1536, 2048, 3072,
    4096, 6144, 8192, 12288, 16384, 24576, 32768, 49152, 65536
};
static void * g_med_free[NUM_MED_BINS];

typedef struct HugeNode {
    struct HugeNode * next;
} HugeNode;

static BigHdr * g_huge_free = NULL;

static unsigned med_bin_for(size_t payload_sz) {
    for (unsigned i = 0; i < NUM_MED_BINS; i++) {
        if (payload_sz <= g_med_bin_sz[i]) return i;
    }
    return NUM_MED_BINS;
}

void * shief_walloc(size_t sz) {
    if (sz < 8u) sz = 8u;
    sz = (sz + 7u) & ~(size_t)7u;

    if (sz <= 65536u) {
        unsigned b = med_bin_for(sz);
        void * p = g_med_free[b];
        if (p) {
            g_med_free[b] = *(void**)p;
            return p;
        }
        uint32_t alloc_payload = g_med_bin_sz[b];
        BigHdr * h = (BigHdr*)heap_sbrk(sizeof(BigHdr) + alloc_payload);
        h->size = sizeof(BigHdr) + alloc_payload;
        h->cls = b;
        return (void*)(h + 1);
    }

    size_t total = sizeof(BigHdr) + sz;
    BigHdr ** prev = &g_huge_free;
    BigHdr * cur = g_huge_free;
    while (cur) {
        HugeNode * node = (HugeNode*)(cur + 1);
        if (cur->size >= total) {
            size_t rem = cur->size - total;
            if (rem >= 65536u + sizeof(BigHdr)) {
                BigHdr * tail = (BigHdr*)((uint8_t*)cur + total);
                tail->size = (uint32_t)rem;
                tail->cls = 0xFFu;
                ((HugeNode*)(tail + 1))->next = node->next;
                *prev = tail;
                cur->size = (uint32_t)total;
            } else {
                *prev = (BigHdr*)node->next;
            }
            cur->cls = 0xFFu;
            return (void*)(cur + 1);
        }
        prev = (BigHdr**)&node->next;
        cur = (BigHdr*)node->next;
    }

    BigHdr * h = (BigHdr*)heap_sbrk(total);
    h->size = (uint32_t)total;
    h->cls = 0xFFu;
    return (void*)(h + 1);
}

void shief_wfree(void * ptr) {
    if (!ptr) return;
    BigHdr * h = ((BigHdr*)ptr) - 1;
    if (h->cls < NUM_MED_BINS) {
        *(void**)ptr = g_med_free[h->cls];
        g_med_free[h->cls] = ptr;
        return;
    }
    BigHdr ** prev = &g_huge_free;
    BigHdr * cur = g_huge_free;
    BigHdr * prev_blk = NULL;
    while (cur && cur < h) {
        prev_blk = cur;
        prev = (BigHdr**)&((HugeNode*)(cur + 1))->next;
        cur = (BigHdr*)((HugeNode*)(cur + 1))->next;
    }
    ((HugeNode*)(h + 1))->next = (HugeNode*)cur;
    *prev = h;
    if (cur && (uint8_t*)h + h->size == (uint8_t*)cur) {
        h->size += cur->size;
        ((HugeNode*)(h + 1))->next = ((HugeNode*)(cur + 1))->next;
    }
    if (prev_blk && (uint8_t*)prev_blk + prev_blk->size == (uint8_t*)h) {
        prev_blk->size += h->size;
        ((HugeNode*)(prev_blk + 1))->next = ((HugeNode*)(h + 1))->next;
    }
}

_Static_assert(sizeof(void*) == 4, "Shief Web Runtime targets wasm32");
_Static_assert(sizeof(lean_object) == 8, "Upstream lean_object header must be 8 bytes");

LEAN_EXPORT LEAN_ATTR_MALLOC lean_object * lean_alloc_small_object_core(unsigned sz) {
    if (LEAN_LIKELY(sz <= 128u)) {
        unsigned cls = g_sz_to_small_class[sz];
        void * p = g_slab_free[cls];
        if (LEAN_LIKELY(p != NULL)) {
            g_slab_free[cls] = *(void**)p;
        } else {
            p = slab_refill(cls);
        }
        lean_object * o = (lean_object*)p;
        o->m_cs_sz = g_small_class_sz[cls];
        return o;
    }
    lean_object * o = (lean_object*)shief_walloc(sz);
    o->m_cs_sz = sz;
    return o;
}

void * mi_malloc(size_t sz) {
    return shief_walloc(sz);
}

void mi_free(void * ptr) {
    if (!ptr) return;
    lean_object * o = (lean_object*)ptr;
    unsigned sz = o->m_cs_sz;
    if (LEAN_LIKELY(sz != 0 && sz <= 128u)) {
        unsigned cls = g_sz_to_small_class[sz];
        *(void**)o = g_slab_free[cls];
        g_slab_free[cls] = (void*)o;
        return;
    }
    shief_wfree(ptr);
}

LEAN_EXPORT LEAN_ATTR_MALLOC lean_object * lean_alloc_object(size_t sz) {
    if (sz <= 128u) {
        return lean_alloc_small_object_core((unsigned)sz);
    }
    lean_object * o = (lean_object*)shief_walloc(sz);
    o->m_cs_sz = 0;
    return o;
}

LEAN_EXPORT void lean_free_object(lean_object * o) {
    mi_free((void*)o);
}

LEAN_EXPORT size_t lean_object_byte_size(lean_object * o) {
    if (o->m_cs_sz != 0) return o->m_cs_sz;
    switch (lean_ptr_tag(o)) {
        case LeanArray:       return lean_array_byte_size(o);
        case LeanScalarArray: return lean_sarray_byte_size(o);
        case LeanString:      return lean_string_byte_size(o);
        case LeanClosure:     return lean_closure_byte_size(o);
        default:              return sizeof(lean_object);
    }
}

LEAN_EXPORT size_t lean_object_data_byte_size(lean_object * o) {
    switch (lean_ptr_tag(o)) {
        case LeanArray:       return lean_array_data_byte_size(o);
        case LeanScalarArray: return lean_sarray_data_byte_size(o);
        case LeanString:      return lean_string_data_byte_size(o);
        case LeanClosure:     return lean_closure_data_byte_size(o);
        default:              return lean_object_byte_size(o);
    }
}

#define DEC_CHILD(child, wl) do { \
    lean_object * _c = (child); \
    if (!lean_is_scalar(_c) && _c != NULL) { \
        if (LEAN_LIKELY(_c->m_rc > 1)) { \
            _c->m_rc--; \
        } else if (_c->m_rc != 0) { \
            _c->m_rc = (int)(uintptr_t)(wl); \
            (wl) = _c; \
        } \
    } \
} while (0)

LEAN_EXPORT void lean_dec_ref_cold(lean_object * o) {
    lean_object * worklist = NULL;
    while (o != NULL) {
        uint8_t tag = o->m_tag;
        if (LEAN_LIKELY(tag <= LeanMaxCtorTag)) {
            unsigned n = o->m_other;
            lean_object ** objs = lean_ctor_obj_cptr(o);
            for (unsigned i = 0; i < n; i++) {
                DEC_CHILD(objs[i], worklist);
            }
            lean_free_small_object(o);
        } else if (tag == LeanString || tag == LeanScalarArray || tag == LeanMPZ) {
            lean_free_object(o);
        } else if (tag == LeanArray) {
            size_t sz = lean_array_size(o);
            lean_object ** data = lean_array_cptr(o);
            for (size_t i = 0; i < sz; i++) {
                DEC_CHILD(data[i], worklist);
            }
            lean_free_object(o);
        } else if (tag == LeanClosure) {
            unsigned n = lean_closure_num_fixed(o);
            lean_object ** objs = lean_closure_arg_cptr(o);
            for (unsigned i = 0; i < n; i++) {
                DEC_CHILD(objs[i], worklist);
            }
            lean_free_object(o);
        } else if (tag == LeanRef) {
            DEC_CHILD(lean_to_ref(o)->m_value, worklist);
            lean_free_small_object(o);
        } else if (tag == LeanThunk) {
            DEC_CHILD(lean_to_thunk(o)->m_value, worklist);
            DEC_CHILD(lean_to_thunk(o)->m_closure, worklist);
            lean_free_small_object(o);
        } else if (tag == LeanExternal) {
            lean_external_object * ext = lean_to_external(o);
            if (ext->m_class && ext->m_class->m_finalize) {
                ext->m_class->m_finalize(ext->m_data);
            }
            lean_free_small_object(o);
        } else {
            lean_free_object(o);
        }
        o = worklist;
        if (o != NULL) {
            worklist = (lean_object*)(uintptr_t)o->m_rc;
        }
    }
}

LEAN_EXPORT void lean_inc_ref_huge_n(lean_object * o, size_t n) {
    if (lean_is_st(o)) {
        if (n > (size_t)INT_MAX - (size_t)o->m_rc) {
            o->m_rc = LEAN_RC_STUCK_ST;
        } else {
            o->m_rc += (int)n;
        }
    }
}

LEAN_EXPORT void lean_mark_mt(lean_object * o) { (void)o; }

LEAN_EXPORT void lean_inc_ref_n(lean_object * o, size_t n) { if (o->m_rc != 0) o->m_rc += (int)n; }
LEAN_EXPORT void lean_inc_ref(lean_object * o) { if (o->m_rc != 0) o->m_rc++; }
LEAN_EXPORT void lean_dec_ref(lean_object * o) {
    if (LEAN_LIKELY(o->m_rc > 1)) o->m_rc--;
    else if (o->m_rc != 0) lean_dec_ref_cold(o);
}
LEAN_EXPORT void lean_inc_n(lean_object * o, size_t n) { if (!lean_is_scalar(o)) lean_inc_ref_n(o, n); }
LEAN_EXPORT void lean_inc(lean_object * o) { if (!lean_is_scalar(o)) lean_inc_ref(o); }
LEAN_EXPORT void lean_dec(lean_object * o) { if (!lean_is_scalar(o)) lean_dec_ref(o); }
LEAN_EXPORT void shief_dec2(lean_object * a, lean_object * b) { lean_dec(a); lean_dec(b); }
LEAN_EXPORT void shief_dec3(lean_object * a, lean_object * b, lean_object * c) { lean_dec(a); lean_dec(b); lean_dec(c); }
LEAN_EXPORT void shief_dec4(lean_object * a, lean_object * b, lean_object * c, lean_object * d) { lean_dec(a); lean_dec(b); lean_dec(c); lean_dec(d); }
LEAN_EXPORT void shief_dec5(lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e) { shief_dec4(a, b, c, d); lean_dec(e); }
LEAN_EXPORT void shief_dec6(lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e, lean_object * f) { shief_dec4(a, b, c, d); shief_dec2(e, f); }
LEAN_EXPORT void shief_dec_ref2(lean_object * a, lean_object * b) { lean_dec_ref(a); lean_dec_ref(b); }
LEAN_EXPORT void shief_dec_ref3(lean_object * a, lean_object * b, lean_object * c) { lean_dec_ref(a); lean_dec_ref(b); lean_dec_ref(c); }
LEAN_EXPORT void shief_dec_ref4(lean_object * a, lean_object * b, lean_object * c, lean_object * d) { lean_dec_ref(a); lean_dec_ref(b); lean_dec_ref(c); lean_dec_ref(d); }
LEAN_EXPORT void shief_inc2(lean_object * a, lean_object * b) { lean_inc(a); lean_inc(b); }
LEAN_EXPORT void shief_inc3(lean_object * a, lean_object * b, lean_object * c) { lean_inc(a); lean_inc(b); lean_inc(c); }
LEAN_EXPORT void shief_inc4(lean_object * a, lean_object * b, lean_object * c, lean_object * d) { lean_inc(a); lean_inc(b); lean_inc(c); lean_inc(d); }
LEAN_EXPORT void shief_inc5(lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e) { shief_inc4(a, b, c, d); lean_inc(e); }
LEAN_EXPORT void shief_inc6(lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e, lean_object * f) { shief_inc4(a, b, c, d); shief_inc2(e, f); }
LEAN_EXPORT void shief_inc_ref2(lean_object * a, lean_object * b) { lean_inc_ref(a); lean_inc_ref(b); }
LEAN_EXPORT void shief_inc_ref3(lean_object * a, lean_object * b, lean_object * c) { lean_inc_ref(a); lean_inc_ref(b); lean_inc_ref(c); }
LEAN_EXPORT void shief_inc_ref4(lean_object * a, lean_object * b, lean_object * c, lean_object * d) { lean_inc_ref(a); lean_inc_ref(b); lean_inc_ref(c); lean_inc_ref(d); }
LEAN_EXPORT void lean_del_object(lean_object * o) { if (!lean_is_scalar(o)) lean_free_object(o); }

LEAN_EXPORT lean_object * lean_alloc_ctor(unsigned tag, unsigned num_objs, unsigned scalar_sz) {
    unsigned sz = (unsigned)sizeof(lean_ctor_object) + num_objs * (unsigned)sizeof(void*) + scalar_sz;
    lean_object * o = lean_alloc_small_object_core(sz);
    o->m_rc = 1;
    o->m_other = (uint8_t)num_objs;
    o->m_tag = (uint8_t)tag;
    return o;
}
LEAN_EXPORT lean_object * shief_ctors1(unsigned tag, unsigned sc, lean_object * a) {
    lean_object * o = lean_alloc_ctor(tag, 1, sc); lean_ctor_set(o, 0, a); return o;
}
LEAN_EXPORT lean_object * shief_ctors2(unsigned tag, unsigned sc, lean_object * a, lean_object * b) {
    lean_object * o = lean_alloc_ctor(tag, 2, sc); lean_ctor_set(o, 0, a); lean_ctor_set(o, 1, b); return o;
}
LEAN_EXPORT lean_object * shief_ctors3(unsigned tag, unsigned sc, lean_object * a, lean_object * b, lean_object * c) {
    lean_object * o = lean_alloc_ctor(tag, 3, sc); lean_ctor_set(o, 0, a); lean_ctor_set(o, 1, b); lean_ctor_set(o, 2, c); return o;
}
LEAN_EXPORT lean_object * shief_ctors4(unsigned tag, unsigned sc, lean_object * a, lean_object * b, lean_object * c, lean_object * d) {
    lean_object * o = lean_alloc_ctor(tag, 4, sc); lean_ctor_set(o, 0, a); lean_ctor_set(o, 1, b); lean_ctor_set(o, 2, c); lean_ctor_set(o, 3, d); return o;
}
LEAN_EXPORT lean_object * shief_ctors5(unsigned tag, unsigned sc, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e) {
    lean_object * o = lean_alloc_ctor(tag, 5, sc); lean_ctor_set(o, 0, a); lean_ctor_set(o, 1, b); lean_ctor_set(o, 2, c); lean_ctor_set(o, 3, d); lean_ctor_set(o, 4, e); return o;
}
LEAN_EXPORT lean_object * shief_ctors6(unsigned tag, unsigned sc, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e, lean_object * f) {
    lean_object * o = lean_alloc_ctor(tag, 6, sc); lean_ctor_set(o, 0, a); lean_ctor_set(o, 1, b); lean_ctor_set(o, 2, c); lean_ctor_set(o, 3, d); lean_ctor_set(o, 4, e); lean_ctor_set(o, 5, f); return o;
}
LEAN_EXPORT lean_object * shief_ctor1(unsigned tag, lean_object * a) { return shief_ctors1(tag, 0, a); }
LEAN_EXPORT lean_object * shief_ctor2(unsigned tag, lean_object * a, lean_object * b) { return shief_ctors2(tag, 0, a, b); }
LEAN_EXPORT lean_object * shief_ctor3(unsigned tag, lean_object * a, lean_object * b, lean_object * c) { return shief_ctors3(tag, 0, a, b, c); }
LEAN_EXPORT lean_object * shief_ctor4(unsigned tag, lean_object * a, lean_object * b, lean_object * c, lean_object * d) { return shief_ctors4(tag, 0, a, b, c, d); }
LEAN_EXPORT lean_object * shief_ctor5(unsigned tag, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e) { return shief_ctors5(tag, 0, a, b, c, d, e); }
LEAN_EXPORT lean_object * shief_ctor6(unsigned tag, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e, lean_object * f) { return shief_ctors6(tag, 0, a, b, c, d, e, f); }
LEAN_EXPORT lean_object * shief_some(lean_object * a) { return shief_ctors1(1, 0, a); }
LEAN_EXPORT lean_object * shief_c1(lean_object * a) { return shief_ctors1(0, 0, a); }
LEAN_EXPORT lean_object * shief_c2(lean_object * a, lean_object * b) { return shief_ctors2(0, 0, a, b); }
LEAN_EXPORT lean_object * shief_c3(lean_object * a, lean_object * b, lean_object * c) { return shief_ctors3(0, 0, a, b, c); }
LEAN_EXPORT lean_object * shief_c4(lean_object * a, lean_object * b, lean_object * c, lean_object * d) { return shief_ctors4(0, 0, a, b, c, d); }
LEAN_EXPORT lean_object * shief_c5(lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e) { return shief_ctors5(0, 0, a, b, c, d, e); }
LEAN_EXPORT lean_object * shief_c6(lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e, lean_object * f) { return shief_ctors6(0, 0, a, b, c, d, e, f); }

LEAN_EXPORT lean_obj_res lean_alloc_closure(void * fun, unsigned arity, unsigned num_fixed) {
    size_t sz = sizeof(lean_closure_object) + sizeof(void*) * num_fixed;
    lean_closure_object * o = (lean_closure_object*)lean_alloc_object(sz);
    o->m_header.m_rc = 1;
    o->m_header.m_other = 0;
    o->m_header.m_tag = LeanClosure;
    o->m_fun = fun;
    o->m_arity = arity;
    o->m_num_fixed = num_fixed;
    return (lean_object*)o;
}
LEAN_EXPORT lean_obj_res shief_clos1(void * fun, unsigned ar, lean_object * a) {
    lean_obj_res o = lean_alloc_closure(fun, ar, 1); lean_closure_set(o, 0, a); return o;
}
LEAN_EXPORT lean_obj_res shief_clos2(void * fun, unsigned ar, lean_object * a, lean_object * b) {
    lean_obj_res o = lean_alloc_closure(fun, ar, 2); lean_closure_set(o, 0, a); lean_closure_set(o, 1, b); return o;
}
LEAN_EXPORT lean_obj_res shief_clos3(void * fun, unsigned ar, lean_object * a, lean_object * b, lean_object * c) {
    lean_obj_res o = lean_alloc_closure(fun, ar, 3); lean_closure_set(o, 0, a); lean_closure_set(o, 1, b); lean_closure_set(o, 2, c); return o;
}
LEAN_EXPORT lean_obj_res shief_clos4(void * fun, unsigned ar, lean_object * a, lean_object * b, lean_object * c, lean_object * d) {
    lean_obj_res o = lean_alloc_closure(fun, ar, 4); lean_closure_set(o, 0, a); lean_closure_set(o, 1, b); lean_closure_set(o, 2, c); lean_closure_set(o, 3, d); return o;
}
LEAN_EXPORT lean_obj_res shief_clos5(void * fun, unsigned ar, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e) {
    lean_obj_res o = lean_alloc_closure(fun, ar, 5); lean_closure_set(o, 0, a); lean_closure_set(o, 1, b); lean_closure_set(o, 2, c); lean_closure_set(o, 3, d); lean_closure_set(o, 4, e); return o;
}
LEAN_EXPORT lean_obj_res shief_clos6(void * fun, unsigned ar, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e, lean_object * f) {
    lean_obj_res o = lean_alloc_closure(fun, ar, 6); lean_closure_set(o, 0, a); lean_closure_set(o, 1, b); lean_closure_set(o, 2, c); lean_closure_set(o, 3, d); lean_closure_set(o, 4, e); lean_closure_set(o, 5, f); return o;
}
LEAN_EXPORT lean_obj_res shief_clos7(void * fun, unsigned ar, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e, lean_object * f, lean_object * g) {
    lean_obj_res o = lean_alloc_closure(fun, ar, 7); lean_closure_set(o, 0, a); lean_closure_set(o, 1, b); lean_closure_set(o, 2, c); lean_closure_set(o, 3, d); lean_closure_set(o, 4, e); lean_closure_set(o, 5, f); lean_closure_set(o, 6, g); return o;
}
LEAN_EXPORT lean_obj_res shief_clos8(void * fun, unsigned ar, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e, lean_object * f, lean_object * g, lean_object * h) {
    lean_obj_res o = lean_alloc_closure(fun, ar, 8); lean_closure_set(o, 0, a); lean_closure_set(o, 1, b); lean_closure_set(o, 2, c); lean_closure_set(o, 3, d); lean_closure_set(o, 4, e); lean_closure_set(o, 5, f); lean_closure_set(o, 6, g); lean_closure_set(o, 7, h); return o;
}
LEAN_EXPORT lean_obj_res shief_push2(lean_obj_arg a, lean_obj_arg x, lean_obj_arg y) {
    return lean_array_push(lean_array_push(a, x), y);
}
LEAN_EXPORT lean_obj_res shief_push3(lean_obj_arg a, lean_obj_arg x, lean_obj_arg y, lean_obj_arg z) {
    return lean_array_push(lean_array_push(lean_array_push(a, x), y), z);
}
LEAN_EXPORT lean_obj_res shief_push4(lean_obj_arg a, lean_obj_arg x, lean_obj_arg y, lean_obj_arg z, lean_obj_arg w) {
    return lean_array_push(lean_array_push(lean_array_push(lean_array_push(a, x), y), z), w);
}
LEAN_EXPORT void shief_set2(lean_object * o, unsigned off, lean_object * a, lean_object * b) {
    lean_object ** p = lean_ctor_obj_cptr(o) + off; p[0] = a; p[1] = b;
}
LEAN_EXPORT void shief_set3(lean_object * o, unsigned off, lean_object * a, lean_object * b, lean_object * c) {
    lean_object ** p = lean_ctor_obj_cptr(o) + off; p[0] = a; p[1] = b; p[2] = c;
}
LEAN_EXPORT void shief_set4(lean_object * o, unsigned off, lean_object * a, lean_object * b, lean_object * c, lean_object * d) {
    lean_object ** p = lean_ctor_obj_cptr(o) + off; p[0] = a; p[1] = b; p[2] = c; p[3] = d;
}
LEAN_EXPORT void shief_set5(lean_object * o, unsigned off, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e) {
    lean_object ** p = lean_ctor_obj_cptr(o) + off; p[0] = a; p[1] = b; p[2] = c; p[3] = d; p[4] = e;
}
LEAN_EXPORT void shief_set6(lean_object * o, unsigned off, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e, lean_object * f) {
    lean_object ** p = lean_ctor_obj_cptr(o) + off; p[0] = a; p[1] = b; p[2] = c; p[3] = d; p[4] = e; p[5] = f;
}
LEAN_EXPORT void shief_cset2(lean_object * o, unsigned off, lean_object * a, lean_object * b) {
    lean_object ** p = lean_closure_arg_cptr(o) + off; p[0] = a; p[1] = b;
}
LEAN_EXPORT void shief_cset3(lean_object * o, unsigned off, lean_object * a, lean_object * b, lean_object * c) {
    lean_object ** p = lean_closure_arg_cptr(o) + off; p[0] = a; p[1] = b; p[2] = c;
}
LEAN_EXPORT void shief_cset4(lean_object * o, unsigned off, lean_object * a, lean_object * b, lean_object * c, lean_object * d) {
    lean_object ** p = lean_closure_arg_cptr(o) + off; p[0] = a; p[1] = b; p[2] = c; p[3] = d;
}
LEAN_EXPORT void shief_cset5(lean_object * o, unsigned off, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e) {
    lean_object ** p = lean_closure_arg_cptr(o) + off; p[0] = a; p[1] = b; p[2] = c; p[3] = d; p[4] = e;
}
LEAN_EXPORT void shief_cset6(lean_object * o, unsigned off, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e, lean_object * f) {
    lean_object ** p = lean_closure_arg_cptr(o) + off; p[0] = a; p[1] = b; p[2] = c; p[3] = d; p[4] = e; p[5] = f;
}

typedef struct { uint64_t k; lean_object * v; } ShiefInternEnt;
static ShiefInternEnt * g_intern_tab = NULL;
static uint32_t g_intern_cap = 0, g_intern_len = 0;

static __attribute__((noinline)) lean_object ** shief_intern_slot(uint64_t key) {
    if (LEAN_UNLIKELY(g_intern_len * 2u >= g_intern_cap)) {
        uint32_t ncap = g_intern_cap ? g_intern_cap * 2u : 512u;
        ShiefInternEnt * nt = (ShiefInternEnt *)shief_walloc(ncap * sizeof(ShiefInternEnt));
        memset(nt, 0, ncap * sizeof(ShiefInternEnt));
        uint32_t nmask = ncap - 1u;
        for (uint32_t i = 0; i < g_intern_cap; i++) {
            uint64_t ek = g_intern_tab[i].k;
            if (ek) {
                uint32_t h = (uint32_t)((ek ^ (ek >> 32)) * 2654435761u) & nmask;
                while (nt[h].k) h = (h + 1u) & nmask;
                nt[h] = g_intern_tab[i];
            }
        }
        if (g_intern_tab) shief_wfree(g_intern_tab);
        g_intern_tab = nt;
        g_intern_cap = ncap;
    }
    uint32_t mask = g_intern_cap - 1u;
    uint32_t h = (uint32_t)((key ^ (key >> 32)) * 2654435761u) & mask;
    while (g_intern_tab[h].k) {
        if (g_intern_tab[h].k == key) return &g_intern_tab[h].v;
        h = (h + 1u) & mask;
    }
    g_intern_tab[h].k = key;
    g_intern_len++;
    return &g_intern_tab[h].v;
}

LEAN_EXPORT lean_object * shief_cstr(const char * s) {
    lean_object ** slot = shief_intern_slot((uint64_t)(uintptr_t)s);
    if (!*slot) { lean_object * o = lean_mk_string(s); o->m_rc = 0; *slot = o; }
    return *slot;
}

LEAN_EXPORT lean_object * shief_cclos(void * fun, unsigned ar) {
    lean_object ** slot = shief_intern_slot(((uint64_t)(ar + 1u) << 32) | (uint64_t)(uintptr_t)fun);
    if (!*slot) { lean_object * o = lean_alloc_closure(fun, ar, 0); o->m_rc = 0; *slot = o; }
    return *slot;
}
LEAN_EXPORT lean_object * shief_f1(void * fun) { return shief_cclos(fun, 1); }
LEAN_EXPORT lean_object * shief_f2(void * fun) { return shief_cclos(fun, 2); }
LEAN_EXPORT lean_object * shief_f3(void * fun) { return shief_cclos(fun, 3); }
LEAN_EXPORT lean_object * shief_f4(void * fun) { return shief_cclos(fun, 4); }

LEAN_EXPORT unsigned lean_obj_tag(lean_object * o) {
    return lean_is_scalar(o) ? (unsigned)lean_unbox(o) : (unsigned)lean_ptr_tag(o);
}

LEAN_EXPORT bool lean_is_exclusive(lean_object * o) {
    return o->m_rc == 1;
}

LEAN_EXPORT lean_obj_res lean_string_utf8_byte_size(b_lean_obj_arg s) {
    return lean_box(lean_string_size(s) - 1u);
}

LEAN_EXPORT lean_obj_res lean_array_get_size(b_lean_obj_arg a) {
    return lean_box(lean_array_size(a));
}

LEAN_EXPORT lean_obj_res lean_array_uget_borrowed(b_lean_obj_arg a, size_t i) {
    return lean_array_cptr(a)[i];
}

LEAN_EXPORT lean_obj_res lean_array_fget_borrowed(b_lean_obj_arg a, b_lean_obj_arg i) {
    return lean_array_cptr(a)[lean_unbox(i)];
}

LEAN_EXPORT lean_obj_res lean_string_utf8_next_fast(b_lean_obj_arg s, b_lean_obj_arg i) {
    size_t idx = lean_unbox(i);
    unsigned char c = (unsigned char)lean_string_cstr(s)[idx];
    if ((c & 0x80u) == 0u) return lean_box(idx + 1u);
    return lean_string_utf8_next_fast_cold(idx, c);
}

LEAN_EXPORT lean_object * shief_check_io(lean_object * res) {
    if (lean_io_result_is_error(res)) return res;
    lean_dec_ref(res);
    return NULL;
}

LEAN_EXPORT lean_object * shief_persist_val(lean_object * o) {
    lean_mark_persistent(o);
    return o;
}

LEAN_EXPORT lean_object * shief_box(size_t n) {
    return (lean_object*)((n << 1) | 1u);
}

static __attribute__((noinline)) lean_object * shief_persist(lean_object ** slot, lean_object * o) {
    o->m_rc = 0; *slot = o; return o;
}

LEAN_EXPORT lean_object * shief_mctor1(lean_object ** slot, unsigned tag, lean_object * a) {
    return *slot ? *slot : shief_persist(slot, shief_ctor1(tag, a));
}
LEAN_EXPORT lean_object * shief_mctor2(lean_object ** slot, unsigned tag, lean_object * a, lean_object * b) {
    return *slot ? *slot : shief_persist(slot, shief_ctor2(tag, a, b));
}
LEAN_EXPORT lean_object * shief_mctor3(lean_object ** slot, unsigned tag, lean_object * a, lean_object * b, lean_object * c) {
    return *slot ? *slot : shief_persist(slot, shief_ctor3(tag, a, b, c));
}
LEAN_EXPORT lean_object * shief_mctor4(lean_object ** slot, unsigned tag, lean_object * a, lean_object * b, lean_object * c, lean_object * d) {
    return *slot ? *slot : shief_persist(slot, shief_ctor4(tag, a, b, c, d));
}
LEAN_EXPORT lean_object * shief_msome(lean_object ** slot, lean_object * a) { return shief_mctor1(slot, 1, a); }
LEAN_EXPORT lean_object * shief_mc1(lean_object ** slot, lean_object * a) { return shief_mctor1(slot, 0, a); }
LEAN_EXPORT lean_object * shief_mc2(lean_object ** slot, lean_object * a, lean_object * b) { return shief_mctor2(slot, 0, a, b); }
LEAN_EXPORT lean_object * shief_mc3(lean_object ** slot, lean_object * a, lean_object * b, lean_object * c) { return shief_mctor3(slot, 0, a, b, c); }
LEAN_EXPORT lean_object * shief_mc4(lean_object ** slot, lean_object * a, lean_object * b, lean_object * c, lean_object * d) { return shief_mctor4(slot, 0, a, b, c, d); }
LEAN_EXPORT lean_object * shief_mclos1(lean_object ** slot, void * fn, unsigned ar, lean_object * a) {
    return *slot ? *slot : shief_persist(slot, shief_clos1(fn, ar, a));
}
LEAN_EXPORT lean_object * shief_mclos2(lean_object ** slot, void * fn, unsigned ar, lean_object * a, lean_object * b) {
    return *slot ? *slot : shief_persist(slot, shief_clos2(fn, ar, a, b));
}
LEAN_EXPORT lean_object * shief_mclos3(lean_object ** slot, void * fn, unsigned ar, lean_object * a, lean_object * b, lean_object * c) {
    return *slot ? *slot : shief_persist(slot, shief_clos3(fn, ar, a, b, c));
}
LEAN_EXPORT lean_object * shief_mclos4(lean_object ** slot, void * fn, unsigned ar, lean_object * a, lean_object * b, lean_object * c, lean_object * d) {
    return *slot ? *slot : shief_persist(slot, shief_clos4(fn, ar, a, b, c, d));
}
LEAN_EXPORT lean_object * shief_arr1(lean_object * a) {
    lean_object * o = lean_alloc_array(1, 1); lean_array_cptr(o)[0] = a; return o;
}
LEAN_EXPORT lean_object * shief_arr2(lean_object * a, lean_object * b) {
    lean_object * o = lean_alloc_array(2, 2); lean_object ** p = lean_array_cptr(o); p[0] = a; p[1] = b; return o;
}
LEAN_EXPORT lean_object * shief_arr3(lean_object * a, lean_object * b, lean_object * c) {
    lean_object * o = lean_alloc_array(3, 3); lean_object ** p = lean_array_cptr(o); p[0] = a; p[1] = b; p[2] = c; return o;
}
LEAN_EXPORT lean_object * shief_arr4(lean_object * a, lean_object * b, lean_object * c, lean_object * d) {
    lean_object * o = lean_alloc_array(4, 4); lean_object ** p = lean_array_cptr(o); p[0] = a; p[1] = b; p[2] = c; p[3] = d; return o;
}
LEAN_EXPORT lean_object * shief_marr1(lean_object ** slot, lean_object * a) {
    return *slot ? *slot : shief_persist(slot, shief_arr1(a));
}
LEAN_EXPORT lean_object * shief_marr2(lean_object ** slot, lean_object * a, lean_object * b) {
    return *slot ? *slot : shief_persist(slot, shief_arr2(a, b));
}
LEAN_EXPORT lean_object * shief_marr3(lean_object ** slot, lean_object * a, lean_object * b, lean_object * c) {
    return *slot ? *slot : shief_persist(slot, shief_arr3(a, b, c));
}
LEAN_EXPORT lean_object * shief_marr4(lean_object ** slot, lean_object * a, lean_object * b, lean_object * c, lean_object * d) {
    return *slot ? *slot : shief_persist(slot, shief_arr4(a, b, c, d));
}
static __attribute__((noinline)) lean_object * shief_set_s8(lean_object * o, unsigned off, uint32_t lo, uint32_t hi) {
    lean_ctor_set_uint32(o, off, lo);
    lean_ctor_set_uint32(o, off + 4u, hi);
    return o;
}
LEAN_EXPORT lean_object * shief_s8_1(unsigned tag, uint32_t lo, uint32_t hi, lean_object * a) {
    return shief_set_s8(shief_ctors1(tag, 8, a), sizeof(void*) * 1u, lo, hi);
}
LEAN_EXPORT lean_object * shief_s8_2(unsigned tag, uint32_t lo, uint32_t hi, lean_object * a, lean_object * b) {
    return shief_set_s8(shief_ctors2(tag, 8, a, b), sizeof(void*) * 2u, lo, hi);
}
LEAN_EXPORT lean_object * shief_s8_4(unsigned tag, uint32_t lo, uint32_t hi, lean_object * a, lean_object * b, lean_object * c, lean_object * d) {
    return shief_set_s8(shief_ctors4(tag, 8, a, b, c, d), sizeof(void*) * 4u, lo, hi);
}
LEAN_EXPORT lean_object * shief_s8_5(unsigned tag, uint32_t lo, uint32_t hi, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e) {
    return shief_set_s8(shief_ctors5(tag, 8, a, b, c, d, e), sizeof(void*) * 5u, lo, hi);
}
LEAN_EXPORT lean_object * shief_ms8_1(lean_object ** slot, unsigned tag, uint32_t lo, uint32_t hi, lean_object * a) {
    return *slot ? *slot : shief_persist(slot, shief_s8_1(tag, lo, hi, a));
}
LEAN_EXPORT lean_object * shief_ms8_2(lean_object ** slot, unsigned tag, uint32_t lo, uint32_t hi, lean_object * a, lean_object * b) {
    return *slot ? *slot : shief_persist(slot, shief_s8_2(tag, lo, hi, a, b));
}
LEAN_EXPORT lean_object * shief_ms8_4(lean_object ** slot, unsigned tag, uint32_t lo, uint32_t hi, lean_object * a, lean_object * b, lean_object * c, lean_object * d) {
    return *slot ? *slot : shief_persist(slot, shief_s8_4(tag, lo, hi, a, b, c, d));
}
LEAN_EXPORT lean_object * shief_ms8_5(lean_object ** slot, unsigned tag, uint32_t lo, uint32_t hi, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e) {
    return *slot ? *slot : shief_persist(slot, shief_s8_5(tag, lo, hi, a, b, c, d, e));
}

LEAN_EXPORT lean_obj_res lean_alloc_array(size_t size, size_t capacity) {
    size_t sz = sizeof(lean_array_object) + sizeof(void*) * capacity;
    lean_array_object * o = (lean_array_object*)lean_alloc_object(sz);
    o->m_header.m_rc = 1;
    o->m_header.m_other = 0;
    o->m_header.m_tag = LeanArray;
    o->m_size = size;
    o->m_capacity = capacity;
    return (lean_object*)o;
}

LEAN_EXPORT lean_object * lean_array_uget(b_lean_obj_arg a, size_t i) {
    lean_object * r = lean_array_cptr(a)[i];
    lean_inc(r);
    return r;
}

LEAN_EXPORT lean_object * lean_array_uset(lean_obj_arg a, size_t i, lean_obj_arg v) {
    lean_object * r = lean_ensure_exclusive_array(a);
    lean_object ** it = lean_array_cptr(r) + i;
    lean_dec(*it);
    *it = v;
    return r;
}

LEAN_EXPORT lean_obj_res lean_array_fget(b_lean_obj_arg a, b_lean_obj_arg i) {
    return lean_array_uget(a, lean_unbox(i));
}

LEAN_EXPORT lean_obj_res lean_array_fset(lean_obj_arg a, b_lean_obj_arg i, lean_obj_arg v) {
    return lean_array_uset(a, lean_unbox(i), v);
}

LEAN_EXPORT lean_object * lean_mk_empty_array_with_capacity(b_lean_obj_arg capacity) {
    if (!lean_is_scalar(capacity)) lean_internal_panic_out_of_memory();
    return lean_alloc_array(0, lean_unbox(capacity));
}

LEAN_EXPORT lean_object * lean_array_pop(lean_obj_arg a) {
    lean_object * r = lean_ensure_exclusive_array(a);
    size_t sz = lean_to_array(r)->m_size;
    if (sz == 0) return r;
    sz--;
    lean_object ** last = lean_array_cptr(r) + sz;
    lean_to_array(r)->m_size = sz;
    lean_dec(*last);
    return r;
}

LEAN_EXPORT lean_object * lean_array_swap(lean_obj_arg a, b_lean_obj_arg i, b_lean_obj_arg j) {
    if (!lean_is_scalar(i) || !lean_is_scalar(j)) return a;
    size_t ui = lean_unbox(i), uj = lean_unbox(j);
    if (ui >= lean_to_array(a)->m_size || uj >= lean_to_array(a)->m_size) return a;
    return lean_array_uswap(a, ui, uj);
}

LEAN_EXPORT uint8_t lean_string_dec_eq(b_lean_obj_arg s1, b_lean_obj_arg s2) {
    if (s1 == s2) return 1;
    size_t n = lean_string_size(s1);
    if (n != lean_string_size(s2)) return 0;
    return memcmp(lean_string_cstr(s1), lean_string_cstr(s2), n - 1u) == 0;
}

LEAN_EXPORT lean_obj_res lean_uint32_to_nat(uint32_t a) {
    return LEAN_LIKELY(a <= LEAN_MAX_SMALL_NAT) ? lean_box(a) : lean_big_usize_to_nat(a);
}

LEAN_EXPORT uint32_t lean_uint32_of_nat(b_lean_obj_arg a) {
    return LEAN_LIKELY(lean_is_scalar(a)) ? (uint32_t)lean_unbox(a) : lean_uint32_of_big_nat(a);
}

LEAN_EXPORT size_t lean_usize_of_nat(b_lean_obj_arg a) {
    return LEAN_LIKELY(lean_is_scalar(a)) ? lean_unbox(a) : lean_usize_of_big_nat(a);
}

LEAN_EXPORT lean_obj_res lean_nat_add(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(((uintptr_t)a1 & (uintptr_t)a2 & 1u) != 0)) {
        uintptr_t r = ((uintptr_t)a1 - 1u) + (uintptr_t)a2;
        if (LEAN_LIKELY(r >= (uintptr_t)a2)) return (lean_object*)r;
        return lean_big_usize_to_nat(lean_unbox(a1) + lean_unbox(a2));
    }
    return lean_nat_big_add(a1, a2);
}

LEAN_EXPORT lean_obj_res lean_nat_sub(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(((uintptr_t)a1 & (uintptr_t)a2 & 1u) != 0)) {
        return (uintptr_t)a1 <= (uintptr_t)a2 ? lean_box(0) : (lean_object*)(((uintptr_t)a1 - (uintptr_t)a2) | 1u);
    }
    return lean_nat_big_sub(a1, a2);
}

LEAN_EXPORT uint8_t lean_nat_dec_lt(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(((uintptr_t)a1 & (uintptr_t)a2 & 1u) != 0)) return (uintptr_t)a1 < (uintptr_t)a2;
    return lean_nat_big_lt(a1, a2);
}

LEAN_EXPORT uint8_t lean_nat_dec_le(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(((uintptr_t)a1 & (uintptr_t)a2 & 1u) != 0)) return (uintptr_t)a1 <= (uintptr_t)a2;
    return lean_nat_big_le(a1, a2);
}

LEAN_EXPORT uint8_t lean_nat_dec_eq(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    if (LEAN_LIKELY(((uintptr_t)a1 & (uintptr_t)a2 & 1u) != 0)) return a1 == a2;
    return lean_nat_big_eq(a1, a2);
}

LEAN_EXPORT lean_obj_res lean_box_uint32(uint32_t v) {
    lean_obj_res r = lean_alloc_ctor(0, 0, sizeof(uint32_t));
    lean_ctor_set_uint32(r, 0, v);
    return r;
}

LEAN_EXPORT lean_obj_res lean_box_uint64(uint64_t v) {
    lean_obj_res r = lean_alloc_ctor(0, 0, sizeof(uint64_t));
    lean_ctor_set_uint64(r, 0, v);
    return r;
}

LEAN_EXPORT lean_obj_res lean_box_usize(size_t v) {
    lean_obj_res r = lean_alloc_ctor(0, 0, sizeof(size_t));
    lean_ctor_set_usize(r, 0, v);
    return r;
}

LEAN_EXPORT lean_obj_res lean_box_float(double v) {
    lean_obj_res r = lean_alloc_ctor(0, 0, sizeof(double));
    lean_ctor_set_float(r, 0, v);
    return r;
}

LEAN_EXPORT void lean_mark_persistent(lean_object * o) {
    if (lean_is_scalar(o) || o == NULL || o->m_rc == 0) return;
    o->m_rc = 0;
    uint8_t tag = o->m_tag;
    if (tag <= LeanMaxCtorTag) {
        unsigned n = o->m_other;
        lean_object ** objs = lean_ctor_obj_cptr(o);
        for (unsigned i = 0; i < n; i++) lean_mark_persistent(objs[i]);
    } else if (tag == LeanArray) {
        size_t sz = lean_array_size(o);
        lean_object ** data = lean_array_cptr(o);
        for (size_t i = 0; i < sz; i++) lean_mark_persistent(data[i]);
    } else if (tag == LeanClosure) {
        unsigned n = lean_closure_num_fixed(o);
        lean_object ** objs = lean_closure_arg_cptr(o);
        for (unsigned i = 0; i < n; i++) lean_mark_persistent(objs[i]);
    } else if (tag == LeanThunk) {
        lean_mark_persistent(lean_to_thunk(o)->m_value);
        lean_mark_persistent(lean_to_thunk(o)->m_closure);
    }
}

typedef lean_object* (*lean_cfun1)(lean_object*);
typedef lean_object* (*lean_cfun2)(lean_object*, lean_object*);
typedef lean_object* (*lean_cfun3)(lean_object*, lean_object*, lean_object*);
typedef lean_object* (*lean_cfun4)(lean_object*, lean_object*, lean_object*, lean_object*);
typedef lean_object* (*lean_cfun5)(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
typedef lean_object* (*lean_cfun6)(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
typedef lean_object* (*lean_cfun7)(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
typedef lean_object* (*lean_cfun8)(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
typedef lean_object* (*lean_cfun9)(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
typedef lean_object* (*lean_cfun10)(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
typedef lean_object* (*lean_cfun11)(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
typedef lean_object* (*lean_cfun12)(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
typedef lean_object* (*lean_cfun13)(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
typedef lean_object* (*lean_cfun14)(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
typedef lean_object* (*lean_cfun15)(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
typedef lean_object* (*lean_cfun16)(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
typedef lean_object* (*lean_cfun_m)(lean_object**);

static lean_object * dispatch_exact(void * fn, unsigned arity, lean_object ** a) {
    switch (arity) {
        case 1:  return ((lean_cfun1)fn)(a[0]);
        case 2:  return ((lean_cfun2)fn)(a[0], a[1]);
        case 3:  return ((lean_cfun3)fn)(a[0], a[1], a[2]);
        case 4:  return ((lean_cfun4)fn)(a[0], a[1], a[2], a[3]);
        case 5:  return ((lean_cfun5)fn)(a[0], a[1], a[2], a[3], a[4]);
        case 6:  return ((lean_cfun6)fn)(a[0], a[1], a[2], a[3], a[4], a[5]);
        case 7:  return ((lean_cfun7)fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6]);
        case 8:  return ((lean_cfun8)fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]);
        case 9:  return ((lean_cfun9)fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8]);
        case 10: return ((lean_cfun10)fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9]);
        case 11: return ((lean_cfun11)fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10]);
        case 12: return ((lean_cfun12)fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11]);
        case 13: return ((lean_cfun13)fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12]);
        case 14: return ((lean_cfun14)fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12], a[13]);
        case 15: return ((lean_cfun15)fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12], a[13], a[14]);
        case 16: return ((lean_cfun16)fn)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12], a[13], a[14], a[15]);
        default: return ((lean_cfun_m)fn)(a);
    }
}

LEAN_EXPORT lean_object * lean_apply_n(lean_object * f, unsigned n, lean_object ** args) {
    while (n > 0) {
        lean_closure_object * c = lean_to_closure(f);
        unsigned arity = c->m_arity;
        unsigned fixed = c->m_num_fixed;
        unsigned need  = arity - fixed;
        if (n < need) {
            lean_object * r = lean_alloc_closure(c->m_fun, arity, fixed + n);
            lean_object ** dst = lean_closure_arg_cptr(r);
            if (lean_is_exclusive(f)) {
                for (unsigned i = 0; i < fixed; i++) dst[i] = c->m_objs[i];
                lean_free_object(f);
            } else {
                for (unsigned i = 0; i < fixed; i++) {
                    lean_object * v = c->m_objs[i];
                    lean_inc(v);
                    dst[i] = v;
                }
                lean_dec_ref(f);
            }
            for (unsigned i = 0; i < n; i++) dst[fixed + i] = args[i];
            return r;
        }
        lean_object * stack_buf[16];
        lean_object ** full = (arity <= 16u) ? stack_buf : (lean_object**)shief_walloc(arity * sizeof(lean_object*));
        void * fn = c->m_fun;
        int rc = f->m_rc;
        if (rc == 1) {
            for (unsigned i = 0; i < fixed; i++) full[i] = c->m_objs[i];
            lean_free_object(f);
        } else {
            for (unsigned i = 0; i < fixed; i++) {
                lean_object * v = c->m_objs[i];
                if (!lean_is_scalar(v) && v->m_rc != 0) v->m_rc++;
                full[i] = v;
            }
            if (rc != 0) f->m_rc = rc - 1;
        }
        for (unsigned i = 0; i < need; i++) full[fixed + i] = args[i];
        lean_object * res = dispatch_exact(fn, arity, full);
        if (full != stack_buf) shief_wfree(full);
        f = res;
        args += need;
        n -= need;
    }
    return f;
}

LEAN_EXPORT lean_object * lean_apply_m(lean_object * f, unsigned n, lean_object ** args) {
    return lean_apply_n(f, n, args);
}

static __attribute__((noinline)) void release_closure_1(lean_object * f, lean_object * v0) {
    int rc = f->m_rc;
    if (rc == 1) lean_free_object(f);
    else {
        if (!lean_is_scalar(v0) && v0->m_rc != 0) v0->m_rc++;
        if (rc != 0) f->m_rc = rc - 1;
    }
}

static __attribute__((noinline)) void release_closure_2(lean_object * f, lean_object * v0, lean_object * v1) {
    int rc = f->m_rc;
    if (rc == 1) lean_free_object(f);
    else {
        if (!lean_is_scalar(v0) && v0->m_rc != 0) v0->m_rc++;
        if (!lean_is_scalar(v1) && v1->m_rc != 0) v1->m_rc++;
        if (rc != 0) f->m_rc = rc - 1;
    }
}

LEAN_EXPORT lean_object* lean_apply_1(lean_object* f, lean_object* a1) {
    lean_closure_object * c = lean_to_closure(f);
    unsigned arity = c->m_arity, fixed = c->m_num_fixed;
    if (LEAN_LIKELY(arity == fixed + 1u)) {
        void * fn = c->m_fun;
        if (fixed == 0u) {
            if (f->m_rc != 0) lean_dec_ref(f);
            return ((lean_cfun1)fn)(a1);
        }
        if (fixed == 1u) {
            lean_object * v0 = c->m_objs[0];
            release_closure_1(f, v0);
            return ((lean_cfun2)fn)(v0, a1);
        }
        if (fixed == 2u) {
            lean_object * v0 = c->m_objs[0], * v1 = c->m_objs[1];
            release_closure_2(f, v0, v1);
            return ((lean_cfun3)fn)(v0, v1, a1);
        }
    }
    lean_object * args[1] = { a1 };
    return lean_apply_n(f, 1, args);
}
LEAN_EXPORT lean_object* lean_apply_2(lean_object* f, lean_object* a1, lean_object* a2) {
    lean_closure_object * c = lean_to_closure(f);
    unsigned arity = c->m_arity, fixed = c->m_num_fixed;
    if (LEAN_LIKELY(arity == fixed + 2u)) {
        void * fn = c->m_fun;
        if (fixed == 0u) {
            if (f->m_rc != 0) lean_dec_ref(f);
            return ((lean_cfun2)fn)(a1, a2);
        }
        if (fixed == 1u) {
            lean_object * v0 = c->m_objs[0];
            release_closure_1(f, v0);
            return ((lean_cfun3)fn)(v0, a1, a2);
        }
        if (fixed == 2u) {
            lean_object * v0 = c->m_objs[0], * v1 = c->m_objs[1];
            release_closure_2(f, v0, v1);
            return ((lean_cfun4)fn)(v0, v1, a1, a2);
        }
    }
    lean_object * args[2] = { a1, a2 };
    return lean_apply_n(f, 2, args);
}
LEAN_EXPORT lean_object* lean_apply_3(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3) {
    lean_object * args[3] = { a1, a2, a3 };
    return lean_apply_n(f, 3, args);
}
LEAN_EXPORT lean_object* lean_apply_4(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4) {
    lean_object * args[4] = { a1, a2, a3, a4 };
    return lean_apply_n(f, 4, args);
}
LEAN_EXPORT lean_object* lean_apply_5(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4, lean_object* a5) {
    lean_object * args[5] = { a1, a2, a3, a4, a5 };
    return lean_apply_n(f, 5, args);
}
LEAN_EXPORT lean_object* lean_apply_6(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4, lean_object* a5, lean_object* a6) {
    lean_object * args[6] = { a1, a2, a3, a4, a5, a6 };
    return lean_apply_n(f, 6, args);
}
LEAN_EXPORT lean_object* lean_apply_7(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4, lean_object* a5, lean_object* a6, lean_object* a7) {
    lean_object * args[7] = { a1, a2, a3, a4, a5, a6, a7 };
    return lean_apply_n(f, 7, args);
}
LEAN_EXPORT lean_object* lean_apply_8(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4, lean_object* a5, lean_object* a6, lean_object* a7, lean_object* a8) {
    lean_object * args[8] = { a1, a2, a3, a4, a5, a6, a7, a8 };
    return lean_apply_n(f, 8, args);
}
LEAN_EXPORT lean_object* lean_apply_9(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4, lean_object* a5, lean_object* a6, lean_object* a7, lean_object* a8, lean_object* a9) {
    lean_object * args[9] = { a1, a2, a3, a4, a5, a6, a7, a8, a9 };
    return lean_apply_n(f, 9, args);
}
LEAN_EXPORT lean_object* lean_apply_10(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4, lean_object* a5, lean_object* a6, lean_object* a7, lean_object* a8, lean_object* a9, lean_object* a10) {
    lean_object * args[10] = { a1, a2, a3, a4, a5, a6, a7, a8, a9, a10 };
    return lean_apply_n(f, 10, args);
}
LEAN_EXPORT lean_object* lean_apply_11(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4, lean_object* a5, lean_object* a6, lean_object* a7, lean_object* a8, lean_object* a9, lean_object* a10, lean_object* a11) {
    lean_object * args[11] = { a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11 };
    return lean_apply_n(f, 11, args);
}
LEAN_EXPORT lean_object* lean_apply_12(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4, lean_object* a5, lean_object* a6, lean_object* a7, lean_object* a8, lean_object* a9, lean_object* a10, lean_object* a11, lean_object* a12) {
    lean_object * args[12] = { a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12 };
    return lean_apply_n(f, 12, args);
}
LEAN_EXPORT lean_object* lean_apply_13(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4, lean_object* a5, lean_object* a6, lean_object* a7, lean_object* a8, lean_object* a9, lean_object* a10, lean_object* a11, lean_object* a12, lean_object* a13) {
    lean_object * args[13] = { a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13 };
    return lean_apply_n(f, 13, args);
}
LEAN_EXPORT lean_object* lean_apply_14(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4, lean_object* a5, lean_object* a6, lean_object* a7, lean_object* a8, lean_object* a9, lean_object* a10, lean_object* a11, lean_object* a12, lean_object* a13, lean_object* a14) {
    lean_object * args[14] = { a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14 };
    return lean_apply_n(f, 14, args);
}
LEAN_EXPORT lean_object* lean_apply_15(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4, lean_object* a5, lean_object* a6, lean_object* a7, lean_object* a8, lean_object* a9, lean_object* a10, lean_object* a11, lean_object* a12, lean_object* a13, lean_object* a14, lean_object* a15) {
    lean_object * args[15] = { a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15 };
    return lean_apply_n(f, 15, args);
}
LEAN_EXPORT lean_object* lean_apply_16(lean_object* f, lean_object* a1, lean_object* a2, lean_object* a3, lean_object* a4, lean_object* a5, lean_object* a6, lean_object* a7, lean_object* a8, lean_object* a9, lean_object* a10, lean_object* a11, lean_object* a12, lean_object* a13, lean_object* a14, lean_object* a15, lean_object* a16) {
    lean_object * args[16] = { a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16 };
    return lean_apply_n(f, 16, args);
}

LEAN_EXPORT lean_obj_res lean_copy_expand_array(lean_obj_arg a, bool expand) {
    size_t sz  = lean_array_size(a);
    size_t cap = lean_array_capacity(a);
    size_t new_cap = expand ? (cap == 0 ? 4u : cap * 2u) : cap;
    if (new_cap < sz) new_cap = sz;
    lean_object * r = lean_alloc_array(sz, new_cap);
    lean_object ** src = lean_array_cptr(a);
    lean_object ** dst = lean_array_cptr(r);
    if (lean_is_exclusive(a)) {
        if (sz > 0) __builtin_memcpy(dst, src, sz * sizeof(lean_object*));
        lean_free_object(a);
    } else {
        for (size_t i = 0; i < sz; i++) {
            lean_object * v = src[i];
            lean_inc(v);
            dst[i] = v;
        }
        lean_dec_ref(a);
    }
    return r;
}

LEAN_EXPORT lean_obj_res lean_copy_expand_array_nonlinear(lean_obj_arg a, bool expand) {
    return lean_copy_expand_array(a, expand);
}

LEAN_EXPORT lean_object * lean_array_push(lean_obj_arg a, lean_obj_arg v) {
    size_t sz  = lean_array_size(a);
    size_t cap = lean_array_capacity(a);
    lean_object * r;
    if (LEAN_LIKELY(lean_is_exclusive(a) && sz < cap)) {
        r = a;
    } else {
        r = lean_copy_expand_array(a, sz >= cap);
    }
    lean_array_cptr(r)[sz] = v;
    lean_to_array(r)->m_size = sz + 1;
    return r;
}

LEAN_EXPORT lean_object * lean_mk_array(lean_obj_arg n, lean_obj_arg v) {
    if (!lean_is_scalar(n)) lean_internal_panic_out_of_memory();
    size_t sz = lean_unbox(n);
    lean_object * r = lean_alloc_array(sz, sz);
    lean_object ** data = lean_array_cptr(r);
    if (sz == 0) {
        lean_dec(v);
    } else {
        if (sz > 1) lean_inc_n(v, sz - 1);
        for (size_t i = 0; i < sz; i++) data[i] = v;
    }
    return r;
}

LEAN_EXPORT lean_object * lean_array_mk(lean_obj_arg l) {
    size_t sz = 0;
    lean_object * cur = l;
    while (!lean_is_scalar(cur)) { sz++; cur = lean_ctor_get(cur, 1); }
    lean_object * r = lean_alloc_array(sz, sz);
    lean_object ** data = lean_array_cptr(r);
    cur = l;
    for (size_t i = 0; i < sz; i++) {
        lean_object * h = lean_ctor_get(cur, 0);
        lean_inc(h);
        data[i] = h;
        cur = lean_ctor_get(cur, 1);
    }
    lean_dec(l);
    return r;
}

LEAN_EXPORT lean_object * lean_array_to_list(lean_obj_arg a) {
    size_t sz = lean_array_size(a);
    lean_object ** data = lean_array_cptr(a);
    lean_object * r = lean_box(0);
    for (size_t i = sz; i > 0; i--) {
        lean_object * cell = lean_alloc_ctor(1, 2, 0);
        lean_object * v = data[i - 1];
        lean_inc(v);
        lean_ctor_set(cell, 0, v);
        lean_ctor_set(cell, 1, r);
        r = cell;
    }
    lean_dec_ref(a);
    return r;
}

LEAN_EXPORT lean_obj_res lean_array_get_panic(lean_obj_arg def_val) {
    lean_panic("array index out of bounds", false);
    return def_val;
}

LEAN_EXPORT lean_obj_res lean_array_set_panic(lean_obj_arg a, lean_obj_arg v) {
    lean_panic("array index out of bounds", false);
    lean_dec(v);
    return a;
}

LEAN_EXPORT lean_obj_res lean_copy_sarray(lean_obj_arg a, size_t cap) {
    unsigned esz = lean_sarray_elem_size(a);
    size_t sz = lean_sarray_size(a);
    if (cap < sz) cap = sz;
    lean_object * r = lean_alloc_sarray(esz, sz, cap);
    if (sz > 0) {
        shief_copy(lean_sarray_cptr(r), lean_sarray_cptr(a), sz * esz);
    }
    lean_dec_ref(a);
    return r;
}

LEAN_EXPORT lean_obj_res lean_copy_sarray_nonlinear(lean_obj_arg a, size_t cap) {
    return lean_copy_sarray(a, cap);
}

LEAN_EXPORT bool lean_sarray_eq_cold(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    size_t bytes = lean_sarray_size(a1) * lean_sarray_elem_size(a1);
    return memcmp(lean_sarray_cptr(a1), lean_sarray_cptr(a2), bytes) == 0;
}

LEAN_EXPORT lean_obj_res lean_byte_array_push(lean_obj_arg a, uint8_t b) {
    size_t sz = lean_sarray_size(a);
    size_t cap = lean_sarray_capacity(a);
    lean_object * r;
    if (LEAN_LIKELY(lean_is_exclusive(a) && sz < cap)) {
        r = a;
    } else {
        size_t new_cap = (sz >= cap) ? (cap == 0 ? 16u : cap * 2u) : cap;
        r = lean_copy_sarray(a, new_cap);
    }
    lean_sarray_cptr(r)[sz] = b;
    lean_to_sarray(r)->m_size = sz + 1;
    return r;
}

LEAN_EXPORT lean_obj_res lean_byte_array_copy_slice(
    b_lean_obj_arg src, b_lean_obj_arg srcOff, lean_obj_arg dest,
    b_lean_obj_arg destOff, b_lean_obj_arg len, uint8_t exact) {
    size_t s_sz = lean_sarray_size(src);
    size_t s_off = lean_is_scalar(srcOff) ? lean_unbox(srcOff) : s_sz;
    size_t d_sz = lean_sarray_size(dest);
    size_t d_off = lean_is_scalar(destOff) ? lean_unbox(destOff) : d_sz;
    size_t n = lean_is_scalar(len) ? lean_unbox(len) : s_sz;
    if (s_off >= s_sz || n == 0) return dest;
    if (s_off + n > s_sz) n = s_sz - s_off;
    if (d_off > d_sz) d_off = d_sz;
    size_t new_sz = (d_off + n > d_sz) ? (d_off + n) : d_sz;
    size_t cap = lean_sarray_capacity(dest);
    lean_object * r;
    if (lean_is_exclusive(dest) && new_sz <= cap) {
        r = dest;
    } else {
        size_t new_cap = exact ? new_sz : (cap == 0 ? 16u : cap);
        while (new_cap < new_sz) new_cap *= 2u;
        r = lean_copy_sarray(dest, new_cap);
    }
    memcpy(lean_sarray_cptr(r) + d_off, lean_sarray_cptr(src) + s_off, n);
    lean_to_sarray(r)->m_size = new_sz;
    return r;
}

LEAN_EXPORT lean_obj_res lean_string_to_utf8(lean_obj_arg s) {
    size_t sz = lean_string_size(s) - 1u;
    lean_object * r = lean_alloc_sarray(1, sz, sz);
    if (sz > 0) memcpy(lean_sarray_cptr(r), lean_string_cstr(s), sz);
    lean_dec_ref(s);
    return r;
}

LEAN_EXPORT uint8_t lean_string_validate_utf8(b_lean_obj_arg a) {
    const uint8_t * p = lean_sarray_cptr(a);
    size_t sz = lean_sarray_size(a);
    size_t i = 0;
    while (i < sz) {
        uint8_t c = p[i];
        if (c < 0x80) { i++; }
        else if ((c & 0xE0) == 0xC0) {
            if (i + 1 >= sz || (p[i+1] & 0xC0) != 0x80 || c < 0xC2) return 0;
            i += 2;
        } else if ((c & 0xF0) == 0xE0) {
            if (i + 2 >= sz || (p[i+1] & 0xC0) != 0x80 || (p[i+2] & 0xC0) != 0x80) return 0;
            if ((c == 0xE0 && p[i+1] < 0xA0) || (c == 0xED && p[i+1] >= 0xA0)) return 0;
            i += 3;
        } else if ((c & 0xF8) == 0xF0) {
            if (i + 3 >= sz || (p[i+1] & 0xC0) != 0x80 || (p[i+2] & 0xC0) != 0x80 || (p[i+3] & 0xC0) != 0x80) return 0;
            if ((c == 0xF0 && p[i+1] < 0x90) || (c == 0xF4 && p[i+1] >= 0x90) || c > 0xF4) return 0;
            i += 4;
        } else return 0;
    }
    return 1;
}

LEAN_EXPORT lean_obj_res lean_string_from_utf8_unchecked(lean_obj_arg a) {
    size_t sz = lean_sarray_size(a);
    lean_object * s = lean_mk_string_from_bytes((const char *)lean_sarray_cptr(a), sz);
    lean_dec_ref(a);
    return s;
}

LEAN_EXPORT lean_obj_res lean_byte_array_mk(lean_obj_arg a) {
    size_t sz = lean_array_size(a);
    lean_object * r = lean_alloc_sarray(1, sz, sz);
    uint8_t * dst = lean_sarray_cptr(r);
    lean_object ** src = lean_array_cptr(a);
    for (size_t i = 0; i < sz; i++) dst[i] = (uint8_t)lean_unbox(src[i]);
    lean_dec_ref(a);
    return r;
}

LEAN_EXPORT lean_obj_res lean_byte_array_data(lean_obj_arg a) {
    size_t sz = lean_sarray_size(a);
    lean_object * r = lean_alloc_array(sz, sz);
    uint8_t * src = lean_sarray_cptr(a);
    lean_object ** dst = lean_array_cptr(r);
    for (size_t i = 0; i < sz; i++) dst[i] = lean_box(src[i]);
    lean_dec_ref(a);
    return r;
}

LEAN_EXPORT uint64_t lean_byte_array_hash(b_lean_obj_arg a) {
    size_t sz = lean_sarray_size(a);
    const uint8_t * p = lean_sarray_cptr(a);
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < sz; i++) { h ^= p[i]; h *= 1099511628211ULL; }
    return h;
}

LEAN_EXPORT bool lean_byte_array_lt(b_lean_obj_arg s1, b_lean_obj_arg s2) {
    size_t n1 = lean_sarray_size(s1), n2 = lean_sarray_size(s2);
    size_t n = n1 < n2 ? n1 : n2;
    int c = memcmp(lean_sarray_cptr(s1), lean_sarray_cptr(s2), n);
    return c < 0 || (c == 0 && n1 < n2);
}

LEAN_EXPORT uint8_t lean_byte_array_compare(b_lean_obj_arg s1, b_lean_obj_arg s2) {
    size_t n1 = lean_sarray_size(s1), n2 = lean_sarray_size(s2);
    size_t n = n1 < n2 ? n1 : n2;
    int c = memcmp(lean_sarray_cptr(s1), lean_sarray_cptr(s2), n);
    if (c < 0) return 0;
    if (c > 0) return 2;
    return n1 < n2 ? 0 : (n1 > n2 ? 2 : 1);
}

LEAN_EXPORT lean_obj_res lean_float_array_push(lean_obj_arg a, double d) {
    size_t sz = lean_sarray_size(a);
    size_t cap = lean_sarray_capacity(a);
    lean_object * r;
    if (LEAN_LIKELY(lean_is_exclusive(a) && sz < cap)) {
        r = a;
    } else {
        size_t new_cap = (sz >= cap) ? (cap == 0 ? 16u : cap * 2u) : cap;
        r = lean_copy_sarray(a, new_cap);
    }
    lean_float_array_cptr(r)[sz] = d;
    lean_to_sarray(r)->m_size = sz + 1;
    return r;
}

LEAN_EXPORT lean_obj_res lean_float_array_mk(lean_obj_arg a) {
    size_t sz = lean_array_size(a);
    lean_object * r = lean_alloc_sarray(sizeof(double), sz, sz);
    double * dst = lean_float_array_cptr(r);
    lean_object ** src = lean_array_cptr(a);
    for (size_t i = 0; i < sz; i++) dst[i] = lean_unbox_float(src[i]);
    lean_dec_ref(a);
    return r;
}

LEAN_EXPORT lean_obj_res lean_float_array_data(lean_obj_arg a) {
    size_t sz = lean_sarray_size(a);
    lean_object * r = lean_alloc_array(sz, sz);
    double * src = lean_float_array_cptr(a);
    lean_object ** dst = lean_array_cptr(r);
    for (size_t i = 0; i < sz; i++) dst[i] = lean_box_float(src[i]);
    lean_dec_ref(a);
    return r;
}

static inline uint32_t * u32arr_ptr(b_lean_obj_arg a) {
    return (uint32_t*)lean_sarray_cptr(a);
}

LEAN_EXPORT lean_obj_res shief_u32arr_mk_empty(uint32_t cap) {
    return lean_alloc_sarray(sizeof(uint32_t), 0, (size_t)cap);
}

LEAN_EXPORT uint32_t shief_u32arr_size(b_lean_obj_arg a) {
    return (uint32_t)lean_sarray_size(a);
}

LEAN_EXPORT uint32_t shief_u32arr_uget(b_lean_obj_arg a, uint32_t i) {
    return u32arr_ptr(a)[i];
}

LEAN_EXPORT lean_obj_res shief_u32arr_uset(lean_obj_arg a, uint32_t i, uint32_t v) {
    lean_object * r = lean_is_exclusive(a) ? a : lean_copy_sarray(a, lean_sarray_capacity(a));
    u32arr_ptr(r)[i] = v;
    return r;
}

LEAN_EXPORT lean_obj_res shief_u32arr_push(lean_obj_arg a, uint32_t v) {
    size_t sz  = lean_sarray_size(a);
    size_t cap = lean_sarray_capacity(a);
    lean_object * r;
    if (LEAN_LIKELY(lean_is_exclusive(a) && sz < cap)) {
        r = a;
    } else {
        size_t new_cap = (sz >= cap) ? (cap == 0 ? 16u : cap * 2u) : cap;
        r = lean_copy_sarray(a, new_cap);
    }
    u32arr_ptr(r)[sz] = v;
    lean_to_sarray(r)->m_size = sz + 1;
    return r;
}

LEAN_EXPORT size_t lean_utf8_n_strlen(char const * str, size_t n) {
    size_t len = 0;
    for (size_t i = 0; i < n; i++) {
        if (((unsigned char)str[i] & 0xC0u) != 0x80u) len++;
    }
    return len;
}

LEAN_EXPORT size_t lean_utf8_strlen(char const * str) {
    size_t len = 0;
    for (const unsigned char * p = (const unsigned char*)str; *p != 0; p++) {
        if ((*p & 0xC0u) != 0x80u) len++;
    }
    return len;
}

LEAN_EXPORT lean_obj_res lean_mk_string_unchecked(char const * s, size_t sz, size_t len) {
    lean_object * r = lean_alloc_string(sz + 1u, sz + 1u, len);
    char * dst = lean_to_string(r)->m_data;
    if (sz > 0) shief_copy(dst, s, sz);
    dst[sz] = '\0';
    return r;
}

LEAN_EXPORT lean_obj_res lean_mk_string_from_bytes(char const * s, size_t sz) {
    return lean_mk_string_unchecked(s, sz, lean_utf8_n_strlen(s, sz));
}

LEAN_EXPORT lean_obj_res lean_mk_string_from_bytes_unchecked(char const * s, size_t sz) {
    return lean_mk_string_from_bytes(s, sz);
}

LEAN_EXPORT lean_obj_res lean_mk_ascii_string_unchecked(char const * s) {
    size_t sz = strlen(s);
    return lean_mk_string_unchecked(s, sz, sz);
}

LEAN_EXPORT lean_obj_res lean_mk_string(char const * s) {
    size_t sz = strlen(s);
    return lean_mk_string_unchecked(s, sz, lean_utf8_n_strlen(s, sz));
}

LEAN_EXPORT lean_obj_res lean_copy_string(lean_obj_arg s, size_t cap) {
    size_t sz = lean_string_size(s);
    size_t len = lean_string_len(s);
    if (cap < sz) cap = sz;
    lean_object * r = lean_alloc_string(sz, cap, len);
    shief_copy(lean_to_string(r)->m_data, lean_string_cstr(s), sz);
    lean_dec_ref(s);
    return r;
}

LEAN_EXPORT lean_obj_res lean_copy_string_nonlinear(lean_obj_arg s, size_t cap) {
    return lean_copy_string(s, cap);
}

LEAN_EXPORT lean_obj_res lean_string_push_cold(lean_obj_arg s, uint32_t c) {
    size_t sz = lean_string_size(s);
    size_t cap = lean_string_capacity(s);
    size_t new_cap = cap * 2u;
    if (new_cap < sz + 4u) new_cap = sz + 16u;
    lean_object * r = lean_copy_string(s, new_cap);
    return lean_string_push(r, c);
}

LEAN_EXPORT lean_obj_res lean_string_append(lean_obj_arg s1, b_lean_obj_arg s2) {
    size_t sz2 = lean_string_size(s2);
    size_t len2_bytes = sz2 - 1u;
    if (len2_bytes == 0) return s1;
    size_t sz1 = lean_string_size(s1);
    size_t new_sz = sz1 + len2_bytes; /* includes NUL */
    if (LEAN_LIKELY(lean_is_exclusive(s1))) {
        lean_string_object * o1 = lean_to_string(s1);
        if (new_sz <= o1->m_capacity) {
            shief_copy(o1->m_data + sz1 - 1u, lean_string_cstr(s2), sz2);
            o1->m_size = new_sz;
            o1->m_length += lean_string_len(s2);
            return s1;
        }
        size_t new_cap = o1->m_capacity * 2u;
        if (new_cap < new_sz) new_cap = new_sz;
        lean_object * r = lean_alloc_string(new_sz, new_cap, o1->m_length + lean_string_len(s2));
        char * dst = lean_to_string(r)->m_data;
        shief_copy(dst, o1->m_data, sz1 - 1u);
        shief_copy(dst + sz1 - 1u, lean_string_cstr(s2), sz2);
        lean_free_object(s1);
        return r;
    }
    lean_object * r = lean_alloc_string(new_sz, new_sz, lean_string_len(s1) + lean_string_len(s2));
    char * dst = lean_to_string(r)->m_data;
    shief_copy(dst, lean_string_cstr(s1), sz1 - 1u);
    shief_copy(dst + sz1 - 1u, lean_string_cstr(s2), sz2);
    lean_dec_ref(s1);
    return r;
}

LEAN_EXPORT bool lean_string_eq_cold(b_lean_obj_arg s1, b_lean_obj_arg s2) {
    return memcmp(lean_string_cstr(s1), lean_string_cstr(s2), lean_string_size(s1) - 1u) == 0;
}

LEAN_EXPORT bool lean_string_lt(b_lean_obj_arg s1, b_lean_obj_arg s2) {
    size_t n1 = lean_string_size(s1) - 1u, n2 = lean_string_size(s2) - 1u;
    size_t n = n1 < n2 ? n1 : n2;
    int c = memcmp(lean_string_cstr(s1), lean_string_cstr(s2), n);
    return c < 0 || (c == 0 && n1 < n2);
}

LEAN_EXPORT uint8_t lean_string_compare(b_lean_obj_arg s1, b_lean_obj_arg s2) {
    size_t n1 = lean_string_size(s1) - 1u, n2 = lean_string_size(s2) - 1u;
    size_t n = n1 < n2 ? n1 : n2;
    int c = memcmp(lean_string_cstr(s1), lean_string_cstr(s2), n);
    if (c < 0) return 0;
    if (c > 0) return 2;
    return n1 < n2 ? 0 : (n1 > n2 ? 2 : 1);
}

LEAN_EXPORT uint64_t lean_string_hash(b_lean_obj_arg s) {
    size_t sz = lean_string_size(s) - 1u;
    const uint8_t * p = (const uint8_t*)lean_string_cstr(s);
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < sz; i++) { h ^= p[i]; h *= 1099511628211ULL; }
    return h;
}

LEAN_EXPORT uint8_t lean_string_memcmp(b_lean_obj_arg s1, b_lean_obj_arg s2, b_lean_obj_arg lstart, b_lean_obj_arg rstart, b_lean_obj_arg len) {
    return memcmp(lean_string_cstr(s1) + lean_unbox(lstart),
                  lean_string_cstr(s2) + lean_unbox(rstart),
                  lean_unbox(len)) == 0;
}

LEAN_EXPORT uint32_t lean_string_utf8_get_fast_cold(char const * str, size_t i, size_t size, unsigned char c) {
    if ((c & 0xE0u) == 0xC0u && i + 1 < size) {
        return ((uint32_t)(c & 0x1Fu) << 6) | ((uint32_t)(unsigned char)str[i + 1] & 0x3Fu);
    } else if ((c & 0xF0u) == 0xE0u && i + 2 < size) {
        return ((uint32_t)(c & 0x0Fu) << 12) | (((uint32_t)(unsigned char)str[i + 1] & 0x3Fu) << 6) | ((uint32_t)(unsigned char)str[i + 2] & 0x3Fu);
    } else if ((c & 0xF8u) == 0xF0u && i + 3 < size) {
        return ((uint32_t)(c & 0x07u) << 18) | (((uint32_t)(unsigned char)str[i + 1] & 0x3Fu) << 12) | (((uint32_t)(unsigned char)str[i + 2] & 0x3Fu) << 6) | ((uint32_t)(unsigned char)str[i + 3] & 0x3Fu);
    }
    return lean_char_default_value();
}

LEAN_EXPORT uint32_t lean_string_utf8_get(b_lean_obj_arg s, b_lean_obj_arg i) {
    if (!lean_is_scalar(i)) return lean_char_default_value();
    size_t idx = lean_unbox(i);
    size_t sz = lean_string_size(s) - 1u;
    if (idx >= sz) return lean_char_default_value();
    return lean_string_utf8_get_fast(s, i);
}

LEAN_EXPORT lean_obj_res lean_string_utf8_next_fast_cold(size_t i, unsigned char c) {
    if ((c & 0xE0u) == 0xC0u) return lean_box(i + 2);
    if ((c & 0xF0u) == 0xE0u) return lean_box(i + 3);
    if ((c & 0xF8u) == 0xF0u) return lean_box(i + 4);
    return lean_box(i + 1);
}

LEAN_EXPORT lean_obj_res lean_string_utf8_next(b_lean_obj_arg s, b_lean_obj_arg i) {
    if (!lean_is_scalar(i)) return lean_box(lean_string_size(s) - 1u);
    size_t idx = lean_unbox(i);
    size_t sz = lean_string_size(s) - 1u;
    if (idx >= sz) return lean_box(sz);
    return lean_string_utf8_next_fast(s, i);
}

LEAN_EXPORT lean_obj_res lean_string_utf8_prev(b_lean_obj_arg s, b_lean_obj_arg i) {
    if (!lean_is_scalar(i)) return lean_box(0);
    size_t idx = lean_unbox(i);
    if (idx == 0) return lean_box(0);
    const unsigned char * str = (const unsigned char*)lean_string_cstr(s);
    size_t sz = lean_string_size(s) - 1u;
    if (idx > sz) idx = sz;
    do { idx--; } while (idx > 0 && (str[idx] & 0xC0u) == 0x80u);
    return lean_box(idx);
}

LEAN_EXPORT lean_obj_res lean_string_utf8_extract(b_lean_obj_arg s, b_lean_obj_arg b, b_lean_obj_arg e) {
    if (!lean_is_scalar(b) || !lean_is_scalar(e)) return lean_mk_string_unchecked("", 0, 0);
    size_t bi = lean_unbox(b), ei = lean_unbox(e);
    size_t sz = lean_string_size(s) - 1u;
    if (ei > sz) ei = sz;
    if (bi >= ei) return lean_mk_string_unchecked("", 0, 0);
    return lean_mk_string_from_bytes(lean_string_cstr(s) + bi, ei - bi);
}

LEAN_EXPORT lean_obj_res lean_string_utf8_extract_fast(b_lean_obj_arg s, b_lean_obj_arg b, b_lean_obj_arg e) {
    return lean_string_utf8_extract(s, b, e);
}

LEAN_EXPORT lean_obj_res lean_string_utf8_set(lean_obj_arg s, b_lean_obj_arg i, uint32_t c) {
    if (!lean_is_scalar(i)) return s;
    size_t idx = lean_unbox(i);
    size_t sz = lean_string_size(s) - 1u;
    if (idx >= sz) return s;
    lean_object * pre = lean_string_utf8_extract(s, lean_box(0), i);
    lean_object * next_i = lean_string_utf8_next(s, i);
    lean_object * suf = lean_string_utf8_extract(s, next_i, lean_box(sz));
    lean_dec_ref(s);
    pre = lean_string_push(pre, c);
    pre = lean_string_append(pre, suf);
    lean_dec_ref(suf);
    return pre;
}

LEAN_EXPORT lean_obj_res lean_string_mk(lean_obj_arg cs) {
    lean_object * s = lean_alloc_string(1, 16, 0);
    lean_to_string(s)->m_data[0] = '\0';
    lean_object * cur = cs;
    while (!lean_is_scalar(cur)) {
        uint32_t c = lean_unbox_uint32(lean_ctor_get(cur, 0));
        s = lean_string_push(s, c);
        cur = lean_ctor_get(cur, 1);
    }
    lean_dec(cs);
    return s;
}

LEAN_EXPORT lean_obj_res lean_string_data(lean_obj_arg s) {
    size_t sz = lean_string_size(s) - 1u;
    lean_object * r = lean_box(0);
    size_t pos = sz;
    while (pos > 0) {
        lean_object * prev = lean_string_utf8_prev(s, lean_box(pos));
        pos = lean_unbox(prev);
        uint32_t c = lean_string_utf8_get_fast(s, lean_box(pos));
        lean_object * cell = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(cell, 0, lean_box_uint32(c));
        lean_ctor_set(cell, 1, r);
        r = cell;
    }
    lean_dec_ref(s);
    return r;
}

LEAN_EXPORT lean_obj_res lean_string_of_usize(size_t n) {
    char buf[16];
    unsigned pos = 16;
    if (n == 0) { buf[--pos] = '0'; }
    else { while (n > 0) { buf[--pos] = (char)('0' + (n % 10u)); n /= 10u; } }
    size_t len = 16u - pos;
    return lean_mk_string_unchecked(buf + pos, len, len);
}

LEAN_EXPORT lean_obj_res lean_st_mk_ref(lean_obj_arg a) {
    lean_ref_object * o = (lean_ref_object*)lean_alloc_small_object(sizeof(lean_ref_object));
    lean_set_st_header((lean_object*)o, LeanRef, 0);
    o->m_value = a;
    return (lean_object*)o;
}

LEAN_EXPORT lean_obj_res lean_st_ref_get(b_lean_obj_arg r) {
    lean_object * v = lean_to_ref(r)->m_value;
    lean_inc(v);
    return v;
}

LEAN_EXPORT lean_obj_res lean_st_ref_put(b_lean_obj_arg r, lean_obj_arg a) {
    lean_to_ref(r)->m_value = a;
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res lean_st_ref_take(b_lean_obj_arg r) {
    lean_object * v = lean_to_ref(r)->m_value;
    lean_to_ref(r)->m_value = lean_box(0);
    return v;
}

LEAN_EXPORT lean_obj_res lean_st_ref_swap(b_lean_obj_arg r, lean_obj_arg a) {
    lean_object * old = lean_to_ref(r)->m_value;
    lean_to_ref(r)->m_value = a;
    return old;
}

LEAN_EXPORT uint8_t lean_st_ref_ptr_eq(b_lean_obj_arg r1, b_lean_obj_arg r2) {
    return (uint8_t)(r1 == r2);
}

LEAN_EXPORT lean_object * lean_thunk_get_core(lean_object * t) {
    lean_thunk_object * o = lean_to_thunk(t);
    if (!o->m_value) {
        lean_object * c = o->m_closure;
        o->m_closure = NULL;
        o->m_value = lean_apply_1(c, lean_box(0));
    }
    return o->m_value;
}

LEAN_EXPORT lean_external_class * lean_register_external_class(lean_external_finalize_proc fin, lean_external_foreach_proc fe) {
    lean_external_class * cls = (lean_external_class*)shief_walloc(sizeof(lean_external_class));
    cls->m_finalize = fin;
    cls->m_foreach  = fe;
    return cls;
}

#undef lean_obj_once
LEAN_EXPORT lean_object* shief_once(lean_object** loc, lean_object* (*init)(void)) {
    lean_object * v = *loc;
    if (LEAN_UNLIKELY(v == NULL)) {
        v = init();
        lean_mark_persistent(v);
        *loc = v;
    }
    return v;
}
LEAN_EXPORT lean_object* lean_obj_once(lean_object** loc, lean_once_cell_t* tok, lean_object* (*init)(void)) {
    (void)tok;
    return shief_once(loc, init);
}
LEAN_EXPORT lean_object* lean_obj_once_cold(lean_object** loc, lean_once_cell_t* tok, lean_object* (*init)(void)) {
    return lean_obj_once(loc, tok, init);
}
LEAN_EXPORT uint8_t lean_uint8_once_cold(uint8_t* loc, lean_once_cell_t* tok, uint8_t (*init)(void)) {
    if (tok->state == 0) { *loc = init(); tok->state = 1; }
    return *loc;
}
LEAN_EXPORT uint16_t lean_uint16_once_cold(uint16_t* loc, lean_once_cell_t* tok, uint16_t (*init)(void)) {
    if (tok->state == 0) { *loc = init(); tok->state = 1; }
    return *loc;
}
LEAN_EXPORT uint32_t lean_uint32_once_cold(uint32_t* loc, lean_once_cell_t* tok, uint32_t (*init)(void)) {
    if (tok->state == 0) { *loc = init(); tok->state = 1; }
    return *loc;
}
LEAN_EXPORT uint64_t lean_uint64_once_cold(uint64_t* loc, lean_once_cell_t* tok, uint64_t (*init)(void)) {
    if (tok->state == 0) { *loc = init(); tok->state = 1; }
    return *loc;
}
LEAN_EXPORT size_t lean_usize_once_cold(size_t* loc, lean_once_cell_t* tok, size_t (*init)(void)) {
    if (tok->state == 0) { *loc = init(); tok->state = 1; }
    return *loc;
}
LEAN_EXPORT float lean_float32_once_cold(float* loc, lean_once_cell_t* tok, float (*init)(void)) {
    if (tok->state == 0) { *loc = init(); tok->state = 1; }
    return *loc;
}
LEAN_EXPORT double lean_float_once_cold(double* loc, lean_once_cell_t* tok, double (*init)(void)) {
    if (tok->state == 0) { *loc = init(); tok->state = 1; }
    return *loc;
}

typedef struct {
    lean_object m_header;
    uint64_t    m_val;
    int8_t      m_neg;
} lean_mpz_web_object;

static lean_object * mk_mpz_u64(uint64_t v) {
    if (v <= LEAN_MAX_SMALL_NAT) return lean_box((size_t)v);
    lean_mpz_web_object * o = (lean_mpz_web_object*)lean_alloc_small_object(sizeof(lean_mpz_web_object));
    lean_set_st_header((lean_object*)o, LeanMPZ, 0);
    o->m_val = v;
    o->m_neg = 0;
    return (lean_object*)o;
}

static lean_object * mk_mpz_i64(int64_t v) {
    if (LEAN_MIN_SMALL_INT <= v && v <= LEAN_MAX_SMALL_INT) return lean_box((unsigned)(int)v);
    lean_mpz_web_object * o = (lean_mpz_web_object*)lean_alloc_small_object(sizeof(lean_mpz_web_object));
    lean_set_st_header((lean_object*)o, LeanMPZ, 0);
    if (v < 0) { o->m_neg = 1; o->m_val = (uint64_t)(-(v + 1)) + 1ULL; }
    else { o->m_neg = 0; o->m_val = (uint64_t)v; }
    return (lean_object*)o;
}

static uint64_t nat_to_u64(b_lean_obj_arg a) {
    return lean_is_scalar(a) ? (uint64_t)lean_unbox(a) : ((lean_mpz_web_object*)a)->m_val;
}

static int64_t int_to_i64(b_lean_obj_arg a) {
    if (lean_is_scalar(a)) return lean_scalar_to_int64(a);
    lean_mpz_web_object * m = (lean_mpz_web_object*)a;
    return m->m_neg ? -(int64_t)m->m_val : (int64_t)m->m_val;
}

LEAN_EXPORT lean_obj_res lean_big_usize_to_nat(size_t n) { return mk_mpz_u64((uint64_t)n); }
LEAN_EXPORT lean_obj_res lean_big_uint64_to_nat(uint64_t n) { return mk_mpz_u64(n); }
LEAN_EXPORT lean_obj_res lean_cstr_to_nat(char const * s) {
    uint64_t v = 0;
    while (*s >= '0' && *s <= '9') { v = v * 10ULL + (uint64_t)(*s - '0'); s++; }
    return mk_mpz_u64(v);
}
LEAN_EXPORT lean_object * lean_nat_big_succ(lean_object * a) { return mk_mpz_u64(nat_to_u64(a) + 1ULL); }
LEAN_EXPORT lean_object * lean_nat_big_add(lean_object * a1, lean_object * a2) { return mk_mpz_u64(nat_to_u64(a1) + nat_to_u64(a2)); }
LEAN_EXPORT lean_object * lean_nat_big_sub(lean_object * a1, lean_object * a2) {
    uint64_t x = nat_to_u64(a1), y = nat_to_u64(a2);
    return x <= y ? lean_box(0) : mk_mpz_u64(x - y);
}
LEAN_EXPORT lean_object * lean_nat_big_mul(lean_object * a1, lean_object * a2) { return mk_mpz_u64(nat_to_u64(a1) * nat_to_u64(a2)); }
LEAN_EXPORT lean_object * lean_nat_overflow_mul(size_t a1, size_t a2) { return mk_mpz_u64((uint64_t)a1 * (uint64_t)a2); }
LEAN_EXPORT lean_object * lean_nat_big_div(lean_object * a1, lean_object * a2) {
    uint64_t y = nat_to_u64(a2);
    return y == 0 ? lean_box(0) : mk_mpz_u64(nat_to_u64(a1) / y);
}
LEAN_EXPORT lean_object * lean_nat_big_div_exact(lean_object * a1, lean_object * a2) { return lean_nat_big_div(a1, a2); }
LEAN_EXPORT lean_object * lean_nat_big_mod(lean_object * a1, lean_object * a2) {
    uint64_t x = nat_to_u64(a1), y = nat_to_u64(a2);
    return y == 0 ? mk_mpz_u64(x) : mk_mpz_u64(x % y);
}
LEAN_EXPORT bool lean_nat_big_eq(lean_object * a1, lean_object * a2) { return nat_to_u64(a1) == nat_to_u64(a2); }
LEAN_EXPORT bool lean_nat_big_le(lean_object * a1, lean_object * a2) { return nat_to_u64(a1) <= nat_to_u64(a2); }
LEAN_EXPORT bool lean_nat_big_lt(lean_object * a1, lean_object * a2) { return nat_to_u64(a1) < nat_to_u64(a2); }
LEAN_EXPORT lean_object * lean_nat_big_land(lean_object * a1, lean_object * a2) { return mk_mpz_u64(nat_to_u64(a1) & nat_to_u64(a2)); }
LEAN_EXPORT lean_object * lean_nat_big_lor(lean_object * a1, lean_object * a2) { return mk_mpz_u64(nat_to_u64(a1) | nat_to_u64(a2)); }
LEAN_EXPORT lean_object * lean_nat_big_xor(lean_object * a1, lean_object * a2) { return mk_mpz_u64(nat_to_u64(a1) ^ nat_to_u64(a2)); }
LEAN_EXPORT lean_obj_res lean_nat_big_shiftl(b_lean_obj_arg a1, b_lean_obj_arg a2) { /* slow path of lean.h's inline lean_nat_shiftl (v4.37+) */
    uint64_t sh = nat_to_u64(a2);
    return sh >= 64 ? lean_box(0) : mk_mpz_u64(nat_to_u64(a1) << sh);
}
LEAN_EXPORT lean_obj_res lean_nat_big_shiftr(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    uint64_t sh = nat_to_u64(a2);
    return sh >= 64 ? lean_box(0) : mk_mpz_u64(nat_to_u64(a1) >> sh);
}
LEAN_EXPORT lean_obj_res lean_nat_pow(b_lean_obj_arg a1, b_lean_obj_arg a2) {
    uint64_t base = nat_to_u64(a1), exp = nat_to_u64(a2), res = 1;
    while (exp > 0) { if (exp & 1) res *= base; base *= base; exp >>= 1; }
    return mk_mpz_u64(res);
}
LEAN_EXPORT lean_obj_res lean_nat_log2(b_lean_obj_arg a) {
    uint64_t v = nat_to_u64(a);
    return lean_box(v < 2 ? 0 : (size_t)(63u - (unsigned)__builtin_clzll(v)));
}

LEAN_EXPORT uint8_t  lean_uint8_of_big_nat(b_lean_obj_arg a)  { return (uint8_t)nat_to_u64(a); }
LEAN_EXPORT uint16_t lean_uint16_of_big_nat(b_lean_obj_arg a) { return (uint16_t)nat_to_u64(a); }
LEAN_EXPORT uint32_t lean_uint32_of_big_nat(b_lean_obj_arg a) { return (uint32_t)nat_to_u64(a); }
LEAN_EXPORT uint64_t lean_uint64_of_big_nat(b_lean_obj_arg a) { return nat_to_u64(a); }
LEAN_EXPORT size_t   lean_usize_of_big_nat(b_lean_obj_arg a)  { return (size_t)nat_to_u64(a); }

LEAN_EXPORT lean_object * lean_big_int_to_int(int n) { return mk_mpz_i64(n); }
LEAN_EXPORT lean_object * lean_big_size_t_to_int(size_t n) { return mk_mpz_u64(n); }
LEAN_EXPORT lean_object * lean_big_int64_to_int(int64_t n) { return mk_mpz_i64(n); }
LEAN_EXPORT lean_obj_res lean_big_int_to_nat(lean_obj_arg a) { return a; }
LEAN_EXPORT lean_object * lean_cstr_to_int(char const * s) {
    bool neg = (*s == '-'); if (neg) s++;
    uint64_t v = 0; while (*s >= '0' && *s <= '9') { v = v * 10ULL + (uint64_t)(*s - '0'); s++; }
    return mk_mpz_i64(neg ? -(int64_t)v : (int64_t)v);
}
LEAN_EXPORT lean_object * lean_int_big_neg(lean_object * a) { return mk_mpz_i64(-int_to_i64(a)); }
LEAN_EXPORT lean_object * lean_int_big_add(lean_object * a1, lean_object * a2) { return mk_mpz_i64(int_to_i64(a1) + int_to_i64(a2)); }
LEAN_EXPORT lean_object * lean_int_big_sub(lean_object * a1, lean_object * a2) { return mk_mpz_i64(int_to_i64(a1) - int_to_i64(a2)); }
LEAN_EXPORT lean_object * lean_int_big_mul(lean_object * a1, lean_object * a2) { return mk_mpz_i64(int_to_i64(a1) * int_to_i64(a2)); }
LEAN_EXPORT lean_object * lean_int_big_div(lean_object * a1, lean_object * a2) { int64_t d = int_to_i64(a2); return d == 0 ? lean_box(0) : mk_mpz_i64(int_to_i64(a1) / d); }
LEAN_EXPORT lean_object * lean_int_big_div_exact(lean_object * a1, lean_object * a2) { return lean_int_big_div(a1, a2); }
LEAN_EXPORT lean_object * lean_int_big_mod(lean_object * a1, lean_object * a2) { int64_t d = int_to_i64(a2); return d == 0 ? mk_mpz_i64(int_to_i64(a1)) : mk_mpz_i64(int_to_i64(a1) % d); }
LEAN_EXPORT lean_object * lean_int_big_ediv(lean_object * a1, lean_object * a2) {
    int64_t n = int_to_i64(a1), d = int_to_i64(a2);
    if (d == 0) return lean_box(0);
    int64_t q = n / d, r = n % d;
    if (r < 0) q = (d > 0) ? q - 1 : q + 1;
    return mk_mpz_i64(q);
}
LEAN_EXPORT lean_object * lean_int_big_emod(lean_object * a1, lean_object * a2) {
    int64_t n = int_to_i64(a1), d = int_to_i64(a2);
    if (d == 0) return mk_mpz_i64(n);
    int64_t r = n % d;
    if (r < 0) r = (d > 0) ? r + d : r - d;
    return mk_mpz_i64(r);
}
LEAN_EXPORT bool lean_int_big_eq(lean_object * a1, lean_object * a2) { return int_to_i64(a1) == int_to_i64(a2); }
LEAN_EXPORT bool lean_int_big_le(lean_object * a1, lean_object * a2) { return int_to_i64(a1) <= int_to_i64(a2); }
LEAN_EXPORT bool lean_int_big_lt(lean_object * a1, lean_object * a2) { return int_to_i64(a1) < int_to_i64(a2); }
LEAN_EXPORT bool lean_int_big_nonneg(lean_object * a) { return int_to_i64(a) >= 0; }
LEAN_EXPORT int8_t    lean_int8_of_big_int(b_lean_obj_arg a)  { return (int8_t)int_to_i64(a); }
LEAN_EXPORT int16_t   lean_int16_of_big_int(b_lean_obj_arg a) { return (int16_t)int_to_i64(a); }
LEAN_EXPORT int32_t   lean_int32_of_big_int(b_lean_obj_arg a) { return (int32_t)int_to_i64(a); }
LEAN_EXPORT int64_t   lean_int64_of_big_int(b_lean_obj_arg a) { return int_to_i64(a); }
LEAN_EXPORT ptrdiff_t lean_isize_of_big_int(b_lean_obj_arg a) { return (ptrdiff_t)int_to_i64(a); }

LEAN_EXPORT uint8_t  lean_float_isnan(double a) { return a != a; }
LEAN_EXPORT uint8_t  lean_float_isinf(double a) { return a == __builtin_inf() || a == -__builtin_inf(); }
LEAN_EXPORT uint8_t  lean_float_isfinite(double a) { return !lean_float_isnan(a) && !lean_float_isinf(a); }
LEAN_EXPORT double   lean_float_of_bits(uint64_t u) { double d; __builtin_memcpy(&d, &u, 8); return d; }
LEAN_EXPORT uint64_t lean_float_to_bits(double d) { uint64_t u; __builtin_memcpy(&u, &d, 8); return u; }
LEAN_EXPORT uint8_t  lean_float32_isnan(float a) { return a != a; }
LEAN_EXPORT uint8_t  lean_float32_isinf(float a) { return a == __builtin_inff() || a == -__builtin_inff(); }
LEAN_EXPORT uint8_t  lean_float32_isfinite(float a) { return !lean_float32_isnan(a) && !lean_float32_isinf(a); }
LEAN_EXPORT float    lean_float32_of_bits(uint32_t u) { float d; __builtin_memcpy(&d, &u, 4); return d; }
LEAN_EXPORT uint32_t lean_float32_to_bits(float d) { uint32_t u; __builtin_memcpy(&u, &d, 4); return u; }

LEAN_EXPORT lean_object * l_FloatArray_empty = NULL;
__attribute__((weak)) LEAN_EXPORT lean_object * l_ByteArray_empty = NULL;

LEAN_EXPORT double l_Float_ofScientific(lean_object * m, uint8_t sign, lean_object * e) {
    double v = lean_is_scalar(m) ? (double)lean_unbox(m) : (double)nat_to_u64(m);
    uint64_t k = lean_is_scalar(e) ? (uint64_t)lean_unbox(e) : nat_to_u64(e);
    double p = 1.0, b = 10.0;
    if (k > 400) k = 400;
    while (k > 0) { if (k & 1u) p *= b; b *= b; k >>= 1; }
    return sign ? v / p : v * p;
}

LEAN_EXPORT lean_object * initialize_Init(uint8_t builtin) {
    (void)builtin;
    if (l_FloatArray_empty == NULL) {
        l_FloatArray_empty = lean_alloc_sarray(sizeof(double), 0, 0);
        lean_mark_persistent(l_FloatArray_empty);
    }
    if (l_ByteArray_empty == NULL) {
        l_ByteArray_empty = lean_alloc_sarray(1, 0, 0);
        lean_mark_persistent(l_ByteArray_empty);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

double sqrt(double x)  { return __builtin_sqrt(x); }
double floor(double x) { return __builtin_floor(x); }
double ceil(double x)  { return __builtin_ceil(x); }
double trunc(double x) { return __builtin_trunc(x); }
double fabs(double x)  { return __builtin_fabs(x); }
double round(double x) { return x < 0 ? -__builtin_floor(-x + 0.5) : __builtin_floor(x + 0.5); }

static size_t fmt_num(char * buf, double v) {
    size_t n = 0;
    if (v != v) { buf[0] = 'N'; buf[1] = 'a'; buf[2] = 'N'; return 3; }
    if (v < 0) { buf[n++] = '-'; v = -v; }
    if (v > 1.7976931348623157e308) {
        const char * s = "Infinity"; while (*s) buf[n++] = *s++; return n;
    }
    if (v > 9.0e15) { /* out of fixed-point range: a mantissa below 10 and an exponent */
        uint32_t e = 0;
        while (v >= 10.0) { v /= 10.0; e++; }
        n += fmt_num(buf + n, v);
        buf[n++] = 'e';
        if (e >= 100) buf[n++] = (char)('0' + e / 100u);
        buf[n++] = (char)('0' + (e / 10u) % 10u);
        buf[n++] = (char)('0' + e % 10u);
        return n;
    }
    uint64_t ip;
    uint32_t fp;
    if (LEAN_LIKELY(v < 4000000.0)) {
        uint32_t scaled = (uint32_t)(v * 1000.0 + 0.5);
        ip = scaled / 1000u;
        fp = scaled % 1000u;
    } else {
        uint64_t scaled = (uint64_t)(v * 1000.0 + 0.5);
        ip = scaled / 1000u;
        fp = (uint32_t)(scaled % 1000u);
    }
    char tmp[24]; size_t t = 0;
    if (LEAN_LIKELY(ip <= 0xFFFFFFFFULL)) {
        uint32_t ip32 = (uint32_t)ip;
        do { tmp[t++] = (char)('0' + (ip32 % 10u)); ip32 /= 10u; } while (ip32 > 0u);
    } else {
        do { tmp[t++] = (char)('0' + (ip % 10u)); ip /= 10u; } while (ip > 0u);
    }
    if (n == 1 && t == 1 && tmp[0] == '0' && fp == 0) n = 0; /* "-0" -> "0" */
    while (t > 0) buf[n++] = tmp[--t];
    if (fp != 0) {
        buf[n++] = '.';
        char d[3] = { (char)('0' + fp / 100u), (char)('0' + (fp / 10u) % 10u), (char)('0' + fp % 10u) };
        size_t k = 3; while (k > 0 && d[k - 1] == '0') k--;
        for (size_t i = 0; i < k; i++) buf[n++] = d[i];
    }
    return n;
}

LEAN_EXPORT lean_obj_res lean_float_to_string(double v) {
    char buf[48];
    size_t n = fmt_num(buf, v);
    return lean_mk_string_unchecked(buf, n, n);
}

LEAN_EXPORT double lean_float_of_nat(b_lean_obj_arg a) {
    return lean_is_scalar(a) ? (double)lean_unbox(a) : (double)nat_to_u64(a);
}

LEAN_EXPORT double lean_float_scaleb(double a, b_lean_obj_arg b) {
    int64_t e = lean_is_scalar(b) ? (int64_t)lean_scalar_to_int64(b) : int_to_i64(b);
    if (e > 2100) e = 2100;
    if (e < -2100) e = -2100;
    double r = a;
    while (e >= 64)  { r *= 18446744073709551616.0; e -= 64; }
    while (e <= -64) { r *= (1.0 / 18446744073709551616.0); e += 64; }
    if (e > 0) r *= (double)((uint64_t)1 << e);
    else if (e < 0) r /= (double)((uint64_t)1 << (-e));
    return r;
}

