/*
 * Shief Web Runtime — Pure-C11 libleanrt_web.c for wasm32-freestanding
 * Lean v4.36.0-rc2 compatible:
 *   - Single-threaded non-atomic RC + iterative intrusive worklist lean_dec_ref_cold
 *   - Tier 1: 8-class small-object slab allocator (8..128B, 4KB slabs)
 *   - Tier 2: segregated sub-power-of-2 bins (192B..64KB) + coalescing large allocator (>64KB)
 *   - Closures (lean_apply_1..16, lean_apply_n, lean_apply_m)
 *   - Array / SArray / ByteArray / FloatArray / String / ST.Ref / Thunk / 64-bit MPZ Nat
 *   - Shief UInt32Array, UInt64Array, shief_str_join3_space
 */
#include <lean/lean.h>

/* =========================================================================
 * 0. Host Panic Import & Freestanding libc primitives
 * ========================================================================= */

__attribute__((import_module("env"), import_name("shief_panic")))
extern void host_shief_panic(const char * ptr, uint32_t len);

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

/* =========================================================================
 * 1. Two-Tier Linear-Memory Allocator over __builtin_wasm_memory_grow
 * ========================================================================= */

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

/* Tier 1: 8-class small-object slab allocator (8, 16, 24, 32, 48, 64, 96, 128 B) */
#define NUM_SMALL_CLASSES 8u
static const uint16_t g_small_class_sz[NUM_SMALL_CLASSES] = {
    8, 16, 24, 32, 48, 64, 96, 128
};
static const uint8_t g_sz_to_small_class[129] = {
    0, 0, 0, 0, 0, 0, 0, 0, 0, /* 0..8 -> 8 */
    1, 1, 1, 1, 1, 1, 1, 1,    /* 9..16 -> 16 */
    2, 2, 2, 2, 2, 2, 2, 2,    /* 17..24 -> 24 */
    3, 3, 3, 3, 3, 3, 3, 3,    /* 25..32 -> 32 */
    4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, /* 33..48 -> 48 */
    5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, /* 49..64 -> 64 */
    6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
    6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, /* 65..96 -> 96 */
    7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
    7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7  /* 97..128 -> 128 */
};

static void * g_slab_free[NUM_SMALL_CLASSES];

static void * slab_refill(unsigned cls) {
    uint32_t stride = g_small_class_sz[cls];
    uint32_t slab_bytes = 4096u;
    uint8_t * page = (uint8_t*)heap_sbrk(slab_bytes);
    uint32_t count = slab_bytes / stride;
    /* Link sequentially for cache-linear loop allocation */
    for (uint32_t i = 0; i + 1 < count; i++) {
        *(void**)(page + i * stride) = (void*)(page + (i + 1) * stride);
    }
    *(void**)(page + (count - 1) * stride) = NULL;
    g_slab_free[cls] = (count > 1) ? (void*)(page + stride) : NULL;
    return (void*)page;
}

/* Tier 2: Segregated sub-power-of-2 bins (192B..64KB) + coalescing huge list (>64KB) */
typedef struct {
    uint32_t size; /* total block size including 8B header */
    uint32_t cls;  /* 0..17 for segregated bins, 0xFF for huge coalescing blocks */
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

    /* Medium segregated bins (<= 64 KB) */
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

    /* Huge blocks (> 64 KB): first-fit with splitting on address-ordered free list */
    size_t total = sizeof(BigHdr) + sz;
    BigHdr ** prev = &g_huge_free;
    BigHdr * cur = g_huge_free;
    while (cur) {
        HugeNode * node = (HugeNode*)(cur + 1);
        if (cur->size >= total) {
            size_t rem = cur->size - total;
            if (rem >= 65536u + sizeof(BigHdr)) {
                /* Split tail */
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
    /* Insert into address-ordered huge free list and coalesce neighbors */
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
    /* Coalesce with next */
    if (cur && (uint8_t*)h + h->size == (uint8_t*)cur) {
        h->size += cur->size;
        ((HugeNode*)(h + 1))->next = ((HugeNode*)(cur + 1))->next;
    }
    /* Coalesce with prev */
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

/* =========================================================================
 * 2. Iterative Worklist Reference Counting & Persistence
 * ========================================================================= */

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
    /* Note: LeanRef intentionally keeps its m_value mutable/RC-managed so ST.Ref stays FBIP & leak-free */
}

/* =========================================================================
 * 3. Closures (lean_apply_1..16, lean_apply_n, lean_apply_m)
 * ========================================================================= */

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
            /* Under-application: build larger closure */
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
        /* Exact or over-application: collect `arity` arguments */
        lean_object * stack_buf[32];
        lean_object ** full = (arity <= 32u) ? stack_buf : (lean_object**)shief_walloc(arity * sizeof(lean_object*));
        void * fn = c->m_fun;
        if (lean_is_exclusive(f)) {
            for (unsigned i = 0; i < fixed; i++) full[i] = c->m_objs[i];
            lean_free_object(f);
        } else {
            for (unsigned i = 0; i < fixed; i++) {
                lean_object * v = c->m_objs[i];
                lean_inc(v);
                full[i] = v;
            }
            lean_dec_ref(f);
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

LEAN_EXPORT lean_object* lean_apply_1(lean_object* f, lean_object* a1) {
    lean_closure_object * c = lean_to_closure(f);
    if (LEAN_LIKELY(c->m_arity == 1 && c->m_num_fixed == 0)) {
        void * fn = c->m_fun;
        lean_dec_ref(f);
        return ((lean_cfun1)fn)(a1);
    }
    lean_object * args[1] = { a1 };
    return lean_apply_n(f, 1, args);
}
LEAN_EXPORT lean_object* lean_apply_2(lean_object* f, lean_object* a1, lean_object* a2) {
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

/* =========================================================================
 * 4. Arrays & Scalar Arrays
 * ========================================================================= */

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

/* Scalar arrays */
LEAN_EXPORT lean_obj_res lean_copy_sarray(lean_obj_arg a, size_t cap) {
    unsigned esz = lean_sarray_elem_size(a);
    size_t sz = lean_sarray_size(a);
    if (cap < sz) cap = sz;
    lean_object * r = lean_alloc_sarray(esz, sz, cap);
    if (sz > 0) {
        __builtin_memcpy(lean_sarray_cptr(r), lean_sarray_cptr(a), sz * esz);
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

/* =========================================================================
 * 5. Shief Unboxed Packed UInt32Array & UInt64Array Primitives
 * ========================================================================= */

static inline uint32_t * u32arr_ptr(b_lean_obj_arg a) {
    return (uint32_t*)lean_sarray_cptr(a);
}

static inline uint64_t * u64arr_ptr(b_lean_obj_arg a) {
    return (uint64_t*)lean_sarray_cptr(a);
}

LEAN_EXPORT lean_obj_res shief_u32arr_mk_empty(uint32_t cap) {
    return lean_alloc_sarray(sizeof(uint32_t), 0, (size_t)cap);
}

LEAN_EXPORT lean_obj_res shief_u32arr_mk_replicate(uint32_t n, uint32_t v) {
    lean_object * r = lean_alloc_sarray(sizeof(uint32_t), (size_t)n, (size_t)n);
    uint32_t * p = u32arr_ptr(r);
    for (uint32_t i = 0; i < n; i++) p[i] = v;
    return r;
}

LEAN_EXPORT lean_obj_res shief_u32arr_fill(uint32_t n, uint32_t v) {
    return shief_u32arr_mk_replicate(n, v);
}

LEAN_EXPORT uint32_t shief_u32arr_size(b_lean_obj_arg a) {
    return (uint32_t)lean_sarray_size(a);
}

LEAN_EXPORT uint32_t shief_u32arr_uget(b_lean_obj_arg a, uint32_t i) {
    return u32arr_ptr(a)[i];
}

LEAN_EXPORT lean_obj_res shief_u32arr_uset(lean_obj_arg a, uint32_t i, uint32_t v) {
    lean_object * r = LEAN_LIKELY(lean_is_exclusive(a)) ? a : lean_copy_sarray(a, lean_sarray_capacity(a));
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

LEAN_EXPORT lean_obj_res shief_u32arr_pop(lean_obj_arg a) {
    lean_object * r = LEAN_LIKELY(lean_is_exclusive(a)) ? a : lean_copy_sarray(a, lean_sarray_capacity(a));
    size_t sz = lean_sarray_size(r);
    if (sz > 0) lean_to_sarray(r)->m_size = sz - 1;
    return r;
}

LEAN_EXPORT lean_obj_res shief_u32arr_clear(lean_obj_arg a) {
    if (LEAN_LIKELY(lean_is_exclusive(a))) {
        lean_to_sarray(a)->m_size = 0;
        return a;
    }
    size_t cap = lean_sarray_capacity(a);
    lean_dec_ref(a);
    return lean_alloc_sarray(sizeof(uint32_t), 0, cap);
}

/* UInt64Array */
LEAN_EXPORT lean_obj_res shief_u64arr_mk_empty(uint32_t cap) {
    return lean_alloc_sarray(sizeof(uint64_t), 0, (size_t)cap);
}

LEAN_EXPORT uint32_t shief_u64arr_size(b_lean_obj_arg a) {
    return (uint32_t)lean_sarray_size(a);
}

LEAN_EXPORT uint64_t shief_u64arr_uget(b_lean_obj_arg a, uint32_t i) {
    return u64arr_ptr(a)[i];
}

LEAN_EXPORT lean_obj_res shief_u64arr_uset(lean_obj_arg a, uint32_t i, uint64_t v) {
    lean_object * r = LEAN_LIKELY(lean_is_exclusive(a)) ? a : lean_copy_sarray(a, lean_sarray_capacity(a));
    u64arr_ptr(r)[i] = v;
    return r;
}

LEAN_EXPORT lean_obj_res shief_u64arr_push(lean_obj_arg a, uint64_t v) {
    size_t sz  = lean_sarray_size(a);
    size_t cap = lean_sarray_capacity(a);
    lean_object * r;
    if (LEAN_LIKELY(lean_is_exclusive(a) && sz < cap)) {
        r = a;
    } else {
        size_t new_cap = (sz >= cap) ? (cap == 0 ? 8u : cap * 2u) : cap;
        r = lean_copy_sarray(a, new_cap);
    }
    u64arr_ptr(r)[sz] = v;
    lean_to_sarray(r)->m_size = sz + 1;
    return r;
}

LEAN_EXPORT lean_obj_res shief_u64arr_clear(lean_obj_arg a) {
    if (LEAN_LIKELY(lean_is_exclusive(a))) {
        lean_to_sarray(a)->m_size = 0;
        return a;
    }
    size_t cap = lean_sarray_capacity(a);
    lean_dec_ref(a);
    return lean_alloc_sarray(sizeof(uint64_t), 0, cap);
}

/* =========================================================================
 * 6. Strings & Single-Allocation shief_str_join3_space
 * ========================================================================= */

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
    if (sz > 0) __builtin_memcpy(dst, s, sz);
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
    __builtin_memcpy(lean_to_string(r)->m_data, lean_string_cstr(s), sz);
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
            __builtin_memcpy(o1->m_data + sz1 - 1u, lean_string_cstr(s2), sz2);
            o1->m_size = new_sz;
            o1->m_length += lean_string_len(s2);
            return s1;
        }
        /* Geometric growth so repeated `oldLabel ++ " !!!"` amortizes to O(1) */
        size_t new_cap = o1->m_capacity * 2u;
        if (new_cap < new_sz) new_cap = new_sz;
        lean_object * r = lean_alloc_string(new_sz, new_cap, o1->m_length + lean_string_len(s2));
        char * dst = lean_to_string(r)->m_data;
        __builtin_memcpy(dst, o1->m_data, sz1 - 1u);
        __builtin_memcpy(dst + sz1 - 1u, lean_string_cstr(s2), sz2);
        lean_free_object(s1);
        return r;
    }
    lean_object * r = lean_alloc_string(new_sz, new_sz, lean_string_len(s1) + lean_string_len(s2));
    char * dst = lean_to_string(r)->m_data;
    __builtin_memcpy(dst, lean_string_cstr(s1), sz1 - 1u);
    __builtin_memcpy(dst + sz1 - 1u, lean_string_cstr(s2), sz2);
    lean_dec_ref(s1);
    return r;
}

/* Single-allocation `a ++ " " ++ b ++ " " ++ c` (zero intermediate strings, borrowed args) */
LEAN_EXPORT lean_obj_res shief_str_join3_space(b_lean_obj_arg a, b_lean_obj_arg b, b_lean_obj_arg c) {
    size_t la = lean_string_size(a) - 1u;
    size_t lb = lean_string_size(b) - 1u;
    size_t lc = lean_string_size(c) - 1u;
    size_t total = la + 1u + lb + 1u + lc + 1u; /* includes NUL */
    size_t ulen = lean_string_len(a) + 1u + lean_string_len(b) + 1u + lean_string_len(c);
    lean_object * r = lean_alloc_string(total, total, ulen);
    char * dst = lean_to_string(r)->m_data;
    __builtin_memcpy(dst, lean_string_cstr(a), la);
    dst[la] = ' ';
    __builtin_memcpy(dst + la + 1u, lean_string_cstr(b), lb);
    dst[la + 1u + lb] = ' ';
    __builtin_memcpy(dst + la + 1u + lb + 1u, lean_string_cstr(c), lc);
    dst[total - 1u] = '\0';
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

/* =========================================================================
 * 7. ST.Ref, Thunks, External, Once Cells
 * ========================================================================= */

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

LEAN_EXPORT lean_object* lean_obj_once_cold(lean_object** loc, lean_once_cell_t* tok, lean_object* (*init)(void)) {
    if (tok->state == 0) {
        lean_object * v = init();
        lean_mark_persistent(v);
        *loc = v;
        tok->state = 1;
    }
    return *loc;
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

/* =========================================================================
 * 8. 64-Bit MPZ Fallback for Nat/Int > 2^31-1 on wasm32 (Zero GMP!)
 * ========================================================================= */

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

/* Float bitcasts / predicates */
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

/* The few Init definitions (not externs) that generated code references. Init's own
   object code is not linked, so they are provided here. */
LEAN_EXPORT lean_object * l_FloatArray_empty = NULL;

/* `Float.ofScientific m sign e` = m * 10^(sign ? -e : e) (used by decimal literals) */
LEAN_EXPORT double l_Float_ofScientific(lean_object * m, uint8_t sign, lean_object * e) {
    double v = lean_is_scalar(m) ? (double)lean_unbox(m) : (double)nat_to_u64(m);
    uint64_t k = lean_is_scalar(e) ? (uint64_t)lean_unbox(e) : nat_to_u64(e);
    double p = 1.0, b = 10.0;
    if (k > 400) k = 400;
    while (k > 0) { if (k & 1u) p *= b; b *= b; k >>= 1; }
    return sign ? v / p : v * p;
}

/* Minimal Init stub: prevents pulling 400KB of Init.Data.Format / IO.FS / Repr */
LEAN_EXPORT lean_object * initialize_Init(uint8_t builtin) {
    (void)builtin;
    if (l_FloatArray_empty == NULL) {
        l_FloatArray_empty = lean_alloc_sarray(sizeof(double), 0, 0);
        lean_mark_persistent(l_FloatArray_empty);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/* =========================================================================
 * Float math (wasm has native f64 sqrt/floor/ceil/trunc/nearest/abs) and
 * compact number formatting (at most 3 decimals, trailing zeros dropped).
 * ========================================================================= */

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
    if (v > 9.0e15) { /* out of fixed-point range */
        const char * s = "Infinity"; while (*s) buf[n++] = *s++; return n;
    }
    uint64_t scaled = (uint64_t)(v * 1000.0 + 0.5);
    uint64_t ip = scaled / 1000u;
    uint32_t fp = (uint32_t)(scaled % 1000u);
    char tmp[24]; size_t t = 0;
    do { tmp[t++] = (char)('0' + (ip % 10u)); ip /= 10u; } while (ip > 0);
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

/* `s ++ toString v`, in place when `s` is exclusive. */
LEAN_EXPORT lean_obj_res shief_str_append_num(lean_obj_arg s, double v) {
    char buf[48];
    size_t n = fmt_num(buf, v);
    lean_object * t = lean_mk_string_unchecked(buf, n, n);
    lean_object * r = lean_string_append(s, t);
    lean_dec(t);
    return r;
}

/* Nat → Float (`Float.ofNat`, used by `0`/`1` Float literals) and `Float.scaleB`
   (used by `Float.ofScientific` for decimal literals). */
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
