#define lean_inc           lean_inc_upstream
#define lean_dec           lean_dec_upstream
#define lean_inc_n         lean_inc_n_upstream
#define lean_inc_ref       lean_inc_ref_upstream
#define lean_dec_ref       lean_dec_ref_upstream
#define lean_inc_ref_n     lean_inc_ref_n_upstream
#define lean_dec_ref_known lean_dec_ref_known_upstream
#define lean_del_object    lean_del_object_upstream
#define lean_alloc_ctor    lean_alloc_ctor_upstream
#define lean_alloc_closure lean_alloc_closure_upstream
#define lean_alloc_array   lean_alloc_array_upstream
#define lean_array_uget    lean_array_uget_upstream
#define lean_array_uset    lean_array_uset_upstream
#define lean_array_fget    lean_array_fget_upstream
#define lean_array_fset    lean_array_fset_upstream
#define lean_box_uint32                    lean_box_uint32_upstream
#define lean_box_uint64                    lean_box_uint64_upstream
#define lean_box_usize                     lean_box_usize_upstream
#define lean_box_float                     lean_box_float_upstream
#define lean_obj_once                      lean_obj_once_upstream
#define lean_mk_empty_array_with_capacity  lean_mk_empty_array_with_capacity_upstream
#define lean_array_pop                     lean_array_pop_upstream
#define lean_array_swap                    lean_array_swap_upstream
#define lean_string_dec_eq                 lean_string_dec_eq_upstream
#define lean_string_eq                     lean_string_eq_upstream
#define lean_uint32_to_nat                 lean_uint32_to_nat_upstream
#define lean_uint32_of_nat                 lean_uint32_of_nat_upstream
#define lean_usize_of_nat                  lean_usize_of_nat_upstream
#define lean_nat_add                       lean_nat_add_upstream
#define lean_nat_sub                       lean_nat_sub_upstream
#define lean_nat_dec_lt                    lean_nat_dec_lt_upstream
#define lean_nat_dec_le                    lean_nat_dec_le_upstream
#define lean_nat_dec_eq                    lean_nat_dec_eq_upstream
#include <lean/lean.h>
#undef lean_inc
#undef lean_dec
#undef lean_inc_n
#undef lean_inc_ref
#undef lean_dec_ref
#undef lean_inc_ref_n
#undef lean_dec_ref_known
#undef lean_del_object
#undef lean_alloc_ctor
#undef lean_alloc_closure
#undef lean_alloc_array
#undef lean_array_uget
#undef lean_array_uset
#undef lean_array_fget
#undef lean_array_fset
#undef lean_box_uint32
#undef lean_box_uint64
#undef lean_box_usize
#undef lean_box_float
#undef lean_obj_once
#undef lean_mk_empty_array_with_capacity
#undef lean_array_pop
#undef lean_array_swap
#undef lean_string_dec_eq
#undef lean_string_eq
#undef lean_uint32_to_nat
#undef lean_uint32_of_nat
#undef lean_usize_of_nat
#undef lean_nat_add
#undef lean_nat_sub
#undef lean_nat_dec_lt
#undef lean_nat_dec_le
#undef lean_nat_dec_eq

LEAN_EXPORT __attribute__((noinline)) void lean_inc(lean_object * o);
LEAN_EXPORT __attribute__((noinline)) void lean_dec(lean_object * o);
LEAN_EXPORT __attribute__((noinline)) void lean_inc_n(lean_object * o, size_t n);
LEAN_EXPORT __attribute__((noinline)) void lean_inc_ref(lean_object * o);
LEAN_EXPORT __attribute__((noinline)) void lean_dec_ref(lean_object * o);
LEAN_EXPORT __attribute__((noinline)) void lean_inc_ref_n(lean_object * o, size_t n);
LEAN_EXPORT __attribute__((noinline)) void lean_del_object(lean_object * o);
LEAN_EXPORT __attribute__((noinline)) lean_object * lean_alloc_ctor(unsigned tag, unsigned num_objs, unsigned scalar_sz);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res lean_alloc_closure(void * fun, unsigned arity, unsigned num_fixed);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res lean_alloc_array(size_t size, size_t capacity);
LEAN_EXPORT __attribute__((noinline)) lean_object * lean_array_uget(b_lean_obj_arg a, size_t i);
LEAN_EXPORT __attribute__((noinline)) lean_object * lean_array_uset(lean_obj_arg a, size_t i, lean_obj_arg v);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res lean_array_fget(b_lean_obj_arg a, b_lean_obj_arg i);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res lean_array_fset(lean_obj_arg a, b_lean_obj_arg i, lean_obj_arg v);
LEAN_EXPORT __attribute__((noinline)) lean_object * lean_mk_empty_array_with_capacity(b_lean_obj_arg capacity);
LEAN_EXPORT __attribute__((noinline)) lean_object * lean_array_pop(lean_obj_arg a);
LEAN_EXPORT __attribute__((noinline)) lean_object * lean_array_swap(lean_obj_arg a, b_lean_obj_arg i, b_lean_obj_arg j);
LEAN_EXPORT __attribute__((noinline)) uint8_t lean_string_dec_eq(b_lean_obj_arg s1, b_lean_obj_arg s2);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res lean_uint32_to_nat(uint32_t a);
LEAN_EXPORT __attribute__((noinline)) uint32_t lean_uint32_of_nat(b_lean_obj_arg a);
LEAN_EXPORT __attribute__((noinline)) size_t lean_usize_of_nat(b_lean_obj_arg a);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res lean_nat_add(b_lean_obj_arg a1, b_lean_obj_arg a2);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res lean_nat_sub(b_lean_obj_arg a1, b_lean_obj_arg a2);
LEAN_EXPORT __attribute__((noinline)) uint8_t lean_nat_dec_lt(b_lean_obj_arg a1, b_lean_obj_arg a2);
LEAN_EXPORT __attribute__((noinline)) uint8_t lean_nat_dec_le(b_lean_obj_arg a1, b_lean_obj_arg a2);
LEAN_EXPORT __attribute__((noinline)) uint8_t lean_nat_dec_eq(b_lean_obj_arg a1, b_lean_obj_arg a2);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res lean_box_uint32(uint32_t v);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res lean_box_uint64(uint64_t v);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res lean_box_usize(size_t v);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res lean_box_float(double v);
LEAN_EXPORT __attribute__((noinline)) lean_object * lean_obj_once(lean_object ** loc, lean_once_cell_t * tok, lean_object * (*init)(void));

static inline void lean_dec_ref_known(lean_object * o, unsigned objs) { (void)objs; lean_dec_ref(o); }
static inline bool lean_string_eq(b_lean_obj_arg s1, b_lean_obj_arg s2) { return lean_string_dec_eq(s1, s2) != 0; }

static inline uint8_t shief_ptr_eq(b_lean_obj_arg a, b_lean_obj_arg b) { return a == b; }

static inline __attribute__((always_inline)) void shief_copy(void * dst, const void * src, size_t n) {
    if (n > 64u) { __builtin_memcpy(dst, src, n); return; }
    unsigned char * d = (unsigned char *)dst;
    const unsigned char * s = (const unsigned char *)src;
    while (n >= 8u) { uint64_t x; __builtin_memcpy(&x, s, 8); __builtin_memcpy(d, &x, 8); d += 8; s += 8; n -= 8u; }
    while (n > 0u) { *d++ = *s++; n--; }
}

