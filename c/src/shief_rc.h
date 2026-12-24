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
#define lean_obj_tag                       lean_obj_tag_upstream
#define lean_is_exclusive                  lean_is_exclusive_upstream
#define lean_string_utf8_byte_size         lean_string_utf8_byte_size_upstream
#define lean_array_fget_borrowed           lean_array_fget_borrowed_upstream
#define lean_string_utf8_next_fast         lean_string_utf8_next_fast_upstream
#define lean_io_result_mk_ok               lean_io_result_mk_ok_upstream
#define lean_box                           lean_box_upstream
#define lean_array_get_size                lean_array_get_size_upstream
#define lean_array_uget_borrowed           lean_array_uget_borrowed_upstream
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
#undef lean_obj_tag
#undef lean_is_exclusive
#undef lean_string_utf8_byte_size
#undef lean_array_fget_borrowed
#undef lean_string_utf8_next_fast
#undef lean_io_result_mk_ok
#undef lean_box
#undef lean_array_get_size
#undef lean_array_uget_borrowed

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
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_once(lean_object ** loc, lean_object * (*init)(void));
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_cstr(const char * s);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_cclos(void * fun, unsigned ar);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_f1(void * fun);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_f2(void * fun);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_f3(void * fun);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_f4(void * fun);
LEAN_EXPORT __attribute__((noinline)) unsigned lean_obj_tag(lean_object * o);
LEAN_EXPORT __attribute__((noinline)) bool lean_is_exclusive(lean_object * o);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res lean_string_utf8_byte_size(b_lean_obj_arg s);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res lean_array_get_size(b_lean_obj_arg a);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res lean_array_uget_borrowed(b_lean_obj_arg a, size_t i);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res lean_array_fget_borrowed(b_lean_obj_arg a, b_lean_obj_arg i);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res lean_string_utf8_next_fast(b_lean_obj_arg s, b_lean_obj_arg i);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_check_io(lean_object * res);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_persist_val(lean_object * o);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_box(size_t n);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_msome(lean_object ** slot, lean_object * a);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_mc1(lean_object ** slot, lean_object * a);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_mc2(lean_object ** slot, lean_object * a, lean_object * b);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_mc3(lean_object ** slot, lean_object * a, lean_object * b, lean_object * c);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_mc4(lean_object ** slot, lean_object * a, lean_object * b, lean_object * c, lean_object * d);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_mctor1(lean_object ** slot, unsigned tag, lean_object * a);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_mctor2(lean_object ** slot, unsigned tag, lean_object * a, lean_object * b);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_mctor3(lean_object ** slot, unsigned tag, lean_object * a, lean_object * b, lean_object * c);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_mctor4(lean_object ** slot, unsigned tag, lean_object * a, lean_object * b, lean_object * c, lean_object * d);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_mclos1(lean_object ** slot, void * fn, unsigned ar, lean_object * a);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_mclos2(lean_object ** slot, void * fn, unsigned ar, lean_object * a, lean_object * b);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_mclos3(lean_object ** slot, void * fn, unsigned ar, lean_object * a, lean_object * b, lean_object * c);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_mclos4(lean_object ** slot, void * fn, unsigned ar, lean_object * a, lean_object * b, lean_object * c, lean_object * d);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_arr1(lean_object * a);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_arr2(lean_object * a, lean_object * b);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_arr3(lean_object * a, lean_object * b, lean_object * c);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_arr4(lean_object * a, lean_object * b, lean_object * c, lean_object * d);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_marr1(lean_object ** slot, lean_object * a);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_marr2(lean_object ** slot, lean_object * a, lean_object * b);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_marr3(lean_object ** slot, lean_object * a, lean_object * b, lean_object * c);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_marr4(lean_object ** slot, lean_object * a, lean_object * b, lean_object * c, lean_object * d);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_s8_1(unsigned tag, uint32_t lo, uint32_t hi, lean_object * a);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_s8_2(unsigned tag, uint32_t lo, uint32_t hi, lean_object * a, lean_object * b);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_s8_4(unsigned tag, uint32_t lo, uint32_t hi, lean_object * a, lean_object * b, lean_object * c, lean_object * d);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_s8_5(unsigned tag, uint32_t lo, uint32_t hi, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_ms8_1(lean_object ** slot, unsigned tag, uint32_t lo, uint32_t hi, lean_object * a);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_ms8_2(lean_object ** slot, unsigned tag, uint32_t lo, uint32_t hi, lean_object * a, lean_object * b);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_ms8_4(lean_object ** slot, unsigned tag, uint32_t lo, uint32_t hi, lean_object * a, lean_object * b, lean_object * c, lean_object * d);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_ms8_5(lean_object ** slot, unsigned tag, uint32_t lo, uint32_t hi, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e);

LEAN_EXPORT __attribute__((noinline)) lean_object * shief_some(lean_object * a);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_c1(lean_object * a);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_c2(lean_object * a, lean_object * b);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_c3(lean_object * a, lean_object * b, lean_object * c);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_c4(lean_object * a, lean_object * b, lean_object * c, lean_object * d);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_c5(lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_c6(lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e, lean_object * f);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_ctor1(unsigned tag, lean_object * a);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_ctor2(unsigned tag, lean_object * a, lean_object * b);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_ctor3(unsigned tag, lean_object * a, lean_object * b, lean_object * c);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_ctor4(unsigned tag, lean_object * a, lean_object * b, lean_object * c, lean_object * d);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_ctor5(unsigned tag, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_ctor6(unsigned tag, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e, lean_object * f);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_ctors1(unsigned tag, unsigned sc, lean_object * a);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_ctors2(unsigned tag, unsigned sc, lean_object * a, lean_object * b);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_ctors3(unsigned tag, unsigned sc, lean_object * a, lean_object * b, lean_object * c);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_ctors4(unsigned tag, unsigned sc, lean_object * a, lean_object * b, lean_object * c, lean_object * d);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_ctors5(unsigned tag, unsigned sc, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e);
LEAN_EXPORT __attribute__((noinline)) lean_object * shief_ctors6(unsigned tag, unsigned sc, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e, lean_object * f);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res shief_clos1(void * fun, unsigned ar, lean_object * a);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res shief_clos2(void * fun, unsigned ar, lean_object * a, lean_object * b);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res shief_clos3(void * fun, unsigned ar, lean_object * a, lean_object * b, lean_object * c);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res shief_clos4(void * fun, unsigned ar, lean_object * a, lean_object * b, lean_object * c, lean_object * d);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res shief_clos5(void * fun, unsigned ar, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res shief_clos6(void * fun, unsigned ar, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e, lean_object * f);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res shief_clos7(void * fun, unsigned ar, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e, lean_object * f, lean_object * g);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res shief_clos8(void * fun, unsigned ar, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e, lean_object * f, lean_object * g, lean_object * h);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res shief_push2(lean_obj_arg a, lean_obj_arg x, lean_obj_arg y);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res shief_push3(lean_obj_arg a, lean_obj_arg x, lean_obj_arg y, lean_obj_arg z);
LEAN_EXPORT __attribute__((noinline)) lean_obj_res shief_push4(lean_obj_arg a, lean_obj_arg x, lean_obj_arg y, lean_obj_arg z, lean_obj_arg w);
LEAN_EXPORT __attribute__((noinline)) void shief_set2(lean_object * o, unsigned off, lean_object * a, lean_object * b);
LEAN_EXPORT __attribute__((noinline)) void shief_set3(lean_object * o, unsigned off, lean_object * a, lean_object * b, lean_object * c);
LEAN_EXPORT __attribute__((noinline)) void shief_set4(lean_object * o, unsigned off, lean_object * a, lean_object * b, lean_object * c, lean_object * d);
LEAN_EXPORT __attribute__((noinline)) void shief_set5(lean_object * o, unsigned off, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e);
LEAN_EXPORT __attribute__((noinline)) void shief_set6(lean_object * o, unsigned off, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e, lean_object * f);
LEAN_EXPORT __attribute__((noinline)) void shief_cset2(lean_object * o, unsigned off, lean_object * a, lean_object * b);
LEAN_EXPORT __attribute__((noinline)) void shief_cset3(lean_object * o, unsigned off, lean_object * a, lean_object * b, lean_object * c);
LEAN_EXPORT __attribute__((noinline)) void shief_cset4(lean_object * o, unsigned off, lean_object * a, lean_object * b, lean_object * c, lean_object * d);
LEAN_EXPORT __attribute__((noinline)) void shief_cset5(lean_object * o, unsigned off, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e);
LEAN_EXPORT __attribute__((noinline)) void shief_cset6(lean_object * o, unsigned off, lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e, lean_object * f);
LEAN_EXPORT __attribute__((noinline)) void shief_dec2(lean_object * a, lean_object * b);
LEAN_EXPORT __attribute__((noinline)) void shief_dec3(lean_object * a, lean_object * b, lean_object * c);
LEAN_EXPORT __attribute__((noinline)) void shief_dec4(lean_object * a, lean_object * b, lean_object * c, lean_object * d);
LEAN_EXPORT __attribute__((noinline)) void shief_dec5(lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e);
LEAN_EXPORT __attribute__((noinline)) void shief_dec6(lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e, lean_object * f);
LEAN_EXPORT __attribute__((noinline)) void shief_dec_ref2(lean_object * a, lean_object * b);
LEAN_EXPORT __attribute__((noinline)) void shief_dec_ref3(lean_object * a, lean_object * b, lean_object * c);
LEAN_EXPORT __attribute__((noinline)) void shief_dec_ref4(lean_object * a, lean_object * b, lean_object * c, lean_object * d);
LEAN_EXPORT __attribute__((noinline)) void shief_inc2(lean_object * a, lean_object * b);
LEAN_EXPORT __attribute__((noinline)) void shief_inc3(lean_object * a, lean_object * b, lean_object * c);
LEAN_EXPORT __attribute__((noinline)) void shief_inc4(lean_object * a, lean_object * b, lean_object * c, lean_object * d);
LEAN_EXPORT __attribute__((noinline)) void shief_inc5(lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e);
LEAN_EXPORT __attribute__((noinline)) void shief_inc6(lean_object * a, lean_object * b, lean_object * c, lean_object * d, lean_object * e, lean_object * f);
LEAN_EXPORT __attribute__((noinline)) void shief_inc_ref2(lean_object * a, lean_object * b);
LEAN_EXPORT __attribute__((noinline)) void shief_inc_ref3(lean_object * a, lean_object * b, lean_object * c);
LEAN_EXPORT __attribute__((noinline)) void shief_inc_ref4(lean_object * a, lean_object * b, lean_object * c, lean_object * d);

#define lean_obj_once(loc, tok, init) shief_once((loc), (init))
#define lean_io_result_mk_ok(a) shief_c1((a))
#define lean_box(n) (__builtin_constant_p(n) ? (lean_object*)(((size_t)(n) << 1) | 1u) : shief_box((size_t)(n)))

static inline void lean_dec_ref_known(lean_object * o, unsigned objs) { (void)objs; lean_dec_ref(o); }
static inline bool lean_string_eq(b_lean_obj_arg s1, b_lean_obj_arg s2) { return lean_string_dec_eq(s1, s2) != 0; }

static inline uint8_t shief_ptr_eq(b_lean_obj_arg a, b_lean_obj_arg b) { return a == b; }

LEAN_EXPORT __attribute__((noinline)) void shief_copy(void * dst, const void * src, size_t n);

