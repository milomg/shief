// Force-included (`-include`) ahead of every C unit of a wasm build.
//
// lean.h inlines its refcount ops, multi-threaded paths included, at every call site, and those
// copies are most of the generated code. Here they become calls into single-threaded versions
// defined in libleanrt_web.c: on wasm `lean_mark_mt` is a no-op, so a count is either positive or
// 0 (persistent), and 2^31 references would need more memory than wasm32 can address, so it never
// overflows. lean.h is `#pragma once`, so the generated `#include <lean/lean.h>` that follows is
// a no-op; inside lean.h its own helpers keep the upstream inline versions under these names.
#define lean_inc       lean_inc_upstream
#define lean_dec       lean_dec_upstream
#define lean_inc_n     lean_inc_n_upstream
#define lean_inc_ref   lean_inc_ref_upstream
#define lean_dec_ref   lean_dec_ref_upstream
#define lean_inc_ref_n lean_inc_ref_n_upstream
#include <lean/lean.h>
#undef lean_inc
#undef lean_dec
#undef lean_inc_n
#undef lean_inc_ref
#undef lean_dec_ref
#undef lean_inc_ref_n

LEAN_EXPORT __attribute__((noinline)) void lean_inc(lean_object * o);
LEAN_EXPORT __attribute__((noinline)) void lean_dec(lean_object * o);
LEAN_EXPORT __attribute__((noinline)) void lean_inc_n(lean_object * o, size_t n);
LEAN_EXPORT __attribute__((noinline)) void lean_inc_ref(lean_object * o);
LEAN_EXPORT __attribute__((noinline)) void lean_dec_ref(lean_object * o);
LEAN_EXPORT __attribute__((noinline)) void lean_inc_ref_n(lean_object * o, size_t n);
