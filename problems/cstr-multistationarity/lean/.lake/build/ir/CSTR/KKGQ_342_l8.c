// Lean compiler output
// Module: CSTR.KKGQ_342_l8
// Imports: public import Init public meta import Init public import CSTR.Field public import CSTR.KKGQ_342_l1 public import CSTR.KKGQ_342_l2 public import CSTR.KKGQ_342_l3 public import CSTR.KKGQ_342_l4 public import CSTR.KKGQ_342_l5 public import CSTR.KKGQ_342_l6 public import CSTR.KKGQ_342_l7
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_cstr_CSTR_Field(uint8_t builtin);
lean_object* initialize_cstr_CSTR_KKGQ__342__l1(uint8_t builtin);
lean_object* initialize_cstr_CSTR_KKGQ__342__l2(uint8_t builtin);
lean_object* initialize_cstr_CSTR_KKGQ__342__l3(uint8_t builtin);
lean_object* initialize_cstr_CSTR_KKGQ__342__l4(uint8_t builtin);
lean_object* initialize_cstr_CSTR_KKGQ__342__l5(uint8_t builtin);
lean_object* initialize_cstr_CSTR_KKGQ__342__l6(uint8_t builtin);
lean_object* initialize_cstr_CSTR_KKGQ__342__l7(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_cstr_CSTR_KKGQ__342__l8(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_cstr_CSTR_Field(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_cstr_CSTR_KKGQ__342__l1(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_cstr_CSTR_KKGQ__342__l2(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_cstr_CSTR_KKGQ__342__l3(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_cstr_CSTR_KKGQ__342__l4(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_cstr_CSTR_KKGQ__342__l5(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_cstr_CSTR_KKGQ__342__l6(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_cstr_CSTR_KKGQ__342__l7(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
