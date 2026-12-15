// Lean compiler output
// Module: Fitch
// Imports: public import Init public meta import Init public import Fitch.Basico public import Fitch.Kripke public import Fitch.General public import Fitch.Contramodelos public import Fitch.Salidas public import Fitch.Venganzas public import Fitch.Estable public import Fitch.Paraconsistente public import Fitch.Agentes public import Fitch.Idealizacion public import Fitch.Cierre public import Fitch.TennantSintactico public import Fitch.ParaconsistenteMaterial public import Fitch.LPMaterial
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
lean_object* initialize_fitch_Fitch_Basico(uint8_t builtin);
lean_object* initialize_fitch_Fitch_Kripke(uint8_t builtin);
lean_object* initialize_fitch_Fitch_General(uint8_t builtin);
lean_object* initialize_fitch_Fitch_Contramodelos(uint8_t builtin);
lean_object* initialize_fitch_Fitch_Salidas(uint8_t builtin);
lean_object* initialize_fitch_Fitch_Venganzas(uint8_t builtin);
lean_object* initialize_fitch_Fitch_Estable(uint8_t builtin);
lean_object* initialize_fitch_Fitch_Paraconsistente(uint8_t builtin);
lean_object* initialize_fitch_Fitch_Agentes(uint8_t builtin);
lean_object* initialize_fitch_Fitch_Idealizacion(uint8_t builtin);
lean_object* initialize_fitch_Fitch_Cierre(uint8_t builtin);
lean_object* initialize_fitch_Fitch_TennantSintactico(uint8_t builtin);
lean_object* initialize_fitch_Fitch_ParaconsistenteMaterial(uint8_t builtin);
lean_object* initialize_fitch_Fitch_LPMaterial(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_fitch_Fitch(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_fitch_Fitch_Basico(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_fitch_Fitch_Kripke(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_fitch_Fitch_General(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_fitch_Fitch_Contramodelos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_fitch_Fitch_Salidas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_fitch_Fitch_Venganzas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_fitch_Fitch_Estable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_fitch_Fitch_Paraconsistente(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_fitch_Fitch_Agentes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_fitch_Fitch_Idealizacion(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_fitch_Fitch_Cierre(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_fitch_Fitch_TennantSintactico(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_fitch_Fitch_ParaconsistenteMaterial(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_fitch_Fitch_LPMaterial(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
