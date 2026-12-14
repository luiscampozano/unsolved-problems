// Lean compiler output
// Module: Fitch.Salidas
// Imports: public import Init public meta import Init public import Fitch.Kripke public import Fitch.General public import Fitch.Contramodelos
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_List_getD___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_List_finRange(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lp_fitch_Fitch_Contramodelos_Modelo_k(lean_object*, lean_object*);
lean_object* lp_fitch_Fitch_Contramodelos_Modelo_neg(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lp_fitch_Fitch_Contramodelos_Modelo_todos(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_noTodoDecidido___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_noTodoDecidido___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_noTodoDecidido(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_noTodoDecidido___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_rK(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_rK___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_rM(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_rM___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_List_all___at___00Fitch_Salidas_kF_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_List_all___at___00Fitch_Salidas_kF_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_fitch_Fitch_Salidas_kF___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_fitch_Fitch_Salidas_kF___closed__0;
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_kF(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_kF___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_List_any___at___00Fitch_Salidas_diaF_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_List_any___at___00Fitch_Salidas_diaF_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_diaF(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_diaF___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_conjF(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_conjF___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_negF(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_negF___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_deLista(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_deLista___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_List_all___at___00Fitch_Salidas_eqF_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_List_all___at___00Fitch_Salidas_eqF_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_eqF(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_eqF___boxed(lean_object*, lean_object*);
static const lean_ctor_object lp_fitch_Fitch_Salidas_dominioP___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_fitch_Fitch_Salidas_dominioP___closed__0 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__0_value;
static const lean_ctor_object lp_fitch_Fitch_Salidas_dominioP___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__0_value)}};
static const lean_object* lp_fitch_Fitch_Salidas_dominioP___closed__1 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__1_value;
static const lean_ctor_object lp_fitch_Fitch_Salidas_dominioP___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__1_value)}};
static const lean_object* lp_fitch_Fitch_Salidas_dominioP___closed__2 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__2_value;
static const lean_closure_object lp_fitch_Fitch_Salidas_dominioP___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_fitch_Fitch_Salidas_deLista___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__2_value)} };
static const lean_object* lp_fitch_Fitch_Salidas_dominioP___closed__3 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__3_value;
static const lean_ctor_object lp_fitch_Fitch_Salidas_dominioP___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_fitch_Fitch_Salidas_dominioP___closed__4 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__4_value;
static const lean_ctor_object lp_fitch_Fitch_Salidas_dominioP___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__4_value)}};
static const lean_object* lp_fitch_Fitch_Salidas_dominioP___closed__5 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__5_value;
static const lean_ctor_object lp_fitch_Fitch_Salidas_dominioP___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__5_value)}};
static const lean_object* lp_fitch_Fitch_Salidas_dominioP___closed__6 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__6_value;
static const lean_closure_object lp_fitch_Fitch_Salidas_dominioP___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_fitch_Fitch_Salidas_deLista___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__6_value)} };
static const lean_object* lp_fitch_Fitch_Salidas_dominioP___closed__7 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__7_value;
static const lean_ctor_object lp_fitch_Fitch_Salidas_dominioP___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__1_value)}};
static const lean_object* lp_fitch_Fitch_Salidas_dominioP___closed__8 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__8_value;
static const lean_closure_object lp_fitch_Fitch_Salidas_dominioP___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_fitch_Fitch_Salidas_deLista___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__8_value)} };
static const lean_object* lp_fitch_Fitch_Salidas_dominioP___closed__9 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__9_value;
static const lean_ctor_object lp_fitch_Fitch_Salidas_dominioP___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__5_value)}};
static const lean_object* lp_fitch_Fitch_Salidas_dominioP___closed__10 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__10_value;
static const lean_closure_object lp_fitch_Fitch_Salidas_dominioP___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_fitch_Fitch_Salidas_deLista___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__10_value)} };
static const lean_object* lp_fitch_Fitch_Salidas_dominioP___closed__11 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__11_value;
static const lean_ctor_object lp_fitch_Fitch_Salidas_dominioP___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__11_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_fitch_Fitch_Salidas_dominioP___closed__12 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__12_value;
static const lean_ctor_object lp_fitch_Fitch_Salidas_dominioP___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__9_value),((lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__12_value)}};
static const lean_object* lp_fitch_Fitch_Salidas_dominioP___closed__13 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__13_value;
static const lean_ctor_object lp_fitch_Fitch_Salidas_dominioP___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__7_value),((lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__13_value)}};
static const lean_object* lp_fitch_Fitch_Salidas_dominioP___closed__14 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__14_value;
static const lean_ctor_object lp_fitch_Fitch_Salidas_dominioP___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__3_value),((lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__14_value)}};
static const lean_object* lp_fitch_Fitch_Salidas_dominioP___closed__15 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__15_value;
LEAN_EXPORT const lean_object* lp_fitch_Fitch_Salidas_dominioP = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__15_value;
LEAN_EXPORT uint8_t lp_fitch_List_any___at___00Fitch_Salidas_enP_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_List_any___at___00Fitch_Salidas_enP_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_enP(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_enP___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_pF(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_pF___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_s0;
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_rK2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_rK2___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_rM2___redArg(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_rM2___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_rM2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_rM2___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_List_all___at___00Fitch_Salidas_kG_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_List_all___at___00Fitch_Salidas_kG_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_kG(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_kG___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_List_any___at___00Fitch_Salidas_diaG_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_List_any___at___00Fitch_Salidas_diaG_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_diaG(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_diaG___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_List_any___at___00Fitch_Salidas_diaG_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_List_any___at___00Fitch_Salidas_diaG_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object lp_fitch_Fitch_Salidas_dominioG___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__0_value)}};
static const lean_object* lp_fitch_Fitch_Salidas_dominioG___closed__0 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioG___closed__0_value;
static const lean_ctor_object lp_fitch_Fitch_Salidas_dominioG___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Salidas_dominioG___closed__0_value)}};
static const lean_object* lp_fitch_Fitch_Salidas_dominioG___closed__1 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioG___closed__1_value;
static const lean_closure_object lp_fitch_Fitch_Salidas_dominioG___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_fitch_Fitch_Salidas_deLista___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&lp_fitch_Fitch_Salidas_dominioG___closed__1_value)} };
static const lean_object* lp_fitch_Fitch_Salidas_dominioG___closed__2 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioG___closed__2_value;
static const lean_ctor_object lp_fitch_Fitch_Salidas_dominioG___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__4_value)}};
static const lean_object* lp_fitch_Fitch_Salidas_dominioG___closed__3 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioG___closed__3_value;
static const lean_ctor_object lp_fitch_Fitch_Salidas_dominioG___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Salidas_dominioG___closed__3_value)}};
static const lean_object* lp_fitch_Fitch_Salidas_dominioG___closed__4 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioG___closed__4_value;
static const lean_closure_object lp_fitch_Fitch_Salidas_dominioG___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_fitch_Fitch_Salidas_deLista___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&lp_fitch_Fitch_Salidas_dominioG___closed__4_value)} };
static const lean_object* lp_fitch_Fitch_Salidas_dominioG___closed__5 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioG___closed__5_value;
static const lean_ctor_object lp_fitch_Fitch_Salidas_dominioG___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_fitch_Fitch_Salidas_dominioG___closed__5_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_fitch_Fitch_Salidas_dominioG___closed__6 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioG___closed__6_value;
static const lean_ctor_object lp_fitch_Fitch_Salidas_dominioG___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__11_value),((lean_object*)&lp_fitch_Fitch_Salidas_dominioG___closed__6_value)}};
static const lean_object* lp_fitch_Fitch_Salidas_dominioG___closed__7 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioG___closed__7_value;
static const lean_ctor_object lp_fitch_Fitch_Salidas_dominioG___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_fitch_Fitch_Salidas_dominioP___closed__9_value),((lean_object*)&lp_fitch_Fitch_Salidas_dominioG___closed__7_value)}};
static const lean_object* lp_fitch_Fitch_Salidas_dominioG___closed__8 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioG___closed__8_value;
static const lean_ctor_object lp_fitch_Fitch_Salidas_dominioG___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_fitch_Fitch_Salidas_dominioG___closed__2_value),((lean_object*)&lp_fitch_Fitch_Salidas_dominioG___closed__8_value)}};
static const lean_object* lp_fitch_Fitch_Salidas_dominioG___closed__9 = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioG___closed__9_value;
LEAN_EXPORT const lean_object* lp_fitch_Fitch_Salidas_dominioG = (const lean_object*)&lp_fitch_Fitch_Salidas_dominioG___closed__9_value;
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_enG(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_enG___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_noTodoDecidido___lam__0(lean_object* v_m_1_, lean_object* v_x_2_){
_start:
{
lean_object* v___y_4_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; uint8_t v___x_12_; 
lean_inc(v_x_2_);
v___x_9_ = lp_fitch_Fitch_Contramodelos_Modelo_k(v_m_1_, v_x_2_);
v___x_10_ = lp_fitch_Fitch_Contramodelos_Modelo_neg(v_m_1_, v_x_2_);
lean_dec(v_x_2_);
v___x_11_ = lp_fitch_Fitch_Contramodelos_Modelo_k(v_m_1_, v___x_10_);
v___x_12_ = lean_nat_dec_le(v___x_9_, v___x_11_);
if (v___x_12_ == 0)
{
lean_dec(v___x_11_);
v___y_4_ = v___x_9_;
goto v___jp_3_;
}
else
{
lean_dec(v___x_9_);
v___y_4_ = v___x_11_;
goto v___jp_3_;
}
v___jp_3_:
{
lean_object* v_N_5_; lean_object* v___x_6_; lean_object* v___x_7_; uint8_t v___x_8_; 
v_N_5_ = lean_ctor_get(v_m_1_, 0);
v___x_6_ = lean_unsigned_to_nat(1u);
v___x_7_ = lean_nat_sub(v_N_5_, v___x_6_);
v___x_8_ = lean_nat_dec_eq(v___y_4_, v___x_7_);
lean_dec(v___x_7_);
lean_dec(v___y_4_);
return v___x_8_;
}
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_noTodoDecidido___lam__0___boxed(lean_object* v_m_13_, lean_object* v_x_14_){
_start:
{
uint8_t v_res_15_; lean_object* v_r_16_; 
v_res_15_ = lp_fitch_Fitch_Salidas_noTodoDecidido___lam__0(v_m_13_, v_x_14_);
lean_dec_ref(v_m_13_);
v_r_16_ = lean_box(v_res_15_);
return v_r_16_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_noTodoDecidido(lean_object* v_m_17_){
_start:
{
lean_object* v___f_18_; uint8_t v___x_19_; 
lean_inc_ref(v_m_17_);
v___f_18_ = lean_alloc_closure((void*)(lp_fitch_Fitch_Salidas_noTodoDecidido___lam__0___boxed), 2, 1);
lean_closure_set(v___f_18_, 0, v_m_17_);
v___x_19_ = lp_fitch_Fitch_Contramodelos_Modelo_todos(v_m_17_, v___f_18_);
if (v___x_19_ == 0)
{
uint8_t v___x_20_; 
v___x_20_ = 1;
return v___x_20_;
}
else
{
uint8_t v___x_21_; 
v___x_21_ = 0;
return v___x_21_;
}
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_noTodoDecidido___boxed(lean_object* v_m_22_){
_start:
{
uint8_t v_res_23_; lean_object* v_r_24_; 
v_res_23_ = lp_fitch_Fitch_Salidas_noTodoDecidido(v_m_22_);
v_r_24_ = lean_box(v_res_23_);
return v_r_24_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_rK(lean_object* v_a_25_, lean_object* v_b_26_){
_start:
{
uint8_t v___x_27_; 
v___x_27_ = lean_nat_dec_eq(v_a_25_, v_b_26_);
if (v___x_27_ == 0)
{
lean_object* v___x_28_; uint8_t v___x_29_; 
v___x_28_ = lean_unsigned_to_nat(0u);
v___x_29_ = lean_nat_dec_eq(v_a_25_, v___x_28_);
if (v___x_29_ == 0)
{
return v___x_29_;
}
else
{
uint8_t v___x_30_; 
v___x_30_ = lean_nat_dec_eq(v_b_26_, v___x_28_);
if (v___x_30_ == 0)
{
return v___x_29_;
}
else
{
return v___x_27_;
}
}
}
else
{
return v___x_27_;
}
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_rK___boxed(lean_object* v_a_31_, lean_object* v_b_32_){
_start:
{
uint8_t v_res_33_; lean_object* v_r_34_; 
v_res_33_ = lp_fitch_Fitch_Salidas_rK(v_a_31_, v_b_32_);
lean_dec(v_b_32_);
lean_dec(v_a_31_);
v_r_34_ = lean_box(v_res_33_);
return v_r_34_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_rM(lean_object* v_a_35_, lean_object* v_b_36_){
_start:
{
lean_object* v___x_37_; uint8_t v___x_38_; 
v___x_37_ = lean_unsigned_to_nat(0u);
v___x_38_ = lean_nat_dec_eq(v_a_35_, v___x_37_);
if (v___x_38_ == 0)
{
return v___x_38_;
}
else
{
uint8_t v___x_39_; 
v___x_39_ = lean_nat_dec_eq(v_b_36_, v___x_37_);
if (v___x_39_ == 0)
{
return v___x_38_;
}
else
{
uint8_t v___x_40_; 
v___x_40_ = 0;
return v___x_40_;
}
}
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_rM___boxed(lean_object* v_a_41_, lean_object* v_b_42_){
_start:
{
uint8_t v_res_43_; lean_object* v_r_44_; 
v_res_43_ = lp_fitch_Fitch_Salidas_rM(v_a_41_, v_b_42_);
lean_dec(v_b_42_);
lean_dec(v_a_41_);
v_r_44_ = lean_box(v_res_43_);
return v_r_44_;
}
}
LEAN_EXPORT uint8_t lp_fitch_List_all___at___00Fitch_Salidas_kF_spec__0(lean_object* v_a_45_, lean_object* v_p_46_, lean_object* v_x_47_){
_start:
{
if (lean_obj_tag(v_x_47_) == 0)
{
uint8_t v___x_48_; 
lean_dec_ref(v_p_46_);
v___x_48_ = 1;
return v___x_48_;
}
else
{
lean_object* v_head_49_; lean_object* v_tail_50_; uint8_t v___x_51_; 
v_head_49_ = lean_ctor_get(v_x_47_, 0);
lean_inc(v_head_49_);
v_tail_50_ = lean_ctor_get(v_x_47_, 1);
lean_inc(v_tail_50_);
lean_dec_ref_known(v_x_47_, 2);
v___x_51_ = lp_fitch_Fitch_Salidas_rK(v_a_45_, v_head_49_);
if (v___x_51_ == 0)
{
lean_dec(v_head_49_);
v_x_47_ = v_tail_50_;
goto _start;
}
else
{
lean_object* v___x_53_; uint8_t v___x_54_; 
lean_inc_ref(v_p_46_);
v___x_53_ = lean_apply_1(v_p_46_, v_head_49_);
v___x_54_ = lean_unbox(v___x_53_);
if (v___x_54_ == 0)
{
uint8_t v___x_55_; 
lean_dec(v_tail_50_);
lean_dec_ref(v_p_46_);
v___x_55_ = lean_unbox(v___x_53_);
return v___x_55_;
}
else
{
v_x_47_ = v_tail_50_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_fitch_List_all___at___00Fitch_Salidas_kF_spec__0___boxed(lean_object* v_a_57_, lean_object* v_p_58_, lean_object* v_x_59_){
_start:
{
uint8_t v_res_60_; lean_object* v_r_61_; 
v_res_60_ = lp_fitch_List_all___at___00Fitch_Salidas_kF_spec__0(v_a_57_, v_p_58_, v_x_59_);
lean_dec(v_a_57_);
v_r_61_ = lean_box(v_res_60_);
return v_r_61_;
}
}
static lean_object* _init_lp_fitch_Fitch_Salidas_kF___closed__0(void){
_start:
{
lean_object* v___x_62_; lean_object* v___x_63_; 
v___x_62_ = lean_unsigned_to_nat(3u);
v___x_63_ = l_List_finRange(v___x_62_);
return v___x_63_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_kF(lean_object* v_p_64_, lean_object* v_a_65_){
_start:
{
lean_object* v___x_66_; uint8_t v___x_67_; 
v___x_66_ = lean_obj_once(&lp_fitch_Fitch_Salidas_kF___closed__0, &lp_fitch_Fitch_Salidas_kF___closed__0_once, _init_lp_fitch_Fitch_Salidas_kF___closed__0);
v___x_67_ = lp_fitch_List_all___at___00Fitch_Salidas_kF_spec__0(v_a_65_, v_p_64_, v___x_66_);
return v___x_67_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_kF___boxed(lean_object* v_p_68_, lean_object* v_a_69_){
_start:
{
uint8_t v_res_70_; lean_object* v_r_71_; 
v_res_70_ = lp_fitch_Fitch_Salidas_kF(v_p_68_, v_a_69_);
lean_dec(v_a_69_);
v_r_71_ = lean_box(v_res_70_);
return v_r_71_;
}
}
LEAN_EXPORT uint8_t lp_fitch_List_any___at___00Fitch_Salidas_diaF_spec__0(lean_object* v_a_72_, lean_object* v_p_73_, lean_object* v_x_74_){
_start:
{
if (lean_obj_tag(v_x_74_) == 0)
{
uint8_t v___x_75_; 
lean_dec_ref(v_p_73_);
v___x_75_ = 0;
return v___x_75_;
}
else
{
lean_object* v_head_76_; lean_object* v_tail_77_; uint8_t v___y_79_; uint8_t v___x_81_; 
v_head_76_ = lean_ctor_get(v_x_74_, 0);
lean_inc(v_head_76_);
v_tail_77_ = lean_ctor_get(v_x_74_, 1);
lean_inc(v_tail_77_);
lean_dec_ref_known(v_x_74_, 2);
v___x_81_ = lp_fitch_Fitch_Salidas_rM(v_a_72_, v_head_76_);
if (v___x_81_ == 0)
{
lean_dec(v_head_76_);
v___y_79_ = v___x_81_;
goto v___jp_78_;
}
else
{
lean_object* v___x_82_; uint8_t v___x_83_; 
lean_inc_ref(v_p_73_);
v___x_82_ = lean_apply_1(v_p_73_, v_head_76_);
v___x_83_ = lean_unbox(v___x_82_);
v___y_79_ = v___x_83_;
goto v___jp_78_;
}
v___jp_78_:
{
if (v___y_79_ == 0)
{
v_x_74_ = v_tail_77_;
goto _start;
}
else
{
lean_dec(v_tail_77_);
lean_dec_ref(v_p_73_);
return v___y_79_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_fitch_List_any___at___00Fitch_Salidas_diaF_spec__0___boxed(lean_object* v_a_84_, lean_object* v_p_85_, lean_object* v_x_86_){
_start:
{
uint8_t v_res_87_; lean_object* v_r_88_; 
v_res_87_ = lp_fitch_List_any___at___00Fitch_Salidas_diaF_spec__0(v_a_84_, v_p_85_, v_x_86_);
lean_dec(v_a_84_);
v_r_88_ = lean_box(v_res_87_);
return v_r_88_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_diaF(lean_object* v_p_89_, lean_object* v_a_90_){
_start:
{
lean_object* v___x_91_; uint8_t v___x_92_; 
v___x_91_ = lean_obj_once(&lp_fitch_Fitch_Salidas_kF___closed__0, &lp_fitch_Fitch_Salidas_kF___closed__0_once, _init_lp_fitch_Fitch_Salidas_kF___closed__0);
v___x_92_ = lp_fitch_List_any___at___00Fitch_Salidas_diaF_spec__0(v_a_90_, v_p_89_, v___x_91_);
return v___x_92_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_diaF___boxed(lean_object* v_p_93_, lean_object* v_a_94_){
_start:
{
uint8_t v_res_95_; lean_object* v_r_96_; 
v_res_95_ = lp_fitch_Fitch_Salidas_diaF(v_p_93_, v_a_94_);
lean_dec(v_a_94_);
v_r_96_ = lean_box(v_res_95_);
return v_r_96_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_conjF(lean_object* v_p_97_, lean_object* v_q_98_, lean_object* v_a_99_){
_start:
{
lean_object* v___x_100_; uint8_t v___x_101_; 
lean_inc(v_a_99_);
v___x_100_ = lean_apply_1(v_p_97_, v_a_99_);
v___x_101_ = lean_unbox(v___x_100_);
if (v___x_101_ == 0)
{
uint8_t v___x_102_; 
lean_dec(v_a_99_);
lean_dec_ref(v_q_98_);
v___x_102_ = lean_unbox(v___x_100_);
return v___x_102_;
}
else
{
lean_object* v___x_103_; uint8_t v___x_104_; 
v___x_103_ = lean_apply_1(v_q_98_, v_a_99_);
v___x_104_ = lean_unbox(v___x_103_);
return v___x_104_;
}
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_conjF___boxed(lean_object* v_p_105_, lean_object* v_q_106_, lean_object* v_a_107_){
_start:
{
uint8_t v_res_108_; lean_object* v_r_109_; 
v_res_108_ = lp_fitch_Fitch_Salidas_conjF(v_p_105_, v_q_106_, v_a_107_);
v_r_109_ = lean_box(v_res_108_);
return v_r_109_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_negF(lean_object* v_p_110_, lean_object* v_a_111_){
_start:
{
lean_object* v___x_112_; uint8_t v___x_113_; 
v___x_112_ = lean_apply_1(v_p_110_, v_a_111_);
v___x_113_ = lean_unbox(v___x_112_);
if (v___x_113_ == 0)
{
uint8_t v___x_114_; 
v___x_114_ = 1;
return v___x_114_;
}
else
{
uint8_t v___x_115_; 
v___x_115_ = 0;
return v___x_115_;
}
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_negF___boxed(lean_object* v_p_116_, lean_object* v_a_117_){
_start:
{
uint8_t v_res_118_; lean_object* v_r_119_; 
v_res_118_ = lp_fitch_Fitch_Salidas_negF(v_p_116_, v_a_117_);
v_r_119_ = lean_box(v_res_118_);
return v_r_119_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_deLista(lean_object* v_l_120_, lean_object* v_a_121_){
_start:
{
uint8_t v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; uint8_t v___x_125_; 
v___x_122_ = 0;
v___x_123_ = lean_box(v___x_122_);
v___x_124_ = l_List_getD___redArg(v_l_120_, v_a_121_, v___x_123_);
lean_dec(v___x_123_);
v___x_125_ = lean_unbox(v___x_124_);
lean_dec(v___x_124_);
return v___x_125_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_deLista___boxed(lean_object* v_l_126_, lean_object* v_a_127_){
_start:
{
uint8_t v_res_128_; lean_object* v_r_129_; 
v_res_128_ = lp_fitch_Fitch_Salidas_deLista(v_l_126_, v_a_127_);
lean_dec(v_l_126_);
v_r_129_ = lean_box(v_res_128_);
return v_r_129_;
}
}
LEAN_EXPORT uint8_t lp_fitch_List_all___at___00Fitch_Salidas_eqF_spec__0(lean_object* v_p_130_, lean_object* v_q_131_, lean_object* v_x_132_){
_start:
{
if (lean_obj_tag(v_x_132_) == 0)
{
uint8_t v___x_133_; 
lean_dec_ref(v_q_131_);
lean_dec_ref(v_p_130_);
v___x_133_ = 1;
return v___x_133_;
}
else
{
lean_object* v_head_134_; lean_object* v_tail_135_; lean_object* v___x_136_; lean_object* v___x_137_; uint8_t v___x_138_; 
v_head_134_ = lean_ctor_get(v_x_132_, 0);
lean_inc_n(v_head_134_, 2);
v_tail_135_ = lean_ctor_get(v_x_132_, 1);
lean_inc(v_tail_135_);
lean_dec_ref_known(v_x_132_, 2);
lean_inc_ref(v_p_130_);
v___x_136_ = lean_apply_1(v_p_130_, v_head_134_);
lean_inc_ref(v_q_131_);
v___x_137_ = lean_apply_1(v_q_131_, v_head_134_);
v___x_138_ = lean_unbox(v___x_136_);
if (v___x_138_ == 0)
{
uint8_t v___x_139_; 
v___x_139_ = lean_unbox(v___x_137_);
if (v___x_139_ == 0)
{
v_x_132_ = v_tail_135_;
goto _start;
}
else
{
uint8_t v___x_141_; 
lean_dec(v_tail_135_);
lean_dec_ref(v_q_131_);
lean_dec_ref(v_p_130_);
v___x_141_ = lean_unbox(v___x_136_);
return v___x_141_;
}
}
else
{
uint8_t v___x_142_; 
v___x_142_ = lean_unbox(v___x_137_);
if (v___x_142_ == 0)
{
uint8_t v___x_143_; 
lean_dec(v_tail_135_);
lean_dec_ref(v_q_131_);
lean_dec_ref(v_p_130_);
v___x_143_ = lean_unbox(v___x_137_);
return v___x_143_;
}
else
{
v_x_132_ = v_tail_135_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_fitch_List_all___at___00Fitch_Salidas_eqF_spec__0___boxed(lean_object* v_p_145_, lean_object* v_q_146_, lean_object* v_x_147_){
_start:
{
uint8_t v_res_148_; lean_object* v_r_149_; 
v_res_148_ = lp_fitch_List_all___at___00Fitch_Salidas_eqF_spec__0(v_p_145_, v_q_146_, v_x_147_);
v_r_149_ = lean_box(v_res_148_);
return v_r_149_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_eqF(lean_object* v_p_150_, lean_object* v_q_151_){
_start:
{
lean_object* v___x_152_; uint8_t v___x_153_; 
v___x_152_ = lean_obj_once(&lp_fitch_Fitch_Salidas_kF___closed__0, &lp_fitch_Fitch_Salidas_kF___closed__0_once, _init_lp_fitch_Fitch_Salidas_kF___closed__0);
v___x_153_ = lp_fitch_List_all___at___00Fitch_Salidas_eqF_spec__0(v_p_150_, v_q_151_, v___x_152_);
return v___x_153_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_eqF___boxed(lean_object* v_p_154_, lean_object* v_q_155_){
_start:
{
uint8_t v_res_156_; lean_object* v_r_157_; 
v_res_156_ = lp_fitch_Fitch_Salidas_eqF(v_p_154_, v_q_155_);
v_r_157_ = lean_box(v_res_156_);
return v_r_157_;
}
}
LEAN_EXPORT uint8_t lp_fitch_List_any___at___00Fitch_Salidas_enP_spec__0(lean_object* v_q_211_, lean_object* v_x_212_){
_start:
{
if (lean_obj_tag(v_x_212_) == 0)
{
uint8_t v___x_213_; 
lean_dec_ref(v_q_211_);
v___x_213_ = 0;
return v___x_213_;
}
else
{
lean_object* v_head_214_; lean_object* v_tail_215_; uint8_t v___x_216_; 
v_head_214_ = lean_ctor_get(v_x_212_, 0);
lean_inc(v_head_214_);
v_tail_215_ = lean_ctor_get(v_x_212_, 1);
lean_inc(v_tail_215_);
lean_dec_ref_known(v_x_212_, 2);
lean_inc_ref(v_q_211_);
v___x_216_ = lp_fitch_Fitch_Salidas_eqF(v_q_211_, v_head_214_);
if (v___x_216_ == 0)
{
v_x_212_ = v_tail_215_;
goto _start;
}
else
{
lean_dec(v_tail_215_);
lean_dec_ref(v_q_211_);
return v___x_216_;
}
}
}
}
LEAN_EXPORT lean_object* lp_fitch_List_any___at___00Fitch_Salidas_enP_spec__0___boxed(lean_object* v_q_218_, lean_object* v_x_219_){
_start:
{
uint8_t v_res_220_; lean_object* v_r_221_; 
v_res_220_ = lp_fitch_List_any___at___00Fitch_Salidas_enP_spec__0(v_q_218_, v_x_219_);
v_r_221_ = lean_box(v_res_220_);
return v_r_221_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_enP(lean_object* v_q_222_){
_start:
{
lean_object* v___x_223_; uint8_t v___x_224_; 
v___x_223_ = ((lean_object*)(lp_fitch_Fitch_Salidas_dominioP));
v___x_224_ = lp_fitch_List_any___at___00Fitch_Salidas_enP_spec__0(v_q_222_, v___x_223_);
return v___x_224_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_enP___boxed(lean_object* v_q_225_){
_start:
{
uint8_t v_res_226_; lean_object* v_r_227_; 
v_res_226_ = lp_fitch_Fitch_Salidas_enP(v_q_225_);
v_r_227_ = lean_box(v_res_226_);
return v_r_227_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_pF(lean_object* v_a_228_){
_start:
{
lean_object* v___x_229_; uint8_t v___x_230_; 
v___x_229_ = ((lean_object*)(lp_fitch_Fitch_Salidas_dominioP___closed__2));
v___x_230_ = lp_fitch_Fitch_Salidas_deLista(v___x_229_, v_a_228_);
return v___x_230_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_pF___boxed(lean_object* v_a_231_){
_start:
{
uint8_t v_res_232_; lean_object* v_r_233_; 
v_res_232_ = lp_fitch_Fitch_Salidas_pF(v_a_231_);
v_r_233_ = lean_box(v_res_232_);
return v_r_233_;
}
}
static lean_object* _init_lp_fitch_Fitch_Salidas_s0(void){
_start:
{
lean_object* v___x_234_; 
v___x_234_ = lean_unsigned_to_nat(0u);
return v___x_234_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_rK2(lean_object* v_a_235_, lean_object* v_b_236_){
_start:
{
uint8_t v___x_237_; 
v___x_237_ = lean_nat_dec_eq(v_a_235_, v_b_236_);
if (v___x_237_ == 0)
{
lean_object* v___x_238_; uint8_t v___x_239_; 
v___x_238_ = lean_unsigned_to_nat(2u);
v___x_239_ = lean_nat_dec_eq(v_a_235_, v___x_238_);
return v___x_239_;
}
else
{
return v___x_237_;
}
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_rK2___boxed(lean_object* v_a_240_, lean_object* v_b_241_){
_start:
{
uint8_t v_res_242_; lean_object* v_r_243_; 
v_res_242_ = lp_fitch_Fitch_Salidas_rK2(v_a_240_, v_b_241_);
lean_dec(v_b_241_);
lean_dec(v_a_240_);
v_r_243_ = lean_box(v_res_242_);
return v_r_243_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_rM2___redArg(lean_object* v_b_244_){
_start:
{
lean_object* v___x_245_; uint8_t v___x_246_; 
v___x_245_ = lean_unsigned_to_nat(2u);
v___x_246_ = lean_nat_dec_eq(v_b_244_, v___x_245_);
if (v___x_246_ == 0)
{
uint8_t v___x_247_; 
v___x_247_ = 1;
return v___x_247_;
}
else
{
uint8_t v___x_248_; 
v___x_248_ = 0;
return v___x_248_;
}
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_rM2___redArg___boxed(lean_object* v_b_249_){
_start:
{
uint8_t v_res_250_; lean_object* v_r_251_; 
v_res_250_ = lp_fitch_Fitch_Salidas_rM2___redArg(v_b_249_);
lean_dec(v_b_249_);
v_r_251_ = lean_box(v_res_250_);
return v_r_251_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_rM2(lean_object* v_x_252_, lean_object* v_b_253_){
_start:
{
uint8_t v___x_254_; 
v___x_254_ = lp_fitch_Fitch_Salidas_rM2___redArg(v_b_253_);
return v___x_254_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_rM2___boxed(lean_object* v_x_255_, lean_object* v_b_256_){
_start:
{
uint8_t v_res_257_; lean_object* v_r_258_; 
v_res_257_ = lp_fitch_Fitch_Salidas_rM2(v_x_255_, v_b_256_);
lean_dec(v_b_256_);
lean_dec(v_x_255_);
v_r_258_ = lean_box(v_res_257_);
return v_r_258_;
}
}
LEAN_EXPORT uint8_t lp_fitch_List_all___at___00Fitch_Salidas_kG_spec__0(lean_object* v_a_259_, lean_object* v_p_260_, lean_object* v_x_261_){
_start:
{
if (lean_obj_tag(v_x_261_) == 0)
{
uint8_t v___x_262_; 
lean_dec_ref(v_p_260_);
v___x_262_ = 1;
return v___x_262_;
}
else
{
lean_object* v_head_263_; lean_object* v_tail_264_; uint8_t v___x_265_; 
v_head_263_ = lean_ctor_get(v_x_261_, 0);
lean_inc(v_head_263_);
v_tail_264_ = lean_ctor_get(v_x_261_, 1);
lean_inc(v_tail_264_);
lean_dec_ref_known(v_x_261_, 2);
v___x_265_ = lp_fitch_Fitch_Salidas_rK2(v_a_259_, v_head_263_);
if (v___x_265_ == 0)
{
lean_dec(v_head_263_);
v_x_261_ = v_tail_264_;
goto _start;
}
else
{
lean_object* v___x_267_; uint8_t v___x_268_; 
lean_inc_ref(v_p_260_);
v___x_267_ = lean_apply_1(v_p_260_, v_head_263_);
v___x_268_ = lean_unbox(v___x_267_);
if (v___x_268_ == 0)
{
uint8_t v___x_269_; 
lean_dec(v_tail_264_);
lean_dec_ref(v_p_260_);
v___x_269_ = lean_unbox(v___x_267_);
return v___x_269_;
}
else
{
v_x_261_ = v_tail_264_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_fitch_List_all___at___00Fitch_Salidas_kG_spec__0___boxed(lean_object* v_a_271_, lean_object* v_p_272_, lean_object* v_x_273_){
_start:
{
uint8_t v_res_274_; lean_object* v_r_275_; 
v_res_274_ = lp_fitch_List_all___at___00Fitch_Salidas_kG_spec__0(v_a_271_, v_p_272_, v_x_273_);
lean_dec(v_a_271_);
v_r_275_ = lean_box(v_res_274_);
return v_r_275_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_kG(lean_object* v_p_276_, lean_object* v_a_277_){
_start:
{
lean_object* v___x_278_; uint8_t v___x_279_; 
v___x_278_ = lean_obj_once(&lp_fitch_Fitch_Salidas_kF___closed__0, &lp_fitch_Fitch_Salidas_kF___closed__0_once, _init_lp_fitch_Fitch_Salidas_kF___closed__0);
v___x_279_ = lp_fitch_List_all___at___00Fitch_Salidas_kG_spec__0(v_a_277_, v_p_276_, v___x_278_);
return v___x_279_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_kG___boxed(lean_object* v_p_280_, lean_object* v_a_281_){
_start:
{
uint8_t v_res_282_; lean_object* v_r_283_; 
v_res_282_ = lp_fitch_Fitch_Salidas_kG(v_p_280_, v_a_281_);
lean_dec(v_a_281_);
v_r_283_ = lean_box(v_res_282_);
return v_r_283_;
}
}
LEAN_EXPORT uint8_t lp_fitch_List_any___at___00Fitch_Salidas_diaG_spec__0___redArg(lean_object* v_p_284_, lean_object* v_x_285_){
_start:
{
if (lean_obj_tag(v_x_285_) == 0)
{
uint8_t v___x_286_; 
lean_dec_ref(v_p_284_);
v___x_286_ = 0;
return v___x_286_;
}
else
{
lean_object* v_head_287_; lean_object* v_tail_288_; uint8_t v___y_290_; uint8_t v___x_292_; 
v_head_287_ = lean_ctor_get(v_x_285_, 0);
lean_inc(v_head_287_);
v_tail_288_ = lean_ctor_get(v_x_285_, 1);
lean_inc(v_tail_288_);
lean_dec_ref_known(v_x_285_, 2);
v___x_292_ = lp_fitch_Fitch_Salidas_rM2___redArg(v_head_287_);
if (v___x_292_ == 0)
{
lean_dec(v_head_287_);
v___y_290_ = v___x_292_;
goto v___jp_289_;
}
else
{
lean_object* v___x_293_; uint8_t v___x_294_; 
lean_inc_ref(v_p_284_);
v___x_293_ = lean_apply_1(v_p_284_, v_head_287_);
v___x_294_ = lean_unbox(v___x_293_);
v___y_290_ = v___x_294_;
goto v___jp_289_;
}
v___jp_289_:
{
if (v___y_290_ == 0)
{
v_x_285_ = v_tail_288_;
goto _start;
}
else
{
lean_dec(v_tail_288_);
lean_dec_ref(v_p_284_);
return v___y_290_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_fitch_List_any___at___00Fitch_Salidas_diaG_spec__0___redArg___boxed(lean_object* v_p_295_, lean_object* v_x_296_){
_start:
{
uint8_t v_res_297_; lean_object* v_r_298_; 
v_res_297_ = lp_fitch_List_any___at___00Fitch_Salidas_diaG_spec__0___redArg(v_p_295_, v_x_296_);
v_r_298_ = lean_box(v_res_297_);
return v_r_298_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_diaG(lean_object* v_p_299_, lean_object* v_a_300_){
_start:
{
lean_object* v___x_301_; uint8_t v___x_302_; 
v___x_301_ = lean_obj_once(&lp_fitch_Fitch_Salidas_kF___closed__0, &lp_fitch_Fitch_Salidas_kF___closed__0_once, _init_lp_fitch_Fitch_Salidas_kF___closed__0);
v___x_302_ = lp_fitch_List_any___at___00Fitch_Salidas_diaG_spec__0___redArg(v_p_299_, v___x_301_);
return v___x_302_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_diaG___boxed(lean_object* v_p_303_, lean_object* v_a_304_){
_start:
{
uint8_t v_res_305_; lean_object* v_r_306_; 
v_res_305_ = lp_fitch_Fitch_Salidas_diaG(v_p_303_, v_a_304_);
lean_dec(v_a_304_);
v_r_306_ = lean_box(v_res_305_);
return v_r_306_;
}
}
LEAN_EXPORT uint8_t lp_fitch_List_any___at___00Fitch_Salidas_diaG_spec__0(lean_object* v_a_307_, lean_object* v_p_308_, lean_object* v_x_309_){
_start:
{
uint8_t v___x_310_; 
v___x_310_ = lp_fitch_List_any___at___00Fitch_Salidas_diaG_spec__0___redArg(v_p_308_, v_x_309_);
return v___x_310_;
}
}
LEAN_EXPORT lean_object* lp_fitch_List_any___at___00Fitch_Salidas_diaG_spec__0___boxed(lean_object* v_a_311_, lean_object* v_p_312_, lean_object* v_x_313_){
_start:
{
uint8_t v_res_314_; lean_object* v_r_315_; 
v_res_314_ = lp_fitch_List_any___at___00Fitch_Salidas_diaG_spec__0(v_a_311_, v_p_312_, v_x_313_);
lean_dec(v_a_311_);
v_r_315_ = lean_box(v_res_314_);
return v_r_315_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Salidas_enG(lean_object* v_q_349_){
_start:
{
lean_object* v___x_350_; uint8_t v___x_351_; 
v___x_350_ = ((lean_object*)(lp_fitch_Fitch_Salidas_dominioG));
v___x_351_ = lp_fitch_List_any___at___00Fitch_Salidas_enP_spec__0(v_q_349_, v___x_350_);
return v___x_351_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Salidas_enG___boxed(lean_object* v_q_352_){
_start:
{
uint8_t v_res_353_; lean_object* v_r_354_; 
v_res_353_ = lp_fitch_Fitch_Salidas_enG(v_q_352_);
v_r_354_ = lean_box(v_res_353_);
return v_r_354_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_fitch_Fitch_Kripke(uint8_t builtin);
lean_object* initialize_fitch_Fitch_General(uint8_t builtin);
lean_object* initialize_fitch_Fitch_Contramodelos(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_fitch_Fitch_Salidas(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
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
lp_fitch_Fitch_Salidas_s0 = _init_lp_fitch_Fitch_Salidas_s0();
lean_mark_persistent(lp_fitch_Fitch_Salidas_s0);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
