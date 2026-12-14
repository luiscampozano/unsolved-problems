// Lean compiler output
// Module: Fitch.Contramodelos
// Imports: public import Init public meta import Init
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
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_land(lean_object*, lean_object*);
lean_object* l_List_getD___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_List_range(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* lean_nat_lxor(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_le(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_le___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_meet(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_meet___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_neg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_neg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_k(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_k___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_bx(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_bx___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_dx(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_dx___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_List_all___at___00Fitch_Contramodelos_Modelo_todos_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_List_all___at___00Fitch_Contramodelos_Modelo_todos_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_todos(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_todos___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_A___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_A___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_A___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_A___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_A(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_A___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_B___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_B___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_B(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_B___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_C(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_C___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_D___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_D___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_D(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_D___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_KP___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_KP___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_KP(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_KP___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_CL(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_CL___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_noOmni___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_noOmni___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_noOmni(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_noOmni___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_fitch_List_all___at___00Fitch_Contramodelos_Modelo_bien_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_List_all___at___00Fitch_Contramodelos_Modelo_bien_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_bien(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_bien___boxed(lean_object*);
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__A___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__A___closed__0 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__0_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__A___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__0_value)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__A___closed__1 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__1_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__A___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__1_value)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__A___closed__2 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__2_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__A___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__2_value)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__A___closed__3 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__3_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__A___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__A___closed__4 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__4_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__A___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__4_value)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__A___closed__5 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__5_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__A___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__5_value)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__A___closed__6 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__6_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__A___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__6_value)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__A___closed__7 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__7_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__A___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__A___closed__8 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__8_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__A___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__8_value)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__A___closed__9 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__9_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__A___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__9_value)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__A___closed__10 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__10_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__A___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__10_value)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__A___closed__11 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__11_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__A___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 8, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__3_value),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__7_value),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__11_value),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__A___closed__12 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__12_value;
LEAN_EXPORT const lean_object* lp_fitch_Fitch_Contramodelos_sin__A = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__12_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__B___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__4_value)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__B___closed__0 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__B___closed__0_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__B___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__B___closed__0_value)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__B___closed__1 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__B___closed__1_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__B___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__B___closed__1_value)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__B___closed__2 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__B___closed__2_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__B___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__5_value)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__B___closed__3 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__B___closed__3_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__B___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__B___closed__3_value)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__B___closed__4 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__B___closed__4_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__B___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__B___closed__0_value)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__B___closed__5 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__B___closed__5_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__B___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__B___closed__5_value)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__B___closed__6 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__B___closed__6_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__B___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 8, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__B___closed__2_value),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__B___closed__4_value),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__B___closed__6_value),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__B___closed__7 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__B___closed__7_value;
LEAN_EXPORT const lean_object* lp_fitch_Fitch_Contramodelos_sin__B = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__B___closed__7_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__C___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__8_value)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__C___closed__0 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__C___closed__0_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__C___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__8_value)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__C___closed__1 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__C___closed__1_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__C___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 8, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__C___closed__0_value),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__C___closed__1_value),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__C___closed__1_value),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__C___closed__2 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__C___closed__2_value;
LEAN_EXPORT const lean_object* lp_fitch_Fitch_Contramodelos_sin__C = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__C___closed__2_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__D___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__0_value)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__D___closed__0 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__D___closed__0_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__D___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 8, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__C___closed__0_value),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__D___closed__0_value),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__C___closed__1_value),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__D___closed__1 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__D___closed__1_value;
LEAN_EXPORT const lean_object* lp_fitch_Fitch_Contramodelos_sin__D = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__D___closed__1_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__KP___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__0_value)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__KP___closed__0 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__KP___closed__0_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__KP___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 8, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__C___closed__0_value),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__KP___closed__0_value),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__C___closed__0_value),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__KP___closed__1 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__KP___closed__1_value;
LEAN_EXPORT const lean_object* lp_fitch_Fitch_Contramodelos_sin__KP = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__KP___closed__1_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__CL___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__KP___closed__0_value)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__CL___closed__0 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__CL___closed__0_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__CL___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__CL___closed__1 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__CL___closed__1_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__CL___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__CL___closed__1_value)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__CL___closed__2 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__CL___closed__2_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__CL___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__CL___closed__2_value)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__CL___closed__3 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__CL___closed__3_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__CL___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__A___closed__1_value)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__CL___closed__4 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__CL___closed__4_value;
static const lean_ctor_object lp_fitch_Fitch_Contramodelos_sin__CL___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 8, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__CL___closed__0_value),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__CL___closed__3_value),((lean_object*)&lp_fitch_Fitch_Contramodelos_sin__CL___closed__4_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* lp_fitch_Fitch_Contramodelos_sin__CL___closed__5 = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__CL___closed__5_value;
LEAN_EXPORT const lean_object* lp_fitch_Fitch_Contramodelos_sin__CL = (const lean_object*)&lp_fitch_Fitch_Contramodelos_sin__CL___closed__5_value;
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_le(lean_object* v_m_1_, lean_object* v_x_2_, lean_object* v_y_3_){
_start:
{
uint8_t v_boole_4_; 
v_boole_4_ = lean_ctor_get_uint8(v_m_1_, sizeof(void*)*4);
if (v_boole_4_ == 0)
{
uint8_t v___x_5_; 
v___x_5_ = lean_nat_dec_le(v_x_2_, v_y_3_);
return v___x_5_;
}
else
{
lean_object* v___x_6_; uint8_t v___x_7_; 
v___x_6_ = lean_nat_land(v_x_2_, v_y_3_);
v___x_7_ = lean_nat_dec_eq(v___x_6_, v_x_2_);
lean_dec(v___x_6_);
return v___x_7_;
}
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_le___boxed(lean_object* v_m_8_, lean_object* v_x_9_, lean_object* v_y_10_){
_start:
{
uint8_t v_res_11_; lean_object* v_r_12_; 
v_res_11_ = lp_fitch_Fitch_Contramodelos_Modelo_le(v_m_8_, v_x_9_, v_y_10_);
lean_dec(v_y_10_);
lean_dec(v_x_9_);
lean_dec_ref(v_m_8_);
v_r_12_ = lean_box(v_res_11_);
return v_r_12_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_meet(lean_object* v_m_13_, lean_object* v_x_14_, lean_object* v_y_15_){
_start:
{
uint8_t v_boole_16_; 
v_boole_16_ = lean_ctor_get_uint8(v_m_13_, sizeof(void*)*4);
if (v_boole_16_ == 0)
{
uint8_t v___x_17_; 
v___x_17_ = lean_nat_dec_le(v_x_14_, v_y_15_);
if (v___x_17_ == 0)
{
lean_inc(v_y_15_);
return v_y_15_;
}
else
{
lean_inc(v_x_14_);
return v_x_14_;
}
}
else
{
lean_object* v___x_18_; 
v___x_18_ = lean_nat_land(v_x_14_, v_y_15_);
return v___x_18_;
}
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_meet___boxed(lean_object* v_m_19_, lean_object* v_x_20_, lean_object* v_y_21_){
_start:
{
lean_object* v_res_22_; 
v_res_22_ = lp_fitch_Fitch_Contramodelos_Modelo_meet(v_m_19_, v_x_20_, v_y_21_);
lean_dec(v_y_21_);
lean_dec(v_x_20_);
lean_dec_ref(v_m_19_);
return v_res_22_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_neg(lean_object* v_m_23_, lean_object* v_x_24_){
_start:
{
uint8_t v_boole_25_; 
v_boole_25_ = lean_ctor_get_uint8(v_m_23_, sizeof(void*)*4);
if (v_boole_25_ == 0)
{
lean_object* v_N_26_; lean_object* v___x_27_; uint8_t v___x_28_; 
v_N_26_ = lean_ctor_get(v_m_23_, 0);
v___x_27_ = lean_unsigned_to_nat(0u);
v___x_28_ = lean_nat_dec_eq(v_x_24_, v___x_27_);
if (v___x_28_ == 0)
{
return v___x_27_;
}
else
{
lean_object* v___x_29_; lean_object* v___x_30_; 
v___x_29_ = lean_unsigned_to_nat(1u);
v___x_30_ = lean_nat_sub(v_N_26_, v___x_29_);
return v___x_30_;
}
}
else
{
lean_object* v_N_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; 
v_N_31_ = lean_ctor_get(v_m_23_, 0);
v___x_32_ = lean_unsigned_to_nat(1u);
v___x_33_ = lean_nat_sub(v_N_31_, v___x_32_);
v___x_34_ = lean_nat_lxor(v___x_33_, v_x_24_);
lean_dec(v___x_33_);
return v___x_34_;
}
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_neg___boxed(lean_object* v_m_35_, lean_object* v_x_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = lp_fitch_Fitch_Contramodelos_Modelo_neg(v_m_35_, v_x_36_);
lean_dec(v_x_36_);
lean_dec_ref(v_m_35_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_k(lean_object* v_m_38_, lean_object* v_x_39_){
_start:
{
lean_object* v_K_40_; lean_object* v___x_41_; lean_object* v___x_42_; 
v_K_40_ = lean_ctor_get(v_m_38_, 1);
v___x_41_ = lean_unsigned_to_nat(0u);
v___x_42_ = l_List_getD___redArg(v_K_40_, v_x_39_, v___x_41_);
return v___x_42_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_k___boxed(lean_object* v_m_43_, lean_object* v_x_44_){
_start:
{
lean_object* v_res_45_; 
v_res_45_ = lp_fitch_Fitch_Contramodelos_Modelo_k(v_m_43_, v_x_44_);
lean_dec_ref(v_m_43_);
return v_res_45_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_bx(lean_object* v_m_46_, lean_object* v_x_47_){
_start:
{
lean_object* v_Bx_48_; lean_object* v___x_49_; lean_object* v___x_50_; 
v_Bx_48_ = lean_ctor_get(v_m_46_, 2);
v___x_49_ = lean_unsigned_to_nat(0u);
v___x_50_ = l_List_getD___redArg(v_Bx_48_, v_x_47_, v___x_49_);
return v___x_50_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_bx___boxed(lean_object* v_m_51_, lean_object* v_x_52_){
_start:
{
lean_object* v_res_53_; 
v_res_53_ = lp_fitch_Fitch_Contramodelos_Modelo_bx(v_m_51_, v_x_52_);
lean_dec_ref(v_m_51_);
return v_res_53_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_dx(lean_object* v_m_54_, lean_object* v_x_55_){
_start:
{
lean_object* v_Dx_56_; lean_object* v___x_57_; lean_object* v___x_58_; 
v_Dx_56_ = lean_ctor_get(v_m_54_, 3);
v___x_57_ = lean_unsigned_to_nat(0u);
v___x_58_ = l_List_getD___redArg(v_Dx_56_, v_x_55_, v___x_57_);
return v___x_58_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_dx___boxed(lean_object* v_m_59_, lean_object* v_x_60_){
_start:
{
lean_object* v_res_61_; 
v_res_61_ = lp_fitch_Fitch_Contramodelos_Modelo_dx(v_m_59_, v_x_60_);
lean_dec_ref(v_m_59_);
return v_res_61_;
}
}
LEAN_EXPORT uint8_t lp_fitch_List_all___at___00Fitch_Contramodelos_Modelo_todos_spec__0(lean_object* v_P_62_, lean_object* v_x_63_){
_start:
{
if (lean_obj_tag(v_x_63_) == 0)
{
uint8_t v___x_64_; 
lean_dec_ref(v_P_62_);
v___x_64_ = 1;
return v___x_64_;
}
else
{
lean_object* v_head_65_; lean_object* v_tail_66_; lean_object* v___x_67_; uint8_t v___x_68_; 
v_head_65_ = lean_ctor_get(v_x_63_, 0);
lean_inc(v_head_65_);
v_tail_66_ = lean_ctor_get(v_x_63_, 1);
lean_inc(v_tail_66_);
lean_dec_ref_known(v_x_63_, 2);
lean_inc_ref(v_P_62_);
v___x_67_ = lean_apply_1(v_P_62_, v_head_65_);
v___x_68_ = lean_unbox(v___x_67_);
if (v___x_68_ == 0)
{
uint8_t v___x_69_; 
lean_dec(v_tail_66_);
lean_dec_ref(v_P_62_);
v___x_69_ = lean_unbox(v___x_67_);
return v___x_69_;
}
else
{
v_x_63_ = v_tail_66_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_fitch_List_all___at___00Fitch_Contramodelos_Modelo_todos_spec__0___boxed(lean_object* v_P_71_, lean_object* v_x_72_){
_start:
{
uint8_t v_res_73_; lean_object* v_r_74_; 
v_res_73_ = lp_fitch_List_all___at___00Fitch_Contramodelos_Modelo_todos_spec__0(v_P_71_, v_x_72_);
v_r_74_ = lean_box(v_res_73_);
return v_r_74_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_todos(lean_object* v_m_75_, lean_object* v_P_76_){
_start:
{
lean_object* v_N_77_; lean_object* v___x_78_; uint8_t v___x_79_; 
v_N_77_ = lean_ctor_get(v_m_75_, 0);
lean_inc(v_N_77_);
lean_dec_ref(v_m_75_);
v___x_78_ = l_List_range(v_N_77_);
v___x_79_ = lp_fitch_List_all___at___00Fitch_Contramodelos_Modelo_todos_spec__0(v_P_76_, v___x_78_);
return v___x_79_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_todos___boxed(lean_object* v_m_80_, lean_object* v_P_81_){
_start:
{
uint8_t v_res_82_; lean_object* v_r_83_; 
v_res_82_ = lp_fitch_Fitch_Contramodelos_Modelo_todos(v_m_80_, v_P_81_);
v_r_83_ = lean_box(v_res_82_);
return v_r_83_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_A___lam__0(lean_object* v_m_84_, lean_object* v_x_85_, lean_object* v_y_86_){
_start:
{
lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; uint8_t v___x_92_; 
v___x_87_ = lp_fitch_Fitch_Contramodelos_Modelo_meet(v_m_84_, v_x_85_, v_y_86_);
v___x_88_ = lp_fitch_Fitch_Contramodelos_Modelo_k(v_m_84_, v___x_87_);
v___x_89_ = lp_fitch_Fitch_Contramodelos_Modelo_k(v_m_84_, v_x_85_);
v___x_90_ = lp_fitch_Fitch_Contramodelos_Modelo_k(v_m_84_, v_y_86_);
v___x_91_ = lp_fitch_Fitch_Contramodelos_Modelo_meet(v_m_84_, v___x_89_, v___x_90_);
lean_dec(v___x_90_);
lean_dec(v___x_89_);
v___x_92_ = lp_fitch_Fitch_Contramodelos_Modelo_le(v_m_84_, v___x_88_, v___x_91_);
lean_dec(v___x_91_);
lean_dec(v___x_88_);
return v___x_92_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_A___lam__0___boxed(lean_object* v_m_93_, lean_object* v_x_94_, lean_object* v_y_95_){
_start:
{
uint8_t v_res_96_; lean_object* v_r_97_; 
v_res_96_ = lp_fitch_Fitch_Contramodelos_Modelo_A___lam__0(v_m_93_, v_x_94_, v_y_95_);
lean_dec_ref(v_m_93_);
v_r_97_ = lean_box(v_res_96_);
return v_r_97_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_A___lam__1(lean_object* v_m_98_, lean_object* v_x_99_){
_start:
{
lean_object* v___f_100_; uint8_t v___x_101_; 
lean_inc_ref(v_m_98_);
v___f_100_ = lean_alloc_closure((void*)(lp_fitch_Fitch_Contramodelos_Modelo_A___lam__0___boxed), 3, 2);
lean_closure_set(v___f_100_, 0, v_m_98_);
lean_closure_set(v___f_100_, 1, v_x_99_);
v___x_101_ = lp_fitch_Fitch_Contramodelos_Modelo_todos(v_m_98_, v___f_100_);
return v___x_101_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_A___lam__1___boxed(lean_object* v_m_102_, lean_object* v_x_103_){
_start:
{
uint8_t v_res_104_; lean_object* v_r_105_; 
v_res_104_ = lp_fitch_Fitch_Contramodelos_Modelo_A___lam__1(v_m_102_, v_x_103_);
v_r_105_ = lean_box(v_res_104_);
return v_r_105_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_A(lean_object* v_m_106_){
_start:
{
lean_object* v___f_107_; uint8_t v___x_108_; 
lean_inc_ref(v_m_106_);
v___f_107_ = lean_alloc_closure((void*)(lp_fitch_Fitch_Contramodelos_Modelo_A___lam__1___boxed), 2, 1);
lean_closure_set(v___f_107_, 0, v_m_106_);
v___x_108_ = lp_fitch_Fitch_Contramodelos_Modelo_todos(v_m_106_, v___f_107_);
return v___x_108_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_A___boxed(lean_object* v_m_109_){
_start:
{
uint8_t v_res_110_; lean_object* v_r_111_; 
v_res_110_ = lp_fitch_Fitch_Contramodelos_Modelo_A(v_m_109_);
v_r_111_ = lean_box(v_res_110_);
return v_r_111_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_B___lam__0(lean_object* v_m_112_, lean_object* v_x_113_){
_start:
{
lean_object* v___x_114_; uint8_t v___x_115_; 
lean_inc(v_x_113_);
v___x_114_ = lp_fitch_Fitch_Contramodelos_Modelo_k(v_m_112_, v_x_113_);
v___x_115_ = lp_fitch_Fitch_Contramodelos_Modelo_le(v_m_112_, v___x_114_, v_x_113_);
lean_dec(v_x_113_);
lean_dec(v___x_114_);
return v___x_115_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_B___lam__0___boxed(lean_object* v_m_116_, lean_object* v_x_117_){
_start:
{
uint8_t v_res_118_; lean_object* v_r_119_; 
v_res_118_ = lp_fitch_Fitch_Contramodelos_Modelo_B___lam__0(v_m_116_, v_x_117_);
lean_dec_ref(v_m_116_);
v_r_119_ = lean_box(v_res_118_);
return v_r_119_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_B(lean_object* v_m_120_){
_start:
{
lean_object* v___f_121_; uint8_t v___x_122_; 
lean_inc_ref(v_m_120_);
v___f_121_ = lean_alloc_closure((void*)(lp_fitch_Fitch_Contramodelos_Modelo_B___lam__0___boxed), 2, 1);
lean_closure_set(v___f_121_, 0, v_m_120_);
v___x_122_ = lp_fitch_Fitch_Contramodelos_Modelo_todos(v_m_120_, v___f_121_);
return v___x_122_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_B___boxed(lean_object* v_m_123_){
_start:
{
uint8_t v_res_124_; lean_object* v_r_125_; 
v_res_124_ = lp_fitch_Fitch_Contramodelos_Modelo_B(v_m_123_);
v_r_125_ = lean_box(v_res_124_);
return v_r_125_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_C(lean_object* v_m_126_){
_start:
{
lean_object* v_N_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; uint8_t v___x_131_; 
v_N_127_ = lean_ctor_get(v_m_126_, 0);
v___x_128_ = lean_unsigned_to_nat(1u);
v___x_129_ = lean_nat_sub(v_N_127_, v___x_128_);
lean_inc(v___x_129_);
v___x_130_ = lp_fitch_Fitch_Contramodelos_Modelo_bx(v_m_126_, v___x_129_);
v___x_131_ = lean_nat_dec_eq(v___x_130_, v___x_129_);
lean_dec(v___x_129_);
lean_dec(v___x_130_);
return v___x_131_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_C___boxed(lean_object* v_m_132_){
_start:
{
uint8_t v_res_133_; lean_object* v_r_134_; 
v_res_133_ = lp_fitch_Fitch_Contramodelos_Modelo_C(v_m_132_);
lean_dec_ref(v_m_132_);
v_r_134_ = lean_box(v_res_133_);
return v_r_134_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_D___lam__0(lean_object* v_m_135_, lean_object* v_x_136_){
_start:
{
lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; uint8_t v___x_141_; 
v___x_137_ = lp_fitch_Fitch_Contramodelos_Modelo_neg(v_m_135_, v_x_136_);
v___x_138_ = lp_fitch_Fitch_Contramodelos_Modelo_bx(v_m_135_, v___x_137_);
v___x_139_ = lp_fitch_Fitch_Contramodelos_Modelo_dx(v_m_135_, v_x_136_);
v___x_140_ = lp_fitch_Fitch_Contramodelos_Modelo_neg(v_m_135_, v___x_139_);
lean_dec(v___x_139_);
v___x_141_ = lp_fitch_Fitch_Contramodelos_Modelo_le(v_m_135_, v___x_138_, v___x_140_);
lean_dec(v___x_140_);
lean_dec(v___x_138_);
return v___x_141_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_D___lam__0___boxed(lean_object* v_m_142_, lean_object* v_x_143_){
_start:
{
uint8_t v_res_144_; lean_object* v_r_145_; 
v_res_144_ = lp_fitch_Fitch_Contramodelos_Modelo_D___lam__0(v_m_142_, v_x_143_);
lean_dec_ref(v_m_142_);
v_r_145_ = lean_box(v_res_144_);
return v_r_145_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_D(lean_object* v_m_146_){
_start:
{
lean_object* v___f_147_; uint8_t v___x_148_; 
lean_inc_ref(v_m_146_);
v___f_147_ = lean_alloc_closure((void*)(lp_fitch_Fitch_Contramodelos_Modelo_D___lam__0___boxed), 2, 1);
lean_closure_set(v___f_147_, 0, v_m_146_);
v___x_148_ = lp_fitch_Fitch_Contramodelos_Modelo_todos(v_m_146_, v___f_147_);
return v___x_148_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_D___boxed(lean_object* v_m_149_){
_start:
{
uint8_t v_res_150_; lean_object* v_r_151_; 
v_res_150_ = lp_fitch_Fitch_Contramodelos_Modelo_D(v_m_149_);
v_r_151_ = lean_box(v_res_150_);
return v_r_151_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_KP___lam__0(lean_object* v_m_152_, lean_object* v_x_153_){
_start:
{
lean_object* v___x_154_; lean_object* v___x_155_; uint8_t v___x_156_; 
lean_inc(v_x_153_);
v___x_154_ = lp_fitch_Fitch_Contramodelos_Modelo_k(v_m_152_, v_x_153_);
v___x_155_ = lp_fitch_Fitch_Contramodelos_Modelo_dx(v_m_152_, v___x_154_);
v___x_156_ = lp_fitch_Fitch_Contramodelos_Modelo_le(v_m_152_, v_x_153_, v___x_155_);
lean_dec(v___x_155_);
lean_dec(v_x_153_);
return v___x_156_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_KP___lam__0___boxed(lean_object* v_m_157_, lean_object* v_x_158_){
_start:
{
uint8_t v_res_159_; lean_object* v_r_160_; 
v_res_159_ = lp_fitch_Fitch_Contramodelos_Modelo_KP___lam__0(v_m_157_, v_x_158_);
lean_dec_ref(v_m_157_);
v_r_160_ = lean_box(v_res_159_);
return v_r_160_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_KP(lean_object* v_m_161_){
_start:
{
lean_object* v___f_162_; uint8_t v___x_163_; 
lean_inc_ref(v_m_161_);
v___f_162_ = lean_alloc_closure((void*)(lp_fitch_Fitch_Contramodelos_Modelo_KP___lam__0___boxed), 2, 1);
lean_closure_set(v___f_162_, 0, v_m_161_);
v___x_163_ = lp_fitch_Fitch_Contramodelos_Modelo_todos(v_m_161_, v___f_162_);
return v___x_163_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_KP___boxed(lean_object* v_m_164_){
_start:
{
uint8_t v_res_165_; lean_object* v_r_166_; 
v_res_165_ = lp_fitch_Fitch_Contramodelos_Modelo_KP(v_m_164_);
v_r_166_ = lean_box(v_res_165_);
return v_r_166_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_CL(lean_object* v_m_167_){
_start:
{
uint8_t v_boole_168_; 
v_boole_168_ = lean_ctor_get_uint8(v_m_167_, sizeof(void*)*4);
return v_boole_168_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_CL___boxed(lean_object* v_m_169_){
_start:
{
uint8_t v_res_170_; lean_object* v_r_171_; 
v_res_170_ = lp_fitch_Fitch_Contramodelos_Modelo_CL(v_m_169_);
lean_dec_ref(v_m_169_);
v_r_171_ = lean_box(v_res_170_);
return v_r_171_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_noOmni___lam__0(lean_object* v_m_172_, lean_object* v_x_173_){
_start:
{
lean_object* v___x_174_; uint8_t v___x_175_; 
lean_inc(v_x_173_);
v___x_174_ = lp_fitch_Fitch_Contramodelos_Modelo_k(v_m_172_, v_x_173_);
v___x_175_ = lp_fitch_Fitch_Contramodelos_Modelo_le(v_m_172_, v_x_173_, v___x_174_);
lean_dec(v___x_174_);
lean_dec(v_x_173_);
return v___x_175_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_noOmni___lam__0___boxed(lean_object* v_m_176_, lean_object* v_x_177_){
_start:
{
uint8_t v_res_178_; lean_object* v_r_179_; 
v_res_178_ = lp_fitch_Fitch_Contramodelos_Modelo_noOmni___lam__0(v_m_176_, v_x_177_);
lean_dec_ref(v_m_176_);
v_r_179_ = lean_box(v_res_178_);
return v_r_179_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_noOmni(lean_object* v_m_180_){
_start:
{
lean_object* v___f_181_; uint8_t v___x_182_; 
lean_inc_ref(v_m_180_);
v___f_181_ = lean_alloc_closure((void*)(lp_fitch_Fitch_Contramodelos_Modelo_noOmni___lam__0___boxed), 2, 1);
lean_closure_set(v___f_181_, 0, v_m_180_);
v___x_182_ = lp_fitch_Fitch_Contramodelos_Modelo_todos(v_m_180_, v___f_181_);
if (v___x_182_ == 0)
{
uint8_t v___x_183_; 
v___x_183_ = 1;
return v___x_183_;
}
else
{
uint8_t v___x_184_; 
v___x_184_ = 0;
return v___x_184_;
}
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_noOmni___boxed(lean_object* v_m_185_){
_start:
{
uint8_t v_res_186_; lean_object* v_r_187_; 
v_res_186_ = lp_fitch_Fitch_Contramodelos_Modelo_noOmni(v_m_185_);
v_r_187_ = lean_box(v_res_186_);
return v_r_187_;
}
}
LEAN_EXPORT uint8_t lp_fitch_List_all___at___00Fitch_Contramodelos_Modelo_bien_spec__0(lean_object* v_m_188_, lean_object* v_x_189_){
_start:
{
if (lean_obj_tag(v_x_189_) == 0)
{
uint8_t v___x_190_; 
v___x_190_ = 1;
return v___x_190_;
}
else
{
lean_object* v_head_191_; lean_object* v_tail_192_; lean_object* v_N_193_; uint8_t v___x_194_; 
v_head_191_ = lean_ctor_get(v_x_189_, 0);
v_tail_192_ = lean_ctor_get(v_x_189_, 1);
v_N_193_ = lean_ctor_get(v_m_188_, 0);
v___x_194_ = lean_nat_dec_lt(v_head_191_, v_N_193_);
if (v___x_194_ == 0)
{
return v___x_194_;
}
else
{
v_x_189_ = v_tail_192_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_fitch_List_all___at___00Fitch_Contramodelos_Modelo_bien_spec__0___boxed(lean_object* v_m_196_, lean_object* v_x_197_){
_start:
{
uint8_t v_res_198_; lean_object* v_r_199_; 
v_res_198_ = lp_fitch_List_all___at___00Fitch_Contramodelos_Modelo_bien_spec__0(v_m_196_, v_x_197_);
lean_dec(v_x_197_);
lean_dec_ref(v_m_196_);
v_r_199_ = lean_box(v_res_198_);
return v_r_199_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Contramodelos_Modelo_bien(lean_object* v_m_200_){
_start:
{
lean_object* v_N_201_; lean_object* v_K_202_; lean_object* v_Bx_203_; lean_object* v_Dx_204_; uint8_t v___y_206_; lean_object* v___x_212_; uint8_t v___x_213_; 
v_N_201_ = lean_ctor_get(v_m_200_, 0);
v_K_202_ = lean_ctor_get(v_m_200_, 1);
v_Bx_203_ = lean_ctor_get(v_m_200_, 2);
v_Dx_204_ = lean_ctor_get(v_m_200_, 3);
v___x_212_ = l_List_lengthTR___redArg(v_K_202_);
v___x_213_ = lean_nat_dec_eq(v___x_212_, v_N_201_);
lean_dec(v___x_212_);
if (v___x_213_ == 0)
{
v___y_206_ = v___x_213_;
goto v___jp_205_;
}
else
{
lean_object* v___x_214_; uint8_t v___x_215_; 
v___x_214_ = l_List_lengthTR___redArg(v_Bx_203_);
v___x_215_ = lean_nat_dec_eq(v___x_214_, v_N_201_);
lean_dec(v___x_214_);
v___y_206_ = v___x_215_;
goto v___jp_205_;
}
v___jp_205_:
{
if (v___y_206_ == 0)
{
lean_dec_ref(v_m_200_);
return v___y_206_;
}
else
{
lean_object* v___x_207_; uint8_t v___x_208_; 
v___x_207_ = l_List_lengthTR___redArg(v_Dx_204_);
v___x_208_ = lean_nat_dec_eq(v___x_207_, v_N_201_);
lean_dec(v___x_207_);
if (v___x_208_ == 0)
{
lean_dec_ref(v_m_200_);
return v___x_208_;
}
else
{
lean_object* v___x_209_; lean_object* v___x_210_; uint8_t v___x_211_; 
lean_inc(v_Bx_203_);
lean_inc(v_K_202_);
v___x_209_ = l_List_appendTR___redArg(v_K_202_, v_Bx_203_);
lean_inc(v_Dx_204_);
v___x_210_ = l_List_appendTR___redArg(v___x_209_, v_Dx_204_);
v___x_211_ = lp_fitch_List_all___at___00Fitch_Contramodelos_Modelo_bien_spec__0(v_m_200_, v___x_210_);
lean_dec(v___x_210_);
lean_dec_ref(v_m_200_);
return v___x_211_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Contramodelos_Modelo_bien___boxed(lean_object* v_m_216_){
_start:
{
uint8_t v_res_217_; lean_object* v_r_218_; 
v_res_217_ = lp_fitch_Fitch_Contramodelos_Modelo_bien(v_m_216_);
v_r_218_ = lean_box(v_res_217_);
return v_r_218_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_fitch_Fitch_Contramodelos(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
