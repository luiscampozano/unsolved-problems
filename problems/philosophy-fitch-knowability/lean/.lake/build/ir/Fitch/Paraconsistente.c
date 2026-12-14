// Lean compiler output
// Module: Fitch.Paraconsistente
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
lean_object* l_List_lengthTR___redArg(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_List_getD___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_List_range(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_N;
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_d;
static const lean_ctor_object lp_fitch_Fitch_Paraconsistente_Kt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_fitch_Fitch_Paraconsistente_Kt___closed__0 = (const lean_object*)&lp_fitch_Fitch_Paraconsistente_Kt___closed__0_value;
static const lean_ctor_object lp_fitch_Fitch_Paraconsistente_Kt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Paraconsistente_Kt___closed__0_value)}};
static const lean_object* lp_fitch_Fitch_Paraconsistente_Kt___closed__1 = (const lean_object*)&lp_fitch_Fitch_Paraconsistente_Kt___closed__1_value;
static const lean_ctor_object lp_fitch_Fitch_Paraconsistente_Kt___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Paraconsistente_Kt___closed__1_value)}};
static const lean_object* lp_fitch_Fitch_Paraconsistente_Kt___closed__2 = (const lean_object*)&lp_fitch_Fitch_Paraconsistente_Kt___closed__2_value;
static const lean_ctor_object lp_fitch_Fitch_Paraconsistente_Kt___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Paraconsistente_Kt___closed__2_value)}};
static const lean_object* lp_fitch_Fitch_Paraconsistente_Kt___closed__3 = (const lean_object*)&lp_fitch_Fitch_Paraconsistente_Kt___closed__3_value;
static const lean_ctor_object lp_fitch_Fitch_Paraconsistente_Kt___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Paraconsistente_Kt___closed__3_value)}};
static const lean_object* lp_fitch_Fitch_Paraconsistente_Kt___closed__4 = (const lean_object*)&lp_fitch_Fitch_Paraconsistente_Kt___closed__4_value;
LEAN_EXPORT const lean_object* lp_fitch_Fitch_Paraconsistente_Kt = (const lean_object*)&lp_fitch_Fitch_Paraconsistente_Kt___closed__4_value;
static const lean_ctor_object lp_fitch_Fitch_Paraconsistente_Bt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Paraconsistente_Kt___closed__0_value)}};
static const lean_object* lp_fitch_Fitch_Paraconsistente_Bt___closed__0 = (const lean_object*)&lp_fitch_Fitch_Paraconsistente_Bt___closed__0_value;
static const lean_ctor_object lp_fitch_Fitch_Paraconsistente_Bt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Paraconsistente_Bt___closed__0_value)}};
static const lean_object* lp_fitch_Fitch_Paraconsistente_Bt___closed__1 = (const lean_object*)&lp_fitch_Fitch_Paraconsistente_Bt___closed__1_value;
static const lean_ctor_object lp_fitch_Fitch_Paraconsistente_Bt___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Paraconsistente_Bt___closed__1_value)}};
static const lean_object* lp_fitch_Fitch_Paraconsistente_Bt___closed__2 = (const lean_object*)&lp_fitch_Fitch_Paraconsistente_Bt___closed__2_value;
static const lean_ctor_object lp_fitch_Fitch_Paraconsistente_Bt___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Paraconsistente_Bt___closed__2_value)}};
static const lean_object* lp_fitch_Fitch_Paraconsistente_Bt___closed__3 = (const lean_object*)&lp_fitch_Fitch_Paraconsistente_Bt___closed__3_value;
LEAN_EXPORT const lean_object* lp_fitch_Fitch_Paraconsistente_Bt = (const lean_object*)&lp_fitch_Fitch_Paraconsistente_Bt___closed__3_value;
static const lean_ctor_object lp_fitch_Fitch_Paraconsistente_Dt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Paraconsistente_Bt___closed__1_value)}};
static const lean_object* lp_fitch_Fitch_Paraconsistente_Dt___closed__0 = (const lean_object*)&lp_fitch_Fitch_Paraconsistente_Dt___closed__0_value;
static const lean_ctor_object lp_fitch_Fitch_Paraconsistente_Dt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_fitch_Fitch_Paraconsistente_Dt___closed__0_value)}};
static const lean_object* lp_fitch_Fitch_Paraconsistente_Dt___closed__1 = (const lean_object*)&lp_fitch_Fitch_Paraconsistente_Dt___closed__1_value;
LEAN_EXPORT const lean_object* lp_fitch_Fitch_Paraconsistente_Dt = (const lean_object*)&lp_fitch_Fitch_Paraconsistente_Dt___closed__1_value;
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_k(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_bx(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_dx(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_ng(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_ng___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_fitch_List_all___at___00Fitch_Paraconsistente_todos_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_List_all___at___00Fitch_Paraconsistente_todos_spec__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t lp_fitch_Fitch_Paraconsistente_todos___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_fitch_Fitch_Paraconsistente_todos___closed__0;
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_todos(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_todos___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_fitch_List_any___at___00Fitch_Paraconsistente_alguno_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_List_any___at___00Fitch_Paraconsistente_alguno_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_alguno(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_alguno___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_A___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_A___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_A___lam__1(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_A___lam__1___boxed(lean_object*);
static const lean_closure_object lp_fitch_Fitch_Paraconsistente_A___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_fitch_Fitch_Paraconsistente_A___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_fitch_Fitch_Paraconsistente_A___closed__0 = (const lean_object*)&lp_fitch_Fitch_Paraconsistente_A___closed__0_value;
static lean_once_cell_t lp_fitch_Fitch_Paraconsistente_A___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t lp_fitch_Fitch_Paraconsistente_A___closed__1;
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_A;
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_B___lam__0(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_B___lam__0___boxed(lean_object*);
static const lean_closure_object lp_fitch_Fitch_Paraconsistente_B___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_fitch_Fitch_Paraconsistente_B___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_fitch_Fitch_Paraconsistente_B___closed__0 = (const lean_object*)&lp_fitch_Fitch_Paraconsistente_B___closed__0_value;
static lean_once_cell_t lp_fitch_Fitch_Paraconsistente_B___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t lp_fitch_Fitch_Paraconsistente_B___closed__1;
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_B;
static lean_once_cell_t lp_fitch_Fitch_Paraconsistente_C___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_fitch_Fitch_Paraconsistente_C___closed__0;
static lean_once_cell_t lp_fitch_Fitch_Paraconsistente_C___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t lp_fitch_Fitch_Paraconsistente_C___closed__1;
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_C;
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_D___lam__0(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_D___lam__0___boxed(lean_object*);
static const lean_closure_object lp_fitch_Fitch_Paraconsistente_D___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_fitch_Fitch_Paraconsistente_D___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_fitch_Fitch_Paraconsistente_D___closed__0 = (const lean_object*)&lp_fitch_Fitch_Paraconsistente_D___closed__0_value;
static lean_once_cell_t lp_fitch_Fitch_Paraconsistente_D___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t lp_fitch_Fitch_Paraconsistente_D___closed__1;
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_D;
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_KP___lam__0(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_KP___lam__0___boxed(lean_object*);
static const lean_closure_object lp_fitch_Fitch_Paraconsistente_KP___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_fitch_Fitch_Paraconsistente_KP___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_fitch_Fitch_Paraconsistente_KP___closed__0 = (const lean_object*)&lp_fitch_Fitch_Paraconsistente_KP___closed__0_value;
static lean_once_cell_t lp_fitch_Fitch_Paraconsistente_KP___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t lp_fitch_Fitch_Paraconsistente_KP___closed__1;
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_KP;
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_gluts___lam__0(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_gluts___lam__0___boxed(lean_object*);
static const lean_closure_object lp_fitch_Fitch_Paraconsistente_gluts___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_fitch_Fitch_Paraconsistente_gluts___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_fitch_Fitch_Paraconsistente_gluts___closed__0 = (const lean_object*)&lp_fitch_Fitch_Paraconsistente_gluts___closed__0_value;
static lean_once_cell_t lp_fitch_Fitch_Paraconsistente_gluts___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t lp_fitch_Fitch_Paraconsistente_gluts___closed__1;
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_gluts;
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_verdadNoSabida___lam__0(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_verdadNoSabida___lam__0___boxed(lean_object*);
static const lean_closure_object lp_fitch_Fitch_Paraconsistente_verdadNoSabida___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_fitch_Fitch_Paraconsistente_verdadNoSabida___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_fitch_Fitch_Paraconsistente_verdadNoSabida___closed__0 = (const lean_object*)&lp_fitch_Fitch_Paraconsistente_verdadNoSabida___closed__0_value;
static lean_once_cell_t lp_fitch_Fitch_Paraconsistente_verdadNoSabida___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t lp_fitch_Fitch_Paraconsistente_verdadNoSabida___closed__1;
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_verdadNoSabida;
LEAN_EXPORT uint8_t lp_fitch_List_all___at___00Fitch_Paraconsistente_bien_spec__0(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_List_all___at___00Fitch_Paraconsistente_bien_spec__0___boxed(lean_object*);
static lean_once_cell_t lp_fitch_Fitch_Paraconsistente_bien___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_fitch_Fitch_Paraconsistente_bien___closed__0;
static lean_once_cell_t lp_fitch_Fitch_Paraconsistente_bien___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t lp_fitch_Fitch_Paraconsistente_bien___closed__1;
static lean_once_cell_t lp_fitch_Fitch_Paraconsistente_bien___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_fitch_Fitch_Paraconsistente_bien___closed__2;
static lean_once_cell_t lp_fitch_Fitch_Paraconsistente_bien___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_fitch_Fitch_Paraconsistente_bien___closed__3;
static lean_once_cell_t lp_fitch_Fitch_Paraconsistente_bien___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t lp_fitch_Fitch_Paraconsistente_bien___closed__4;
static lean_once_cell_t lp_fitch_Fitch_Paraconsistente_bien___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_fitch_Fitch_Paraconsistente_bien___closed__5;
static lean_once_cell_t lp_fitch_Fitch_Paraconsistente_bien___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t lp_fitch_Fitch_Paraconsistente_bien___closed__6;
static lean_once_cell_t lp_fitch_Fitch_Paraconsistente_bien___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_fitch_Fitch_Paraconsistente_bien___closed__7;
static lean_once_cell_t lp_fitch_Fitch_Paraconsistente_bien___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t lp_fitch_Fitch_Paraconsistente_bien___closed__8;
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_bien;
static lean_object* _init_lp_fitch_Fitch_Paraconsistente_N(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = lean_unsigned_to_nat(5u);
return v___x_1_;
}
}
static lean_object* _init_lp_fitch_Fitch_Paraconsistente_d(void){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_unsigned_to_nat(2u);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_k(lean_object* v_x_39_){
_start:
{
lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; 
v___x_40_ = ((lean_object*)(lp_fitch_Fitch_Paraconsistente_Kt));
v___x_41_ = lean_unsigned_to_nat(0u);
v___x_42_ = l_List_getD___redArg(v___x_40_, v_x_39_, v___x_41_);
return v___x_42_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_bx(lean_object* v_x_43_){
_start:
{
lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_44_ = ((lean_object*)(lp_fitch_Fitch_Paraconsistente_Bt));
v___x_45_ = lean_unsigned_to_nat(0u);
v___x_46_ = l_List_getD___redArg(v___x_44_, v_x_43_, v___x_45_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_dx(lean_object* v_x_47_){
_start:
{
lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; 
v___x_48_ = ((lean_object*)(lp_fitch_Fitch_Paraconsistente_Dt));
v___x_49_ = lean_unsigned_to_nat(0u);
v___x_50_ = l_List_getD___redArg(v___x_48_, v_x_47_, v___x_49_);
return v___x_50_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_ng(lean_object* v_x_51_){
_start:
{
lean_object* v___x_52_; lean_object* v___x_53_; 
v___x_52_ = lean_unsigned_to_nat(4u);
v___x_53_ = lean_nat_sub(v___x_52_, v_x_51_);
return v___x_53_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_ng___boxed(lean_object* v_x_54_){
_start:
{
lean_object* v_res_55_; 
v_res_55_ = lp_fitch_Fitch_Paraconsistente_ng(v_x_54_);
lean_dec(v_x_54_);
return v_res_55_;
}
}
LEAN_EXPORT uint8_t lp_fitch_List_all___at___00Fitch_Paraconsistente_todos_spec__0(lean_object* v_P_56_, lean_object* v_x_57_){
_start:
{
if (lean_obj_tag(v_x_57_) == 0)
{
uint8_t v___x_58_; 
lean_dec_ref(v_P_56_);
v___x_58_ = 1;
return v___x_58_;
}
else
{
lean_object* v_head_59_; lean_object* v_tail_60_; lean_object* v___x_61_; uint8_t v___x_62_; 
v_head_59_ = lean_ctor_get(v_x_57_, 0);
lean_inc(v_head_59_);
v_tail_60_ = lean_ctor_get(v_x_57_, 1);
lean_inc(v_tail_60_);
lean_dec_ref_known(v_x_57_, 2);
lean_inc_ref(v_P_56_);
v___x_61_ = lean_apply_1(v_P_56_, v_head_59_);
v___x_62_ = lean_unbox(v___x_61_);
if (v___x_62_ == 0)
{
uint8_t v___x_63_; 
lean_dec(v_tail_60_);
lean_dec_ref(v_P_56_);
v___x_63_ = lean_unbox(v___x_61_);
return v___x_63_;
}
else
{
v_x_57_ = v_tail_60_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_fitch_List_all___at___00Fitch_Paraconsistente_todos_spec__0___boxed(lean_object* v_P_65_, lean_object* v_x_66_){
_start:
{
uint8_t v_res_67_; lean_object* v_r_68_; 
v_res_67_ = lp_fitch_List_all___at___00Fitch_Paraconsistente_todos_spec__0(v_P_65_, v_x_66_);
v_r_68_ = lean_box(v_res_67_);
return v_r_68_;
}
}
static lean_object* _init_lp_fitch_Fitch_Paraconsistente_todos___closed__0(void){
_start:
{
lean_object* v___x_69_; lean_object* v___x_70_; 
v___x_69_ = lean_unsigned_to_nat(5u);
v___x_70_ = l_List_range(v___x_69_);
return v___x_70_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_todos(lean_object* v_P_71_){
_start:
{
lean_object* v___x_72_; uint8_t v___x_73_; 
v___x_72_ = lean_obj_once(&lp_fitch_Fitch_Paraconsistente_todos___closed__0, &lp_fitch_Fitch_Paraconsistente_todos___closed__0_once, _init_lp_fitch_Fitch_Paraconsistente_todos___closed__0);
v___x_73_ = lp_fitch_List_all___at___00Fitch_Paraconsistente_todos_spec__0(v_P_71_, v___x_72_);
return v___x_73_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_todos___boxed(lean_object* v_P_74_){
_start:
{
uint8_t v_res_75_; lean_object* v_r_76_; 
v_res_75_ = lp_fitch_Fitch_Paraconsistente_todos(v_P_74_);
v_r_76_ = lean_box(v_res_75_);
return v_r_76_;
}
}
LEAN_EXPORT uint8_t lp_fitch_List_any___at___00Fitch_Paraconsistente_alguno_spec__0(lean_object* v_P_77_, lean_object* v_x_78_){
_start:
{
if (lean_obj_tag(v_x_78_) == 0)
{
uint8_t v___x_79_; 
lean_dec_ref(v_P_77_);
v___x_79_ = 0;
return v___x_79_;
}
else
{
lean_object* v_head_80_; lean_object* v_tail_81_; lean_object* v___x_82_; uint8_t v___x_83_; 
v_head_80_ = lean_ctor_get(v_x_78_, 0);
lean_inc(v_head_80_);
v_tail_81_ = lean_ctor_get(v_x_78_, 1);
lean_inc(v_tail_81_);
lean_dec_ref_known(v_x_78_, 2);
lean_inc_ref(v_P_77_);
v___x_82_ = lean_apply_1(v_P_77_, v_head_80_);
v___x_83_ = lean_unbox(v___x_82_);
if (v___x_83_ == 0)
{
v_x_78_ = v_tail_81_;
goto _start;
}
else
{
uint8_t v___x_85_; 
lean_dec(v_tail_81_);
lean_dec_ref(v_P_77_);
v___x_85_ = lean_unbox(v___x_82_);
return v___x_85_;
}
}
}
}
LEAN_EXPORT lean_object* lp_fitch_List_any___at___00Fitch_Paraconsistente_alguno_spec__0___boxed(lean_object* v_P_86_, lean_object* v_x_87_){
_start:
{
uint8_t v_res_88_; lean_object* v_r_89_; 
v_res_88_ = lp_fitch_List_any___at___00Fitch_Paraconsistente_alguno_spec__0(v_P_86_, v_x_87_);
v_r_89_ = lean_box(v_res_88_);
return v_r_89_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_alguno(lean_object* v_P_90_){
_start:
{
lean_object* v___x_91_; uint8_t v___x_92_; 
v___x_91_ = lean_obj_once(&lp_fitch_Fitch_Paraconsistente_todos___closed__0, &lp_fitch_Fitch_Paraconsistente_todos___closed__0_once, _init_lp_fitch_Fitch_Paraconsistente_todos___closed__0);
v___x_92_ = lp_fitch_List_any___at___00Fitch_Paraconsistente_alguno_spec__0(v_P_90_, v___x_91_);
return v___x_92_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_alguno___boxed(lean_object* v_P_93_){
_start:
{
uint8_t v_res_94_; lean_object* v_r_95_; 
v_res_94_ = lp_fitch_Fitch_Paraconsistente_alguno(v_P_93_);
v_r_95_ = lean_box(v_res_94_);
return v_r_95_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_A___lam__0(lean_object* v_x_96_, lean_object* v_y_97_){
_start:
{
lean_object* v___y_99_; uint8_t v___x_106_; 
v___x_106_ = lean_nat_dec_le(v_x_96_, v_y_97_);
if (v___x_106_ == 0)
{
lean_inc(v_y_97_);
v___y_99_ = v_y_97_;
goto v___jp_98_;
}
else
{
lean_inc(v_x_96_);
v___y_99_ = v_x_96_;
goto v___jp_98_;
}
v___jp_98_:
{
lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; uint8_t v___x_103_; 
v___x_100_ = lp_fitch_Fitch_Paraconsistente_k(v___y_99_);
v___x_101_ = lp_fitch_Fitch_Paraconsistente_k(v_x_96_);
v___x_102_ = lp_fitch_Fitch_Paraconsistente_k(v_y_97_);
v___x_103_ = lean_nat_dec_le(v___x_101_, v___x_102_);
if (v___x_103_ == 0)
{
uint8_t v___x_104_; 
lean_dec(v___x_101_);
v___x_104_ = lean_nat_dec_le(v___x_100_, v___x_102_);
lean_dec(v___x_102_);
lean_dec(v___x_100_);
return v___x_104_;
}
else
{
uint8_t v___x_105_; 
lean_dec(v___x_102_);
v___x_105_ = lean_nat_dec_le(v___x_100_, v___x_101_);
lean_dec(v___x_101_);
lean_dec(v___x_100_);
return v___x_105_;
}
}
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_A___lam__0___boxed(lean_object* v_x_107_, lean_object* v_y_108_){
_start:
{
uint8_t v_res_109_; lean_object* v_r_110_; 
v_res_109_ = lp_fitch_Fitch_Paraconsistente_A___lam__0(v_x_107_, v_y_108_);
v_r_110_ = lean_box(v_res_109_);
return v_r_110_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_A___lam__1(lean_object* v_x_111_){
_start:
{
lean_object* v___f_112_; uint8_t v___x_113_; 
v___f_112_ = lean_alloc_closure((void*)(lp_fitch_Fitch_Paraconsistente_A___lam__0___boxed), 2, 1);
lean_closure_set(v___f_112_, 0, v_x_111_);
v___x_113_ = lp_fitch_Fitch_Paraconsistente_todos(v___f_112_);
return v___x_113_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_A___lam__1___boxed(lean_object* v_x_114_){
_start:
{
uint8_t v_res_115_; lean_object* v_r_116_; 
v_res_115_ = lp_fitch_Fitch_Paraconsistente_A___lam__1(v_x_114_);
v_r_116_ = lean_box(v_res_115_);
return v_r_116_;
}
}
static uint8_t _init_lp_fitch_Fitch_Paraconsistente_A___closed__1(void){
_start:
{
lean_object* v___f_118_; uint8_t v___x_119_; 
v___f_118_ = ((lean_object*)(lp_fitch_Fitch_Paraconsistente_A___closed__0));
v___x_119_ = lp_fitch_Fitch_Paraconsistente_todos(v___f_118_);
return v___x_119_;
}
}
static uint8_t _init_lp_fitch_Fitch_Paraconsistente_A(void){
_start:
{
uint8_t v___x_120_; 
v___x_120_ = lean_uint8_once(&lp_fitch_Fitch_Paraconsistente_A___closed__1, &lp_fitch_Fitch_Paraconsistente_A___closed__1_once, _init_lp_fitch_Fitch_Paraconsistente_A___closed__1);
return v___x_120_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_B___lam__0(lean_object* v_x_121_){
_start:
{
lean_object* v___x_122_; uint8_t v___x_123_; 
lean_inc(v_x_121_);
v___x_122_ = lp_fitch_Fitch_Paraconsistente_k(v_x_121_);
v___x_123_ = lean_nat_dec_le(v___x_122_, v_x_121_);
lean_dec(v_x_121_);
lean_dec(v___x_122_);
return v___x_123_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_B___lam__0___boxed(lean_object* v_x_124_){
_start:
{
uint8_t v_res_125_; lean_object* v_r_126_; 
v_res_125_ = lp_fitch_Fitch_Paraconsistente_B___lam__0(v_x_124_);
v_r_126_ = lean_box(v_res_125_);
return v_r_126_;
}
}
static uint8_t _init_lp_fitch_Fitch_Paraconsistente_B___closed__1(void){
_start:
{
lean_object* v___f_128_; uint8_t v___x_129_; 
v___f_128_ = ((lean_object*)(lp_fitch_Fitch_Paraconsistente_B___closed__0));
v___x_129_ = lp_fitch_Fitch_Paraconsistente_todos(v___f_128_);
return v___x_129_;
}
}
static uint8_t _init_lp_fitch_Fitch_Paraconsistente_B(void){
_start:
{
uint8_t v___x_130_; 
v___x_130_ = lean_uint8_once(&lp_fitch_Fitch_Paraconsistente_B___closed__1, &lp_fitch_Fitch_Paraconsistente_B___closed__1_once, _init_lp_fitch_Fitch_Paraconsistente_B___closed__1);
return v___x_130_;
}
}
static lean_object* _init_lp_fitch_Fitch_Paraconsistente_C___closed__0(void){
_start:
{
lean_object* v___x_131_; lean_object* v___x_132_; 
v___x_131_ = lean_unsigned_to_nat(4u);
v___x_132_ = lp_fitch_Fitch_Paraconsistente_bx(v___x_131_);
return v___x_132_;
}
}
static uint8_t _init_lp_fitch_Fitch_Paraconsistente_C___closed__1(void){
_start:
{
lean_object* v___x_133_; lean_object* v___x_134_; uint8_t v___x_135_; 
v___x_133_ = lean_unsigned_to_nat(4u);
v___x_134_ = lean_obj_once(&lp_fitch_Fitch_Paraconsistente_C___closed__0, &lp_fitch_Fitch_Paraconsistente_C___closed__0_once, _init_lp_fitch_Fitch_Paraconsistente_C___closed__0);
v___x_135_ = lean_nat_dec_eq(v___x_134_, v___x_133_);
return v___x_135_;
}
}
static uint8_t _init_lp_fitch_Fitch_Paraconsistente_C(void){
_start:
{
uint8_t v___x_136_; 
v___x_136_ = lean_uint8_once(&lp_fitch_Fitch_Paraconsistente_C___closed__1, &lp_fitch_Fitch_Paraconsistente_C___closed__1_once, _init_lp_fitch_Fitch_Paraconsistente_C___closed__1);
return v___x_136_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_D___lam__0(lean_object* v_x_137_){
_start:
{
lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; uint8_t v___x_142_; 
v___x_138_ = lp_fitch_Fitch_Paraconsistente_ng(v_x_137_);
v___x_139_ = lp_fitch_Fitch_Paraconsistente_bx(v___x_138_);
v___x_140_ = lp_fitch_Fitch_Paraconsistente_dx(v_x_137_);
v___x_141_ = lp_fitch_Fitch_Paraconsistente_ng(v___x_140_);
lean_dec(v___x_140_);
v___x_142_ = lean_nat_dec_le(v___x_139_, v___x_141_);
lean_dec(v___x_141_);
lean_dec(v___x_139_);
return v___x_142_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_D___lam__0___boxed(lean_object* v_x_143_){
_start:
{
uint8_t v_res_144_; lean_object* v_r_145_; 
v_res_144_ = lp_fitch_Fitch_Paraconsistente_D___lam__0(v_x_143_);
v_r_145_ = lean_box(v_res_144_);
return v_r_145_;
}
}
static uint8_t _init_lp_fitch_Fitch_Paraconsistente_D___closed__1(void){
_start:
{
lean_object* v___f_147_; uint8_t v___x_148_; 
v___f_147_ = ((lean_object*)(lp_fitch_Fitch_Paraconsistente_D___closed__0));
v___x_148_ = lp_fitch_Fitch_Paraconsistente_todos(v___f_147_);
return v___x_148_;
}
}
static uint8_t _init_lp_fitch_Fitch_Paraconsistente_D(void){
_start:
{
uint8_t v___x_149_; 
v___x_149_ = lean_uint8_once(&lp_fitch_Fitch_Paraconsistente_D___closed__1, &lp_fitch_Fitch_Paraconsistente_D___closed__1_once, _init_lp_fitch_Fitch_Paraconsistente_D___closed__1);
return v___x_149_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_KP___lam__0(lean_object* v_x_150_){
_start:
{
lean_object* v___x_151_; lean_object* v___x_152_; uint8_t v___x_153_; 
lean_inc(v_x_150_);
v___x_151_ = lp_fitch_Fitch_Paraconsistente_k(v_x_150_);
v___x_152_ = lp_fitch_Fitch_Paraconsistente_dx(v___x_151_);
v___x_153_ = lean_nat_dec_le(v_x_150_, v___x_152_);
lean_dec(v___x_152_);
lean_dec(v_x_150_);
return v___x_153_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_KP___lam__0___boxed(lean_object* v_x_154_){
_start:
{
uint8_t v_res_155_; lean_object* v_r_156_; 
v_res_155_ = lp_fitch_Fitch_Paraconsistente_KP___lam__0(v_x_154_);
v_r_156_ = lean_box(v_res_155_);
return v_r_156_;
}
}
static uint8_t _init_lp_fitch_Fitch_Paraconsistente_KP___closed__1(void){
_start:
{
lean_object* v___f_158_; uint8_t v___x_159_; 
v___f_158_ = ((lean_object*)(lp_fitch_Fitch_Paraconsistente_KP___closed__0));
v___x_159_ = lp_fitch_Fitch_Paraconsistente_todos(v___f_158_);
return v___x_159_;
}
}
static uint8_t _init_lp_fitch_Fitch_Paraconsistente_KP(void){
_start:
{
uint8_t v___x_160_; 
v___x_160_ = lean_uint8_once(&lp_fitch_Fitch_Paraconsistente_KP___closed__1, &lp_fitch_Fitch_Paraconsistente_KP___closed__1_once, _init_lp_fitch_Fitch_Paraconsistente_KP___closed__1);
return v___x_160_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_gluts___lam__0(lean_object* v_x_161_){
_start:
{
lean_object* v___x_162_; uint8_t v___x_163_; 
v___x_162_ = lean_unsigned_to_nat(2u);
v___x_163_ = lean_nat_dec_le(v___x_162_, v_x_161_);
if (v___x_163_ == 0)
{
return v___x_163_;
}
else
{
lean_object* v___x_164_; uint8_t v___x_165_; 
v___x_164_ = lp_fitch_Fitch_Paraconsistente_ng(v_x_161_);
v___x_165_ = lean_nat_dec_le(v___x_162_, v___x_164_);
lean_dec(v___x_164_);
return v___x_165_;
}
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_gluts___lam__0___boxed(lean_object* v_x_166_){
_start:
{
uint8_t v_res_167_; lean_object* v_r_168_; 
v_res_167_ = lp_fitch_Fitch_Paraconsistente_gluts___lam__0(v_x_166_);
lean_dec(v_x_166_);
v_r_168_ = lean_box(v_res_167_);
return v_r_168_;
}
}
static uint8_t _init_lp_fitch_Fitch_Paraconsistente_gluts___closed__1(void){
_start:
{
lean_object* v___f_170_; uint8_t v___x_171_; 
v___f_170_ = ((lean_object*)(lp_fitch_Fitch_Paraconsistente_gluts___closed__0));
v___x_171_ = lp_fitch_Fitch_Paraconsistente_alguno(v___f_170_);
return v___x_171_;
}
}
static uint8_t _init_lp_fitch_Fitch_Paraconsistente_gluts(void){
_start:
{
uint8_t v___x_172_; 
v___x_172_ = lean_uint8_once(&lp_fitch_Fitch_Paraconsistente_gluts___closed__1, &lp_fitch_Fitch_Paraconsistente_gluts___closed__1_once, _init_lp_fitch_Fitch_Paraconsistente_gluts___closed__1);
return v___x_172_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Paraconsistente_verdadNoSabida___lam__0(lean_object* v_x_173_){
_start:
{
uint8_t v___y_175_; lean_object* v___x_179_; uint8_t v___x_180_; 
v___x_179_ = lean_unsigned_to_nat(2u);
v___x_180_ = lean_nat_dec_le(v___x_179_, v_x_173_);
if (v___x_180_ == 0)
{
v___y_175_ = v___x_180_;
goto v___jp_174_;
}
else
{
lean_object* v___x_181_; uint8_t v___x_182_; 
v___x_181_ = lp_fitch_Fitch_Paraconsistente_ng(v_x_173_);
v___x_182_ = lean_nat_dec_lt(v___x_181_, v___x_179_);
lean_dec(v___x_181_);
v___y_175_ = v___x_182_;
goto v___jp_174_;
}
v___jp_174_:
{
if (v___y_175_ == 0)
{
lean_dec(v_x_173_);
return v___y_175_;
}
else
{
lean_object* v___x_176_; lean_object* v___x_177_; uint8_t v___x_178_; 
v___x_176_ = lp_fitch_Fitch_Paraconsistente_k(v_x_173_);
v___x_177_ = lean_unsigned_to_nat(2u);
v___x_178_ = lean_nat_dec_lt(v___x_176_, v___x_177_);
lean_dec(v___x_176_);
return v___x_178_;
}
}
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Paraconsistente_verdadNoSabida___lam__0___boxed(lean_object* v_x_183_){
_start:
{
uint8_t v_res_184_; lean_object* v_r_185_; 
v_res_184_ = lp_fitch_Fitch_Paraconsistente_verdadNoSabida___lam__0(v_x_183_);
v_r_185_ = lean_box(v_res_184_);
return v_r_185_;
}
}
static uint8_t _init_lp_fitch_Fitch_Paraconsistente_verdadNoSabida___closed__1(void){
_start:
{
lean_object* v___f_187_; uint8_t v___x_188_; 
v___f_187_ = ((lean_object*)(lp_fitch_Fitch_Paraconsistente_verdadNoSabida___closed__0));
v___x_188_ = lp_fitch_Fitch_Paraconsistente_alguno(v___f_187_);
return v___x_188_;
}
}
static uint8_t _init_lp_fitch_Fitch_Paraconsistente_verdadNoSabida(void){
_start:
{
uint8_t v___x_189_; 
v___x_189_ = lean_uint8_once(&lp_fitch_Fitch_Paraconsistente_verdadNoSabida___closed__1, &lp_fitch_Fitch_Paraconsistente_verdadNoSabida___closed__1_once, _init_lp_fitch_Fitch_Paraconsistente_verdadNoSabida___closed__1);
return v___x_189_;
}
}
LEAN_EXPORT uint8_t lp_fitch_List_all___at___00Fitch_Paraconsistente_bien_spec__0(lean_object* v_x_190_){
_start:
{
if (lean_obj_tag(v_x_190_) == 0)
{
uint8_t v___x_191_; 
v___x_191_ = 1;
return v___x_191_;
}
else
{
lean_object* v_head_192_; lean_object* v_tail_193_; lean_object* v___x_194_; uint8_t v___x_195_; 
v_head_192_ = lean_ctor_get(v_x_190_, 0);
v_tail_193_ = lean_ctor_get(v_x_190_, 1);
v___x_194_ = lean_unsigned_to_nat(5u);
v___x_195_ = lean_nat_dec_lt(v_head_192_, v___x_194_);
if (v___x_195_ == 0)
{
return v___x_195_;
}
else
{
v_x_190_ = v_tail_193_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_fitch_List_all___at___00Fitch_Paraconsistente_bien_spec__0___boxed(lean_object* v_x_197_){
_start:
{
uint8_t v_res_198_; lean_object* v_r_199_; 
v_res_198_ = lp_fitch_List_all___at___00Fitch_Paraconsistente_bien_spec__0(v_x_197_);
lean_dec(v_x_197_);
v_r_199_ = lean_box(v_res_198_);
return v_r_199_;
}
}
static lean_object* _init_lp_fitch_Fitch_Paraconsistente_bien___closed__0(void){
_start:
{
lean_object* v___x_200_; lean_object* v___x_201_; 
v___x_200_ = ((lean_object*)(lp_fitch_Fitch_Paraconsistente_Dt));
v___x_201_ = l_List_lengthTR___redArg(v___x_200_);
return v___x_201_;
}
}
static uint8_t _init_lp_fitch_Fitch_Paraconsistente_bien___closed__1(void){
_start:
{
lean_object* v___x_202_; lean_object* v___x_203_; uint8_t v___x_204_; 
v___x_202_ = lean_unsigned_to_nat(5u);
v___x_203_ = lean_obj_once(&lp_fitch_Fitch_Paraconsistente_bien___closed__0, &lp_fitch_Fitch_Paraconsistente_bien___closed__0_once, _init_lp_fitch_Fitch_Paraconsistente_bien___closed__0);
v___x_204_ = lean_nat_dec_eq(v___x_203_, v___x_202_);
return v___x_204_;
}
}
static lean_object* _init_lp_fitch_Fitch_Paraconsistente_bien___closed__2(void){
_start:
{
lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; 
v___x_205_ = ((lean_object*)(lp_fitch_Fitch_Paraconsistente_Bt));
v___x_206_ = ((lean_object*)(lp_fitch_Fitch_Paraconsistente_Kt));
v___x_207_ = l_List_appendTR___redArg(v___x_206_, v___x_205_);
return v___x_207_;
}
}
static lean_object* _init_lp_fitch_Fitch_Paraconsistente_bien___closed__3(void){
_start:
{
lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; 
v___x_208_ = ((lean_object*)(lp_fitch_Fitch_Paraconsistente_Dt));
v___x_209_ = lean_obj_once(&lp_fitch_Fitch_Paraconsistente_bien___closed__2, &lp_fitch_Fitch_Paraconsistente_bien___closed__2_once, _init_lp_fitch_Fitch_Paraconsistente_bien___closed__2);
v___x_210_ = l_List_appendTR___redArg(v___x_209_, v___x_208_);
return v___x_210_;
}
}
static uint8_t _init_lp_fitch_Fitch_Paraconsistente_bien___closed__4(void){
_start:
{
lean_object* v___x_211_; uint8_t v___x_212_; 
v___x_211_ = lean_obj_once(&lp_fitch_Fitch_Paraconsistente_bien___closed__3, &lp_fitch_Fitch_Paraconsistente_bien___closed__3_once, _init_lp_fitch_Fitch_Paraconsistente_bien___closed__3);
v___x_212_ = lp_fitch_List_all___at___00Fitch_Paraconsistente_bien_spec__0(v___x_211_);
return v___x_212_;
}
}
static lean_object* _init_lp_fitch_Fitch_Paraconsistente_bien___closed__5(void){
_start:
{
lean_object* v___x_213_; lean_object* v___x_214_; 
v___x_213_ = ((lean_object*)(lp_fitch_Fitch_Paraconsistente_Kt));
v___x_214_ = l_List_lengthTR___redArg(v___x_213_);
return v___x_214_;
}
}
static uint8_t _init_lp_fitch_Fitch_Paraconsistente_bien___closed__6(void){
_start:
{
lean_object* v___x_215_; lean_object* v___x_216_; uint8_t v___x_217_; 
v___x_215_ = lean_unsigned_to_nat(5u);
v___x_216_ = lean_obj_once(&lp_fitch_Fitch_Paraconsistente_bien___closed__5, &lp_fitch_Fitch_Paraconsistente_bien___closed__5_once, _init_lp_fitch_Fitch_Paraconsistente_bien___closed__5);
v___x_217_ = lean_nat_dec_eq(v___x_216_, v___x_215_);
return v___x_217_;
}
}
static lean_object* _init_lp_fitch_Fitch_Paraconsistente_bien___closed__7(void){
_start:
{
lean_object* v___x_218_; lean_object* v___x_219_; 
v___x_218_ = ((lean_object*)(lp_fitch_Fitch_Paraconsistente_Bt));
v___x_219_ = l_List_lengthTR___redArg(v___x_218_);
return v___x_219_;
}
}
static uint8_t _init_lp_fitch_Fitch_Paraconsistente_bien___closed__8(void){
_start:
{
lean_object* v___x_220_; lean_object* v___x_221_; uint8_t v___x_222_; 
v___x_220_ = lean_unsigned_to_nat(5u);
v___x_221_ = lean_obj_once(&lp_fitch_Fitch_Paraconsistente_bien___closed__7, &lp_fitch_Fitch_Paraconsistente_bien___closed__7_once, _init_lp_fitch_Fitch_Paraconsistente_bien___closed__7);
v___x_222_ = lean_nat_dec_eq(v___x_221_, v___x_220_);
return v___x_222_;
}
}
static uint8_t _init_lp_fitch_Fitch_Paraconsistente_bien(void){
_start:
{
uint8_t v___y_224_; uint8_t v___x_227_; 
v___x_227_ = lean_uint8_once(&lp_fitch_Fitch_Paraconsistente_bien___closed__6, &lp_fitch_Fitch_Paraconsistente_bien___closed__6_once, _init_lp_fitch_Fitch_Paraconsistente_bien___closed__6);
if (v___x_227_ == 0)
{
v___y_224_ = v___x_227_;
goto v___jp_223_;
}
else
{
uint8_t v___x_228_; 
v___x_228_ = lean_uint8_once(&lp_fitch_Fitch_Paraconsistente_bien___closed__8, &lp_fitch_Fitch_Paraconsistente_bien___closed__8_once, _init_lp_fitch_Fitch_Paraconsistente_bien___closed__8);
v___y_224_ = v___x_228_;
goto v___jp_223_;
}
v___jp_223_:
{
if (v___y_224_ == 0)
{
return v___y_224_;
}
else
{
uint8_t v___x_225_; 
v___x_225_ = lean_uint8_once(&lp_fitch_Fitch_Paraconsistente_bien___closed__1, &lp_fitch_Fitch_Paraconsistente_bien___closed__1_once, _init_lp_fitch_Fitch_Paraconsistente_bien___closed__1);
if (v___x_225_ == 0)
{
return v___x_225_;
}
else
{
uint8_t v___x_226_; 
v___x_226_ = lean_uint8_once(&lp_fitch_Fitch_Paraconsistente_bien___closed__4, &lp_fitch_Fitch_Paraconsistente_bien___closed__4_once, _init_lp_fitch_Fitch_Paraconsistente_bien___closed__4);
return v___x_226_;
}
}
}
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_fitch_Fitch_Paraconsistente(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
lp_fitch_Fitch_Paraconsistente_N = _init_lp_fitch_Fitch_Paraconsistente_N();
lean_mark_persistent(lp_fitch_Fitch_Paraconsistente_N);
lp_fitch_Fitch_Paraconsistente_d = _init_lp_fitch_Fitch_Paraconsistente_d();
lean_mark_persistent(lp_fitch_Fitch_Paraconsistente_d);
lp_fitch_Fitch_Paraconsistente_A = _init_lp_fitch_Fitch_Paraconsistente_A();
lp_fitch_Fitch_Paraconsistente_B = _init_lp_fitch_Fitch_Paraconsistente_B();
lp_fitch_Fitch_Paraconsistente_C = _init_lp_fitch_Fitch_Paraconsistente_C();
lp_fitch_Fitch_Paraconsistente_D = _init_lp_fitch_Fitch_Paraconsistente_D();
lp_fitch_Fitch_Paraconsistente_KP = _init_lp_fitch_Fitch_Paraconsistente_KP();
lp_fitch_Fitch_Paraconsistente_gluts = _init_lp_fitch_Fitch_Paraconsistente_gluts();
lp_fitch_Fitch_Paraconsistente_verdadNoSabida = _init_lp_fitch_Fitch_Paraconsistente_verdadNoSabida();
lp_fitch_Fitch_Paraconsistente_bien = _init_lp_fitch_Fitch_Paraconsistente_bien();
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
