// Lean compiler output
// Module: Fitch.Venganzas
// Imports: public import Init public meta import Init public import Fitch.Kripke public import Fitch.Salidas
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
lean_object* l_List_finRange(lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Venganzas_rKd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Venganzas_rKd___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Venganzas_rMd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Venganzas_rMd___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Venganzas_pd(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Venganzas_pd___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_fitch_List_all___at___00Fitch_Venganzas_kd_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_List_all___at___00Fitch_Venganzas_kd_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_fitch_Fitch_Venganzas_kd___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_fitch_Fitch_Venganzas_kd___closed__0;
LEAN_EXPORT uint8_t lp_fitch_Fitch_Venganzas_kd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Venganzas_kd___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_List_any___at___00Fitch_Venganzas_diad_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_List_any___at___00Fitch_Venganzas_diad_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Venganzas_diad(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_Venganzas_diad___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_fitch_Fitch_Venganzas_rKd(lean_object* v_a_1_, lean_object* v_b_2_){
_start:
{
uint8_t v___x_3_; 
v___x_3_ = lean_nat_dec_eq(v_a_1_, v_b_2_);
if (v___x_3_ == 0)
{
lean_object* v___x_4_; uint8_t v___x_5_; 
v___x_4_ = lean_unsigned_to_nat(2u);
v___x_5_ = lean_nat_dec_eq(v_a_1_, v___x_4_);
return v___x_5_;
}
else
{
return v___x_3_;
}
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Venganzas_rKd___boxed(lean_object* v_a_6_, lean_object* v_b_7_){
_start:
{
uint8_t v_res_8_; lean_object* v_r_9_; 
v_res_8_ = lp_fitch_Fitch_Venganzas_rKd(v_a_6_, v_b_7_);
lean_dec(v_b_7_);
lean_dec(v_a_6_);
v_r_9_ = lean_box(v_res_8_);
return v_r_9_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Venganzas_rMd(lean_object* v_a_10_, lean_object* v_b_11_){
_start:
{
uint8_t v___y_13_; uint8_t v___y_19_; lean_object* v___x_23_; uint8_t v___x_24_; 
v___x_23_ = lean_unsigned_to_nat(0u);
v___x_24_ = lean_nat_dec_eq(v_a_10_, v___x_23_);
if (v___x_24_ == 0)
{
v___y_19_ = v___x_24_;
goto v___jp_18_;
}
else
{
uint8_t v___x_25_; 
v___x_25_ = lean_nat_dec_eq(v_b_11_, v___x_23_);
v___y_19_ = v___x_25_;
goto v___jp_18_;
}
v___jp_12_:
{
if (v___y_13_ == 0)
{
lean_object* v___x_14_; uint8_t v___x_15_; 
v___x_14_ = lean_unsigned_to_nat(2u);
v___x_15_ = lean_nat_dec_eq(v_a_10_, v___x_14_);
if (v___x_15_ == 0)
{
return v___x_15_;
}
else
{
lean_object* v___x_16_; uint8_t v___x_17_; 
v___x_16_ = lean_unsigned_to_nat(0u);
v___x_17_ = lean_nat_dec_eq(v_b_11_, v___x_16_);
return v___x_17_;
}
}
else
{
return v___y_13_;
}
}
v___jp_18_:
{
if (v___y_19_ == 0)
{
lean_object* v___x_20_; uint8_t v___x_21_; 
v___x_20_ = lean_unsigned_to_nat(1u);
v___x_21_ = lean_nat_dec_eq(v_a_10_, v___x_20_);
if (v___x_21_ == 0)
{
v___y_13_ = v___x_21_;
goto v___jp_12_;
}
else
{
uint8_t v___x_22_; 
v___x_22_ = lean_nat_dec_eq(v_b_11_, v___x_20_);
v___y_13_ = v___x_22_;
goto v___jp_12_;
}
}
else
{
return v___y_19_;
}
}
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Venganzas_rMd___boxed(lean_object* v_a_26_, lean_object* v_b_27_){
_start:
{
uint8_t v_res_28_; lean_object* v_r_29_; 
v_res_28_ = lp_fitch_Fitch_Venganzas_rMd(v_a_26_, v_b_27_);
lean_dec(v_b_27_);
lean_dec(v_a_26_);
v_r_29_ = lean_box(v_res_28_);
return v_r_29_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Venganzas_pd(lean_object* v_a_30_){
_start:
{
lean_object* v___x_31_; uint8_t v___x_32_; 
v___x_31_ = lean_unsigned_to_nat(1u);
v___x_32_ = lean_nat_dec_eq(v_a_30_, v___x_31_);
if (v___x_32_ == 0)
{
uint8_t v___x_33_; 
v___x_33_ = 1;
return v___x_33_;
}
else
{
uint8_t v___x_34_; 
v___x_34_ = 0;
return v___x_34_;
}
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Venganzas_pd___boxed(lean_object* v_a_35_){
_start:
{
uint8_t v_res_36_; lean_object* v_r_37_; 
v_res_36_ = lp_fitch_Fitch_Venganzas_pd(v_a_35_);
lean_dec(v_a_35_);
v_r_37_ = lean_box(v_res_36_);
return v_r_37_;
}
}
LEAN_EXPORT uint8_t lp_fitch_List_all___at___00Fitch_Venganzas_kd_spec__0(lean_object* v_a_38_, lean_object* v_q_39_, lean_object* v_x_40_){
_start:
{
if (lean_obj_tag(v_x_40_) == 0)
{
uint8_t v___x_41_; 
lean_dec_ref(v_q_39_);
v___x_41_ = 1;
return v___x_41_;
}
else
{
lean_object* v_head_42_; lean_object* v_tail_43_; uint8_t v___x_44_; 
v_head_42_ = lean_ctor_get(v_x_40_, 0);
lean_inc(v_head_42_);
v_tail_43_ = lean_ctor_get(v_x_40_, 1);
lean_inc(v_tail_43_);
lean_dec_ref_known(v_x_40_, 2);
v___x_44_ = lp_fitch_Fitch_Venganzas_rKd(v_a_38_, v_head_42_);
if (v___x_44_ == 0)
{
lean_dec(v_head_42_);
v_x_40_ = v_tail_43_;
goto _start;
}
else
{
lean_object* v___x_46_; uint8_t v___x_47_; 
lean_inc_ref(v_q_39_);
v___x_46_ = lean_apply_1(v_q_39_, v_head_42_);
v___x_47_ = lean_unbox(v___x_46_);
if (v___x_47_ == 0)
{
uint8_t v___x_48_; 
lean_dec(v_tail_43_);
lean_dec_ref(v_q_39_);
v___x_48_ = lean_unbox(v___x_46_);
return v___x_48_;
}
else
{
v_x_40_ = v_tail_43_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_fitch_List_all___at___00Fitch_Venganzas_kd_spec__0___boxed(lean_object* v_a_50_, lean_object* v_q_51_, lean_object* v_x_52_){
_start:
{
uint8_t v_res_53_; lean_object* v_r_54_; 
v_res_53_ = lp_fitch_List_all___at___00Fitch_Venganzas_kd_spec__0(v_a_50_, v_q_51_, v_x_52_);
lean_dec(v_a_50_);
v_r_54_ = lean_box(v_res_53_);
return v_r_54_;
}
}
static lean_object* _init_lp_fitch_Fitch_Venganzas_kd___closed__0(void){
_start:
{
lean_object* v___x_55_; lean_object* v___x_56_; 
v___x_55_ = lean_unsigned_to_nat(3u);
v___x_56_ = l_List_finRange(v___x_55_);
return v___x_56_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Venganzas_kd(lean_object* v_q_57_, lean_object* v_a_58_){
_start:
{
lean_object* v___x_59_; uint8_t v___x_60_; 
v___x_59_ = lean_obj_once(&lp_fitch_Fitch_Venganzas_kd___closed__0, &lp_fitch_Fitch_Venganzas_kd___closed__0_once, _init_lp_fitch_Fitch_Venganzas_kd___closed__0);
v___x_60_ = lp_fitch_List_all___at___00Fitch_Venganzas_kd_spec__0(v_a_58_, v_q_57_, v___x_59_);
return v___x_60_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Venganzas_kd___boxed(lean_object* v_q_61_, lean_object* v_a_62_){
_start:
{
uint8_t v_res_63_; lean_object* v_r_64_; 
v_res_63_ = lp_fitch_Fitch_Venganzas_kd(v_q_61_, v_a_62_);
lean_dec(v_a_62_);
v_r_64_ = lean_box(v_res_63_);
return v_r_64_;
}
}
LEAN_EXPORT uint8_t lp_fitch_List_any___at___00Fitch_Venganzas_diad_spec__0(lean_object* v_a_65_, lean_object* v_q_66_, lean_object* v_x_67_){
_start:
{
if (lean_obj_tag(v_x_67_) == 0)
{
uint8_t v___x_68_; 
lean_dec_ref(v_q_66_);
v___x_68_ = 0;
return v___x_68_;
}
else
{
lean_object* v_head_69_; lean_object* v_tail_70_; uint8_t v___y_72_; uint8_t v___x_74_; 
v_head_69_ = lean_ctor_get(v_x_67_, 0);
lean_inc(v_head_69_);
v_tail_70_ = lean_ctor_get(v_x_67_, 1);
lean_inc(v_tail_70_);
lean_dec_ref_known(v_x_67_, 2);
v___x_74_ = lp_fitch_Fitch_Venganzas_rMd(v_a_65_, v_head_69_);
if (v___x_74_ == 0)
{
lean_dec(v_head_69_);
v___y_72_ = v___x_74_;
goto v___jp_71_;
}
else
{
lean_object* v___x_75_; uint8_t v___x_76_; 
lean_inc_ref(v_q_66_);
v___x_75_ = lean_apply_1(v_q_66_, v_head_69_);
v___x_76_ = lean_unbox(v___x_75_);
v___y_72_ = v___x_76_;
goto v___jp_71_;
}
v___jp_71_:
{
if (v___y_72_ == 0)
{
v_x_67_ = v_tail_70_;
goto _start;
}
else
{
lean_dec(v_tail_70_);
lean_dec_ref(v_q_66_);
return v___y_72_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_fitch_List_any___at___00Fitch_Venganzas_diad_spec__0___boxed(lean_object* v_a_77_, lean_object* v_q_78_, lean_object* v_x_79_){
_start:
{
uint8_t v_res_80_; lean_object* v_r_81_; 
v_res_80_ = lp_fitch_List_any___at___00Fitch_Venganzas_diad_spec__0(v_a_77_, v_q_78_, v_x_79_);
lean_dec(v_a_77_);
v_r_81_ = lean_box(v_res_80_);
return v_r_81_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_Venganzas_diad(lean_object* v_q_82_, lean_object* v_a_83_){
_start:
{
lean_object* v___x_84_; uint8_t v___x_85_; 
v___x_84_ = lean_obj_once(&lp_fitch_Fitch_Venganzas_kd___closed__0, &lp_fitch_Fitch_Venganzas_kd___closed__0_once, _init_lp_fitch_Fitch_Venganzas_kd___closed__0);
v___x_85_ = lp_fitch_List_any___at___00Fitch_Venganzas_diad_spec__0(v_a_83_, v_q_82_, v___x_84_);
return v___x_85_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_Venganzas_diad___boxed(lean_object* v_q_86_, lean_object* v_a_87_){
_start:
{
uint8_t v_res_88_; lean_object* v_r_89_; 
v_res_88_ = lp_fitch_Fitch_Venganzas_diad(v_q_86_, v_a_87_);
lean_dec(v_a_87_);
v_r_89_ = lean_box(v_res_88_);
return v_r_89_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_fitch_Fitch_Kripke(uint8_t builtin);
lean_object* initialize_fitch_Fitch_Salidas(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_fitch_Fitch_Venganzas(uint8_t builtin) {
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
res = initialize_fitch_Fitch_Salidas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
