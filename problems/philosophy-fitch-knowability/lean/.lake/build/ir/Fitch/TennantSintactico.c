// Lean compiler output
// Module: Fitch.TennantSintactico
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
lean_object* lean_nat_mod(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
static lean_once_cell_t lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRkT___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRkT___closed__0;
LEAN_EXPORT uint8_t lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRkT(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRkT___boxed(lean_object*, lean_object*);
static lean_once_cell_t lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRmT___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRmT___closed__0;
LEAN_EXPORT uint8_t lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRmT(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRmT___boxed(lean_object*, lean_object*);
static lean_once_cell_t lp_fitch_Fitch_TennantSintactico_instDecidablePredFinOfNatNatPT___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_fitch_Fitch_TennantSintactico_instDecidablePredFinOfNatNatPT___closed__0;
LEAN_EXPORT uint8_t lp_fitch_Fitch_TennantSintactico_instDecidablePredFinOfNatNatPT(lean_object*);
LEAN_EXPORT lean_object* lp_fitch_Fitch_TennantSintactico_instDecidablePredFinOfNatNatPT___boxed(lean_object*);
static lean_object* _init_lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRkT___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_1_ = lean_unsigned_to_nat(3u);
v___x_2_ = lean_unsigned_to_nat(0u);
v___x_3_ = lean_nat_mod(v___x_2_, v___x_1_);
return v___x_3_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRkT(lean_object* v_a_4_, lean_object* v_b_5_){
_start:
{
lean_object* v___x_12_; uint8_t v___x_13_; 
v___x_12_ = lean_obj_once(&lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRkT___closed__0, &lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRkT___closed__0_once, _init_lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRkT___closed__0);
v___x_13_ = lean_nat_dec_eq(v_a_4_, v___x_12_);
if (v___x_13_ == 0)
{
goto v___jp_6_;
}
else
{
uint8_t v___x_14_; 
v___x_14_ = lean_nat_dec_eq(v_b_5_, v___x_12_);
if (v___x_14_ == 0)
{
goto v___jp_6_;
}
else
{
return v___x_14_;
}
}
v___jp_6_:
{
lean_object* v___x_7_; uint8_t v___x_8_; 
v___x_7_ = lean_obj_once(&lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRkT___closed__0, &lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRkT___closed__0_once, _init_lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRkT___closed__0);
v___x_8_ = lean_nat_dec_eq(v_a_4_, v___x_7_);
if (v___x_8_ == 0)
{
uint8_t v___x_9_; 
v___x_9_ = lean_nat_dec_eq(v_b_5_, v___x_7_);
if (v___x_9_ == 0)
{
uint8_t v___x_10_; 
v___x_10_ = 1;
return v___x_10_;
}
else
{
return v___x_8_;
}
}
else
{
uint8_t v___x_11_; 
v___x_11_ = 0;
return v___x_11_;
}
}
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRkT___boxed(lean_object* v_a_15_, lean_object* v_b_16_){
_start:
{
uint8_t v_res_17_; lean_object* v_r_18_; 
v_res_17_ = lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRkT(v_a_15_, v_b_16_);
lean_dec(v_b_16_);
lean_dec(v_a_15_);
v_r_18_ = lean_box(v_res_17_);
return v_r_18_;
}
}
static lean_object* _init_lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRmT___closed__0(void){
_start:
{
lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; 
v___x_19_ = lean_unsigned_to_nat(3u);
v___x_20_ = lean_unsigned_to_nat(2u);
v___x_21_ = lean_nat_mod(v___x_20_, v___x_19_);
return v___x_21_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRmT(lean_object* v_a_22_, lean_object* v_b_23_){
_start:
{
lean_object* v___x_28_; uint8_t v___x_29_; 
v___x_28_ = lean_obj_once(&lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRmT___closed__0, &lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRmT___closed__0_once, _init_lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRmT___closed__0);
v___x_29_ = lean_nat_dec_eq(v_a_22_, v___x_28_);
if (v___x_29_ == 0)
{
uint8_t v___x_30_; 
v___x_30_ = lean_nat_dec_eq(v_b_23_, v___x_28_);
if (v___x_30_ == 0)
{
uint8_t v___x_31_; 
v___x_31_ = 1;
return v___x_31_;
}
else
{
goto v___jp_24_;
}
}
else
{
goto v___jp_24_;
}
v___jp_24_:
{
lean_object* v___x_25_; uint8_t v___x_26_; 
v___x_25_ = lean_obj_once(&lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRmT___closed__0, &lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRmT___closed__0_once, _init_lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRmT___closed__0);
v___x_26_ = lean_nat_dec_eq(v_a_22_, v___x_25_);
if (v___x_26_ == 0)
{
return v___x_26_;
}
else
{
uint8_t v___x_27_; 
v___x_27_ = lean_nat_dec_eq(v_b_23_, v___x_25_);
return v___x_27_;
}
}
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRmT___boxed(lean_object* v_a_32_, lean_object* v_b_33_){
_start:
{
uint8_t v_res_34_; lean_object* v_r_35_; 
v_res_34_ = lp_fitch_Fitch_TennantSintactico_instDecidableRelFinOfNatNatRmT(v_a_32_, v_b_33_);
lean_dec(v_b_33_);
lean_dec(v_a_32_);
v_r_35_ = lean_box(v_res_34_);
return v_r_35_;
}
}
static lean_object* _init_lp_fitch_Fitch_TennantSintactico_instDecidablePredFinOfNatNatPT___closed__0(void){
_start:
{
lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; 
v___x_36_ = lean_unsigned_to_nat(3u);
v___x_37_ = lean_unsigned_to_nat(1u);
v___x_38_ = lean_nat_mod(v___x_37_, v___x_36_);
return v___x_38_;
}
}
LEAN_EXPORT uint8_t lp_fitch_Fitch_TennantSintactico_instDecidablePredFinOfNatNatPT(lean_object* v_a_39_){
_start:
{
lean_object* v___x_40_; uint8_t v___x_41_; 
v___x_40_ = lean_obj_once(&lp_fitch_Fitch_TennantSintactico_instDecidablePredFinOfNatNatPT___closed__0, &lp_fitch_Fitch_TennantSintactico_instDecidablePredFinOfNatNatPT___closed__0_once, _init_lp_fitch_Fitch_TennantSintactico_instDecidablePredFinOfNatNatPT___closed__0);
v___x_41_ = lean_nat_dec_eq(v_a_39_, v___x_40_);
return v___x_41_;
}
}
LEAN_EXPORT lean_object* lp_fitch_Fitch_TennantSintactico_instDecidablePredFinOfNatNatPT___boxed(lean_object* v_a_42_){
_start:
{
uint8_t v_res_43_; lean_object* v_r_44_; 
v_res_43_ = lp_fitch_Fitch_TennantSintactico_instDecidablePredFinOfNatNatPT(v_a_42_);
lean_dec(v_a_42_);
v_r_44_ = lean_box(v_res_43_);
return v_r_44_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_fitch_Fitch_Kripke(uint8_t builtin);
lean_object* initialize_fitch_Fitch_Salidas(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_fitch_Fitch_TennantSintactico(uint8_t builtin) {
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
