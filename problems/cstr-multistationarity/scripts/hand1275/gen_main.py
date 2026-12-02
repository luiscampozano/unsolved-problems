import sympy as sp, pickle
c=pickle.load(open('core.pkl','rb')); t=sp.Symbol('t')
def L(e): return sp.sstr(sp.expand(e)).replace('**','^')
import re
def at(e,v): return re.sub(r'\bt\b', v, L(e))
den,nY,nZ=c['den'],c['nY'],c['nZ']
args="k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2"; hargs="hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2"
prm="(k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ)"
pos="(hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2)"
def fA(x,y,z): return f"u0 - d0*{x} - 2*k2*{x}^2 + 2*k3*{y} - k4*{x}*{y} + k5*{z}^2"
def fB(x,y,z): return f"u1 - d1*{y} + k0*{x} - k1*{x}*{y} + k2*{x}^2 - k3*{y} - k4*{x}*{y} + k5*{z}^2"
def fC(x,y,z): return f"u2 - d2*{z} + 2*k4*{x}*{y} - 2*k5*{z}^2"
W="4*b^2*k1*k2*t + 2*b*d0*k1*t + 4*b*d1*k2*t + 4*b*k1*k2*t^2 + 2*d1*u0 + d1*u2 + 2*k3*u0 + 4*k3*u1 + 3*k3*u2"
s=f"""import CSTR.Hand1275Core
import CSTR.Field
import Mathlib.Tactic.FinCases

/-!
# Network 1275 by hand: A ⇌ A + B, 2A ⇌ B, A + B ⇌ 2C (fully open CSTR)

Two balances give B and C as rational functions of A; the steady states are then the admissible zeros of a
polynomial `P` in A. At every steady state `det(-J) > 0` (exact certificate, `det_pos`), which makes the slope
of `P` positive at each admissible zero (`slope_pos`); the admissible values of A form an interval, so `P`
crosses zero only once (`one_crossing`). This proves uniqueness for every sign pattern at once.
-/

namespace CSTR.Hand1275

set_option maxHeartbeats 40000000
set_option maxRecDepth 200000

/-- Two positive steady states of network 1275 coincide. -/
theorem core {prm} {pos} (x y z x' y' z' : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hx' : 0 < x') (hy' : 0 < y') (hz' : 0 < z')
    (hA : {fA('x','y','z')} = 0) (hB : {fB('x','y','z')} = 0) (hC : {fC('x','y','z')} = 0)
    (hA' : {fA("x'","y'","z'")} = 0) (hB' : {fB("x'","y'","z'")} = 0) (hC' : {fC("x'","y'","z'")} = 0) :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨hy1, hz1, hP1⟩ := reduce {args} {hargs} x y z hx hA hB hC
  obtain ⟨hy2, hz2, hP2⟩ := reduce {args} {hargs} x' y' z' hx' hA' hB' hC'
  have main : ∀ a b : ℝ, a < b → 0 < a → 0 < {at(nY,'a')} → 0 < {at(nZ,'b')} →
      P {args} a = 0 → P {args} b = 0 → False := by
    intro a b hab ha hYa hZb hPa hPb
    refine one_crossing (P {args}) (Pd {args}) a b hab (fun t _ => hasDerivAt_P {args} t) ?_ hPa hPb
    intro t ht hPt
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have hb : 0 < b := lt_trans ha hab
    have hYt : 0 < {at(nY,'t')} := by
      have e : {at(nY,'t')} = ({at(nY,'a')}) + (t - a) * (3*a*k2 + d0 + k0 + 3*k2*t) := by ring
      have : 0 ≤ (t - a) * (3*a*k2 + d0 + k0 + 3*k2*t) := mul_nonneg (by linarith [ht.1]) (by positivity)
      linarith
    have hZt : 0 < {at(nZ,'t')} := by
      have e : b * ({at(nZ,'t')}) = t * ({at(nZ,'b')}) + (b - t) * ({W}) := by ring
      have h1 : 0 ≤ (b - t) * ({W}) := mul_nonneg (by linarith [ht.2]) (by positivity)
      have h2 : 0 < t * ({at(nZ,'b')}) := mul_pos ht0 hZb
      have h3 : 0 < b * ({at(nZ,'t')}) := by linarith
      exact pos_of_mul_pos_right h3 hb.le
    exact slope_pos {args} {hargs} t ht0 hYt hZt hPt
  have den_pos : ∀ s : ℝ, 0 < s → 0 < {at(den,'s')} := fun s hs => by positivity
  have hYx : 0 < {at(nY,'x')} := by rw [← hy1]; exact mul_pos hy (den_pos x hx)
  have hYx' : 0 < {at(nY,"x'")} := by rw [← hy2]; exact mul_pos hy' (den_pos x' hx')
  have hZx : 0 < {at(nZ,'x')} := by rw [← hz1]; exact mul_pos hz (mul_pos hd2 (den_pos x hx))
  have hZx' : 0 < {at(nZ,"x'")} := by rw [← hz2]; exact mul_pos hz' (mul_pos hd2 (den_pos x' hx'))
  rcases lt_trichotomy x x' with h | h | h
  · exact (main x x' h hx hYx hZx' hP1 hP2).elim
  · subst h
    refine ⟨rfl, ?_, ?_⟩
    · exact mul_right_cancel₀ (den_pos x hx).ne' (hy1.trans hy2.symm)
    · exact mul_right_cancel₀ (mul_pos hd2 (den_pos x hx)).ne' (hz1.trans hz2.symm)
  · exact (main x' x h hx' hYx' hZx hP2 hP1).elim

theorem atmostone_1275 (k : Fin 6 → ℝ) (u d x y : Fin 3 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![1, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 6 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 1, 0], ![2, 0, 0], ![0, 0, 2], ![1, 1, 0]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![1, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 6 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 1, 0], ![2, 0, 0], ![0, 0, 2], ![1, 1, 0]] k u d y i = 0) : x = y := by
"""
sub=lambda e,v: e.replace('k0','k 0').replace('k1','k 1').replace('k2','k 2').replace('k3','k 3').replace('k4','k 4').replace('k5','k 5').replace('d0','d 0').replace('d1','d 1').replace('d2','d 2').replace('u0','u 0').replace('u1','u 1').replace('u2','u 2')
for nm,f,i in [('A',fA,0),('B',fB,1),('C',fC,2)]:
    for pt in 'xy':
        s+=f"  have E{nm}{pt} : {sub(f(f'{pt} 0',f'{pt} 1',f'{pt} 2'),pt)} = 0 := by\n    have h := hf{pt} {i}; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h\n"
s+="""  obtain ⟨h0, h1, h2⟩ := core (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) (d 0) (d 1) (d 2) (u 0) (u 1) (u 2)
    (hk 0) (hk 1) (hk 2) (hk 3) (hk 4) (hk 5) (hd 0) (hd 1) (hd 2) (hu 0) (hu 1) (hu 2)
    (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) (hx 0) (hx 1) (hx 2) (hy 0) (hy 1) (hy 2) EAx EBx ECx EAy EBy ECy
  funext i; fin_cases i <;> assumption

end CSTR.Hand1275
"""
open('Hand1275.lean','w').write(s)
