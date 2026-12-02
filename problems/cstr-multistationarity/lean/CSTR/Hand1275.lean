import CSTR.Hand1275Core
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
theorem core (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (x y z x' y' z' : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hx' : 0 < x') (hy' : 0 < y') (hz' : 0 < z')
    (hA : u0 - d0*x - 2*k2*x^2 + 2*k3*y - k4*x*y + k5*z^2 = 0) (hB : u1 - d1*y + k0*x - k1*x*y + k2*x^2 - k3*y - k4*x*y + k5*z^2 = 0) (hC : u2 - d2*z + 2*k4*x*y - 2*k5*z^2 = 0)
    (hA' : u0 - d0*x' - 2*k2*x'^2 + 2*k3*y' - k4*x'*y' + k5*z'^2 = 0) (hB' : u1 - d1*y' + k0*x' - k1*x'*y' + k2*x'^2 - k3*y' - k4*x'*y' + k5*z'^2 = 0) (hC' : u2 - d2*z' + 2*k4*x'*y' - 2*k5*z'^2 = 0) :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨hy1, hz1, hP1⟩ := reduce k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 x y z hx hA hB hC
  obtain ⟨hy2, hz2, hP2⟩ := reduce k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 x' y' z' hx' hA' hB' hC'
  have main : ∀ a b : ℝ, a < b → 0 < a → 0 < d0*a + k0*a + 3*k2*a^2 - u0 + u1 → 0 < -2*d0*d1*b - 2*d0*k1*b^2 - 2*d0*k3*b - 4*d1*k2*b^2 + 2*d1*u0 + d1*u2 + 4*k0*k3*b - 4*k1*k2*b^3 + 2*k1*b*u0 + k1*b*u2 + 2*k3*u0 + 4*k3*u1 + 3*k3*u2 →
      P k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 a = 0 → P k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 b = 0 → False := by
    intro a b hab ha hYa hZb hPa hPb
    refine one_crossing (P k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) (Pd k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) a b hab (fun t _ => hasDerivAt_P k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) ?_ hPa hPb
    intro t ht hPt
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have hb : 0 < b := lt_trans ha hab
    have hYt : 0 < d0*t + k0*t + 3*k2*t^2 - u0 + u1 := by
      have e : d0*t + k0*t + 3*k2*t^2 - u0 + u1 = (d0*a + k0*a + 3*k2*a^2 - u0 + u1) + (t - a) * (3*a*k2 + d0 + k0 + 3*k2*t) := by ring
      have : 0 ≤ (t - a) * (3*a*k2 + d0 + k0 + 3*k2*t) := mul_nonneg (by linarith [ht.1]) (by positivity)
      linarith
    have hZt : 0 < -2*d0*d1*t - 2*d0*k1*t^2 - 2*d0*k3*t - 4*d1*k2*t^2 + 2*d1*u0 + d1*u2 + 4*k0*k3*t - 4*k1*k2*t^3 + 2*k1*t*u0 + k1*t*u2 + 2*k3*u0 + 4*k3*u1 + 3*k3*u2 := by
      have e : b * (-2*d0*d1*t - 2*d0*k1*t^2 - 2*d0*k3*t - 4*d1*k2*t^2 + 2*d1*u0 + d1*u2 + 4*k0*k3*t - 4*k1*k2*t^3 + 2*k1*t*u0 + k1*t*u2 + 2*k3*u0 + 4*k3*u1 + 3*k3*u2) = t * (-2*d0*d1*b - 2*d0*k1*b^2 - 2*d0*k3*b - 4*d1*k2*b^2 + 2*d1*u0 + d1*u2 + 4*k0*k3*b - 4*k1*k2*b^3 + 2*k1*b*u0 + k1*b*u2 + 2*k3*u0 + 4*k3*u1 + 3*k3*u2) + (b - t) * (4*b^2*k1*k2*t + 2*b*d0*k1*t + 4*b*d1*k2*t + 4*b*k1*k2*t^2 + 2*d1*u0 + d1*u2 + 2*k3*u0 + 4*k3*u1 + 3*k3*u2) := by ring
      have h1 : 0 ≤ (b - t) * (4*b^2*k1*k2*t + 2*b*d0*k1*t + 4*b*d1*k2*t + 4*b*k1*k2*t^2 + 2*d1*u0 + d1*u2 + 2*k3*u0 + 4*k3*u1 + 3*k3*u2) := mul_nonneg (by linarith [ht.2]) (by positivity)
      have h2 : 0 < t * (-2*d0*d1*b - 2*d0*k1*b^2 - 2*d0*k3*b - 4*d1*k2*b^2 + 2*d1*u0 + d1*u2 + 4*k0*k3*b - 4*k1*k2*b^3 + 2*k1*b*u0 + k1*b*u2 + 2*k3*u0 + 4*k3*u1 + 3*k3*u2) := mul_pos ht0 hZb
      have h3 : 0 < b * (-2*d0*d1*t - 2*d0*k1*t^2 - 2*d0*k3*t - 4*d1*k2*t^2 + 2*d1*u0 + d1*u2 + 4*k0*k3*t - 4*k1*k2*t^3 + 2*k1*t*u0 + k1*t*u2 + 2*k3*u0 + 4*k3*u1 + 3*k3*u2) := by linarith
      exact pos_of_mul_pos_right h3 hb.le
    exact slope_pos k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t ht0 hYt hZt hPt
  have den_pos : ∀ s : ℝ, 0 < s → 0 < d1 + k1*s + 3*k3 := fun s hs => by positivity
  have hYx : 0 < d0*x + k0*x + 3*k2*x^2 - u0 + u1 := by rw [← hy1]; exact mul_pos hy (den_pos x hx)
  have hYx' : 0 < d0*x' + k0*x' + 3*k2*x'^2 - u0 + u1 := by rw [← hy2]; exact mul_pos hy' (den_pos x' hx')
  have hZx : 0 < -2*d0*d1*x - 2*d0*k1*x^2 - 2*d0*k3*x - 4*d1*k2*x^2 + 2*d1*u0 + d1*u2 + 4*k0*k3*x - 4*k1*k2*x^3 + 2*k1*x*u0 + k1*x*u2 + 2*k3*u0 + 4*k3*u1 + 3*k3*u2 := by rw [← hz1]; exact mul_pos hz (mul_pos hd2 (den_pos x hx))
  have hZx' : 0 < -2*d0*d1*x' - 2*d0*k1*x'^2 - 2*d0*k3*x' - 4*d1*k2*x'^2 + 2*d1*u0 + d1*u2 + 4*k0*k3*x' - 4*k1*k2*x'^3 + 2*k1*x'*u0 + k1*x'*u2 + 2*k3*u0 + 4*k3*u1 + 3*k3*u2 := by rw [← hz2]; exact mul_pos hz' (mul_pos hd2 (den_pos x' hx'))
  rcases lt_trichotomy x x' with h | h | h
  · exact (main x x' h hx hYx hZx' hP1 hP2).elim
  · subst h
    refine ⟨rfl, ?_, ?_⟩
    · exact mul_right_cancel₀ (den_pos x hx).ne' (hy1.trans hy2.symm)
    · exact mul_right_cancel₀ (mul_pos hd2 (den_pos x hx)).ne' (hz1.trans hz2.symm)
  · exact (main x' x h hx' hYx' hZx hP2 hP1).elim

theorem atmostone_1275 (k : Fin 6 → ℝ) (u d x y : Fin 3 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![1, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 6 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 1, 0], ![2, 0, 0], ![0, 0, 2], ![1, 1, 0]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![1, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 6 → Fin 3 → ℕ) ![![1, 1, 0], ![1, 0, 0], ![0, 1, 0], ![2, 0, 0], ![0, 0, 2], ![1, 1, 0]] k u d y i = 0) : x = y := by
  have EAx : u 0 - d 0*x 0 - 2*k 2*x 0^2 + 2*k 3*x 1 - k 4*x 0*x 1 + k 5*x 2^2 = 0 := by
    have h := hfx 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have EAy : u 0 - d 0*y 0 - 2*k 2*y 0^2 + 2*k 3*y 1 - k 4*y 0*y 1 + k 5*y 2^2 = 0 := by
    have h := hfy 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have EBx : u 1 - d 1*x 1 + k 0*x 0 - k 1*x 0*x 1 + k 2*x 0^2 - k 3*x 1 - k 4*x 0*x 1 + k 5*x 2^2 = 0 := by
    have h := hfx 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have EBy : u 1 - d 1*y 1 + k 0*y 0 - k 1*y 0*y 1 + k 2*y 0^2 - k 3*y 1 - k 4*y 0*y 1 + k 5*y 2^2 = 0 := by
    have h := hfy 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have ECx : u 2 - d 2*x 2 + 2*k 4*x 0*x 1 - 2*k 5*x 2^2 = 0 := by
    have h := hfx 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have ECy : u 2 - d 2*y 2 + 2*k 4*y 0*y 1 - 2*k 5*y 2^2 = 0 := by
    have h := hfy 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  obtain ⟨h0, h1, h2⟩ := core (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) (d 0) (d 1) (d 2) (u 0) (u 1) (u 2)
    (hk 0) (hk 1) (hk 2) (hk 3) (hk 4) (hk 5) (hd 0) (hd 1) (hd 2) (hu 0) (hu 1) (hu 2)
    (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) (hx 0) (hx 1) (hx 2) (hy 0) (hy 1) (hy 2) EAx EBx ECx EAy EBy ECy
  funext i; fin_cases i <;> assumption

end CSTR.Hand1275
