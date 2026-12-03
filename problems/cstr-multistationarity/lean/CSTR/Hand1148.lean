import CSTR.Hand1148Curve

namespace CSTR.Hand1148

set_option maxHeartbeats 40000000
set_option maxRecDepth 200000

theorem z_facts (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (t : ℝ) (hr : 0 < r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) :
    0 < Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t ∧ 4 * k5 * (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) ^ 2 + d2 * Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t = r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t :=
  root_pos (4 * k5) d2 (r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t) (by positivity) hd2 hr

theorem on_curve (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (eA : -d0*x + k0*x - k1*x^2 - 2*k2*x^2 + 2*k3*y*z + u0 = 0) (eB : -d1*y + k2*x^2 - k3*y*z - 2*k4*y^2 + 2*k5*z^2 + u1 = 0) (eC : -d2*z + k2*x^2 - k3*y*z + 2*k4*y^2 - 2*k5*z^2 + u2 = 0) :
    x = Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 y ∧ z = Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 y ∧ Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 y = 0 ∧ 0 < r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 y ∧ 0 < N k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 y := by
  have hq1 : 4 * k5 * z ^ 2 + d2 * z = r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 y := by simp only [r]; linear_combination eB - eC
  have hzZ : z = Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 y := root_eq _ _ _ z (by positivity) hd2 hz hq1
  have hq2 : 2 * k2 * x ^ 2 = N k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 y := by simp only [N]; rw [← hzZ]; linear_combination eB + eC
  have hxX : x = Xf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 y := by
    unfold Xf; rw [← hq2, show 2 * k2 * x ^ 2 / (2 * k2) = x ^ 2 by field_simp]; exact (Real.sqrt_sq hx.le).symm
  refine ⟨hxX, hzZ, ?_, by rw [← hq1]; positivity, by rw [← hq2]; positivity⟩
  unfold Psi; rw [← hxX, ← hzZ]; linear_combination eA

theorem core (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (x y z x' y' z' : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hx' : 0 < x') (hy' : 0 < y') (hz' : 0 < z')
    (eA : -d0*x + k0*x - k1*x^2 - 2*k2*x^2 + 2*k3*y*z + u0 = 0) (eB : -d1*y + k2*x^2 - k3*y*z - 2*k4*y^2 + 2*k5*z^2 + u1 = 0) (eC : -d2*z + k2*x^2 - k3*y*z + 2*k4*y^2 - 2*k5*z^2 + u2 = 0)
    (eA' : -d0*x' + k0*x' - k1*x'^2 - 2*k2*x'^2 + 2*k3*y'*z' + u0 = 0) (eB' : -d1*y' + k2*x'^2 - k3*y'*z' - 2*k4*y'^2 + 2*k5*z'^2 + u1 = 0) (eC' : -d2*z' + k2*x'^2 - k3*y'*z' + 2*k4*y'^2 - 2*k5*z'^2 + u2 = 0) :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := on_curve k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 x y z hx hy hz eA eB eC
  obtain ⟨h1', h2', h3', h4', h5'⟩ := on_curve k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 x' y' z' hx' hy' hz' eA' eB' eC'
  have main : ∀ a b : ℝ, a < b → 0 < a → 0 < r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 a → 0 < N k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 a → Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 a = 0 → Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 b = 0 → False := by
    intro a b hab ha hra hNa hPa hPb
    have hadm : ∀ t ∈ Set.Icc a b, 0 < t ∧ 0 < r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t ∧ 0 < N k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t := by
      intro t ht
      have t0 : 0 < t := lt_of_lt_of_le ha ht.1
      have hrt : r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 a ≤ r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t := by
        have e : r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t = r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 a + (t - a) * (4 * k4 * (t + a) + d1) := by simp only [r]; ring
        have : 0 ≤ (t - a) * (4 * k4 * (t + a) + d1) := mul_nonneg (by linarith [ht.1]) (by positivity)
        linarith
      have hrt' : 0 < r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t := by linarith
      obtain ⟨za, eza⟩ := z_facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 a hra
      obtain ⟨zt, ezt⟩ := z_facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t hrt'
      have hzz : Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 a ≤ Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t := by
        have key : (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t - Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 a) * (4 * k5 * (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t + Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 a) + d2) = r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t - r k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 a := by
          linear_combination ezt - eza
        have hf : 0 < 4 * k5 * (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t + Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 a) + d2 := by positivity
        by_contra hc; push Not at hc
        have : (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t - Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 a) * (4 * k5 * (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t + Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 a) + d2) < 0 :=
          mul_neg_of_neg_of_pos (by linarith) hf
        linarith
      refine ⟨t0, hrt', ?_⟩
      have e : N k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t - N k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 a = d1 * (t - a) + d2 * (Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t - Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 a) + 2 * k3 * (t * Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t - a * Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 a) := by
        simp only [N]; ring
      have : a * Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 a ≤ t * Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t := mul_le_mul ht.1 hzz za.le t0.le
      nlinarith [ht.1, mul_nonneg (sub_nonneg.2 ht.1) hd1.le, mul_nonneg (sub_nonneg.2 hzz) hd2.le]
    have hd : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => -Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) (-deriv (Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) t) t := by
      intro t ht
      obtain ⟨x1, x2, x3⟩ := hadm t ht
      obtain ⟨xd, zd, hdt, -, -⟩ := deriv_facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t x1 x2 x3
      exact (hdt.differentiableAt.hasDerivAt).neg
    refine one_crossing (fun s => -Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) (fun s => -deriv (Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) s) a b hab hd ?_ (by simp [hPa]) (by simp [hPb])
    intro t ht h0
    obtain ⟨x1, x2, x3⟩ := hadm t ht
    obtain ⟨p, hp, hneg⟩ := slope_neg k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t x1 x2 x3 (by simpa using h0)
    rw [hp.deriv]; linarith
  rcases lt_trichotomy y y' with h | h | h
  · exact (main y y' h hy h4 h5 h3 h3').elim
  · subst h; exact ⟨h1.trans h1'.symm, rfl, h2.trans h2'.symm⟩
  · exact (main y' y h hy' h4' h5' h3' h3).elim

theorem atmostone_1148 (k : Fin 6 → ℝ) (u d x y : Fin 3 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![1, 0, 0], ![2, 0, 0], ![2, 0, 0], ![0, 1, 1], ![0, 2, 0], ![0, 0, 2]] : Fin 6 → Fin 3 → ℕ) ![![2, 0, 0], ![1, 0, 0], ![0, 1, 1], ![2, 0, 0], ![0, 0, 2], ![0, 2, 0]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![1, 0, 0], ![2, 0, 0], ![2, 0, 0], ![0, 1, 1], ![0, 2, 0], ![0, 0, 2]] : Fin 6 → Fin 3 → ℕ) ![![2, 0, 0], ![1, 0, 0], ![0, 1, 1], ![2, 0, 0], ![0, 0, 2], ![0, 2, 0]] k u d y i = 0) : x = y := by
  have EAx : -d 0*x 0 + k 0*x 0 - k 1*x 0^2 - 2*k 2*x 0^2 + 2*k 3*x 1*x 2 + u 0 = 0 := by
    have h := hfx 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have EAy : -d 0*y 0 + k 0*y 0 - k 1*y 0^2 - 2*k 2*y 0^2 + 2*k 3*y 1*y 2 + u 0 = 0 := by
    have h := hfy 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have EBx : -d 1*x 1 + k 2*x 0^2 - k 3*x 1*x 2 - 2*k 4*x 1^2 + 2*k 5*x 2^2 + u 1 = 0 := by
    have h := hfx 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have EBy : -d 1*y 1 + k 2*y 0^2 - k 3*y 1*y 2 - 2*k 4*y 1^2 + 2*k 5*y 2^2 + u 1 = 0 := by
    have h := hfy 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have ECx : -d 2*x 2 + k 2*x 0^2 - k 3*x 1*x 2 + 2*k 4*x 1^2 - 2*k 5*x 2^2 + u 2 = 0 := by
    have h := hfx 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have ECy : -d 2*y 2 + k 2*y 0^2 - k 3*y 1*y 2 + 2*k 4*y 1^2 - 2*k 5*y 2^2 + u 2 = 0 := by
    have h := hfy 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  obtain ⟨h0, h1, h2⟩ := core (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) (d 0) (d 1) (d 2) (u 0) (u 1) (u 2)
    (hk 0) (hk 1) (hk 2) (hk 3) (hk 4) (hk 5) (hd 0) (hd 1) (hd 2) (hu 0) (hu 1) (hu 2)
    (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) (hx 0) (hx 1) (hx 2) (hy 0) (hy 1) (hy 2) EAx EBx ECx EAy EBy ECy
  funext i; fin_cases i <;> assumption

end CSTR.Hand1148
