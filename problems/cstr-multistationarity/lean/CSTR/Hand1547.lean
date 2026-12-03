import CSTR.Hand1547Curve

namespace CSTR.Hand1547

set_option maxHeartbeats 40000000
set_option maxRecDepth 200000

theorem on_curve (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (eA : -d0*x - k0*x + k1*y^2 - 2*k2*x^2 + 2*k3*y - k4*x*y + k5*z^2 + u0 = 0) (eB : -d1*y + 2*k0*x - 2*k1*y^2 + k2*x^2 - k3*y - k4*x*y + k5*z^2 + u1 = 0) (eC : -d2*z + 2*k4*x*y - 2*k5*z^2 + u2 = 0) :
    y = Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x ∧ z = Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x ∧ Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x = 0 ∧ 0 < hA k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x := by
  have hQ1 : 3 * k1 * y ^ 2 + (d1 + 3 * k3) * y = hA k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x := by simp only [hA]; linear_combination eA - eB
  have hyY : y = Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x := root_eq _ _ _ y (by positivity) (by positivity) hy hQ1
  have hQ2 : 2 * k5 * z ^ 2 + d2 * z = u2 + 2 * k4 * x * y := by linear_combination -eC
  have hzW : z = Wf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x := by
    have := root_eq _ _ _ z (by positivity) hd2 hz hQ2
    rw [this, hyY]; rfl
  refine ⟨hyY, hzW, ?_, ?_⟩
  · unfold Psi; rw [← hyY, ← hzW]; linear_combination eA + eC / 2
  · rw [← hQ1]; positivity

theorem core (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (x y z x' y' z' : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hx' : 0 < x') (hy' : 0 < y') (hz' : 0 < z')
    (eA : -d0*x - k0*x + k1*y^2 - 2*k2*x^2 + 2*k3*y - k4*x*y + k5*z^2 + u0 = 0) (eB : -d1*y + 2*k0*x - 2*k1*y^2 + k2*x^2 - k3*y - k4*x*y + k5*z^2 + u1 = 0) (eC : -d2*z + 2*k4*x*y - 2*k5*z^2 + u2 = 0)
    (eA' : -d0*x' - k0*x' + k1*y'^2 - 2*k2*x'^2 + 2*k3*y' - k4*x'*y' + k5*z'^2 + u0 = 0) (eB' : -d1*y' + 2*k0*x' - 2*k1*y'^2 + k2*x'^2 - k3*y' - k4*x'*y' + k5*z'^2 + u1 = 0) (eC' : -d2*z' + 2*k4*x'*y' - 2*k5*z'^2 + u2 = 0) :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨h1, h2, h3, h4⟩ := on_curve k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 x y z hx hy hz eA eB eC
  obtain ⟨h1', h2', h3', h4'⟩ := on_curve k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 x' y' z' hx' hy' hz' eA' eB' eC'
  have main : ∀ a b : ℝ, a < b → 0 < a → 0 < hA k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 a → Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 a = 0 → Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 b = 0 → False := by
    intro a b hab ha hha hPa hPb
    have hht : ∀ t ∈ Set.Icc a b, 0 < t ∧ 0 < hA k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t := by
      intro t ht
      have t0 : 0 < t := lt_of_lt_of_le ha ht.1
      refine ⟨t0, ?_⟩
      have e : hA k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 t = hA k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 a + (t - a) * (3 * k2 * (t + a) + (d0 + 3 * k0)) := by simp only [hA]; ring
      have : 0 ≤ (t - a) * (3 * k2 * (t + a) + (d0 + 3 * k0)) := mul_nonneg (by linarith [ht.1]) (by positivity)
      linarith
    have hd : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => -Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) (-deriv (Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) t) t := by
      intro t ht
      obtain ⟨yd, wd, hdt, -, -⟩ := deriv_facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t (hht t ht).1 (hht t ht).2
      exact (hdt.differentiableAt.hasDerivAt).neg
    refine one_crossing (fun s => -Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) (fun s => -deriv (Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) s) a b hab hd ?_ (by simp [hPa]) (by simp [hPb])
    intro t ht h0
    obtain ⟨p, hp, hneg⟩ := slope_neg k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t (hht t ht).1 (hht t ht).2 (by simpa using h0)
    rw [hp.deriv]; linarith
  rcases lt_trichotomy x x' with h | h | h
  · exact (main x x' h hx h4 h3 h3').elim
  · subst h; exact ⟨rfl, h1.trans h1'.symm, h2.trans h2'.symm⟩
  · exact (main x' x h hx' h4' h3' h3).elim

theorem atmostone_1547 (k : Fin 6 → ℝ) (u d x y : Fin 3 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![1, 0, 0], ![0, 2, 0], ![2, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 6 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 1, 0], ![2, 0, 0], ![0, 0, 2], ![1, 1, 0]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![1, 0, 0], ![0, 2, 0], ![2, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 2]] : Fin 6 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 1, 0], ![2, 0, 0], ![0, 0, 2], ![1, 1, 0]] k u d y i = 0) : x = y := by
  have EAx : -d 0*x 0 - k 0*x 0 + k 1*x 1^2 - 2*k 2*x 0^2 + 2*k 3*x 1 - k 4*x 0*x 1 + k 5*x 2^2 + u 0 = 0 := by
    have h := hfx 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have EAy : -d 0*y 0 - k 0*y 0 + k 1*y 1^2 - 2*k 2*y 0^2 + 2*k 3*y 1 - k 4*y 0*y 1 + k 5*y 2^2 + u 0 = 0 := by
    have h := hfy 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have EBx : -d 1*x 1 + 2*k 0*x 0 - 2*k 1*x 1^2 + k 2*x 0^2 - k 3*x 1 - k 4*x 0*x 1 + k 5*x 2^2 + u 1 = 0 := by
    have h := hfx 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have EBy : -d 1*y 1 + 2*k 0*y 0 - 2*k 1*y 1^2 + k 2*y 0^2 - k 3*y 1 - k 4*y 0*y 1 + k 5*y 2^2 + u 1 = 0 := by
    have h := hfy 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have ECx : -d 2*x 2 + 2*k 4*x 0*x 1 - 2*k 5*x 2^2 + u 2 = 0 := by
    have h := hfx 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have ECy : -d 2*y 2 + 2*k 4*y 0*y 1 - 2*k 5*y 2^2 + u 2 = 0 := by
    have h := hfy 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  obtain ⟨h0, h1, h2⟩ := core (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) (d 0) (d 1) (d 2) (u 0) (u 1) (u 2)
    (hk 0) (hk 1) (hk 2) (hk 3) (hk 4) (hk 5) (hd 0) (hd 1) (hd 2) (hu 0) (hu 1) (hu 2)
    (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) (hx 0) (hx 1) (hx 2) (hy 0) (hy 1) (hy 2) EAx EBx ECx EAy EBy ECy
  funext i; fin_cases i <;> assumption

end CSTR.Hand1547
