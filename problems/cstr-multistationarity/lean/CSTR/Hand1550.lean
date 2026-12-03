import CSTR.Hand1550Curve

namespace CSTR.Hand1550

set_option maxHeartbeats 40000000
set_option maxRecDepth 200000

/-- A positive steady state lies on the curve: `y = B(x)`, `z = C(x)`, `Ψ(x) = 0`. -/
theorem on_curve (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hA : -d0*x - k0*x + k1*y^2 - 2*k2*x^2 + 2*k3*z - k4*x*z + k5*y + u0 = 0) (hB : -d1*y + 2*k0*x - 2*k1*y^2 + k4*x*z - k5*y + u1 = 0) (hC : -d2*z + k2*x^2 - k3*z - k4*x*z + k5*y + u2 = 0) :
    y = Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x ∧ z = Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x ∧ Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x = 0 := by
  have hqa := qa_pos k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 x hx
  have hqb := qb_pos k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 x hx
  have hQ : (qa k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x) * y ^ 2 + (qb k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x) * y = (qc k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x) := by
    simp only [qa, qb, qc]; linear_combination (-(d2 + k3 + k4 * x)) * hB - k4 * x * hC
  have hyY : y = Yf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x := by rw [root_eq _ _ _ y hqa hqb hy hQ]; rfl
  have hden : 0 < d2 + k3 + k4 * x := by positivity
  have hzZ : z = Zf k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 x := by
    unfold Zf; rw [← hyY]; field_simp; linear_combination -hC
  refine ⟨hyY, hzZ, ?_⟩
  unfold Psi; rw [← hyY, ← hzZ]; linear_combination hA

/-- Two positive steady states of network 1550 coincide. -/
theorem core (k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (x y z x' y' z' : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hx' : 0 < x') (hy' : 0 < y') (hz' : 0 < z')
    (hA : -d0*x - k0*x + k1*y^2 - 2*k2*x^2 + 2*k3*z - k4*x*z + k5*y + u0 = 0) (hB : -d1*y + 2*k0*x - 2*k1*y^2 + k4*x*z - k5*y + u1 = 0) (hC : -d2*z + k2*x^2 - k3*z - k4*x*z + k5*y + u2 = 0)
    (hA' : -d0*x' - k0*x' + k1*y'^2 - 2*k2*x'^2 + 2*k3*z' - k4*x'*z' + k5*y' + u0 = 0) (hB' : -d1*y' + 2*k0*x' - 2*k1*y'^2 + k4*x'*z' - k5*y' + u1 = 0) (hC' : -d2*z' + k2*x'^2 - k3*z' - k4*x'*z' + k5*y' + u2 = 0) :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨h1, h2, h3⟩ := on_curve k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 x y z hx hy hz hA hB hC
  obtain ⟨h1', h2', h3'⟩ := on_curve k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 x' y' z' hx' hy' hz' hA' hB' hC'
  have main : ∀ a b : ℝ, a < b → 0 < a → Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 a = 0 → Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 b = 0 → False := by
    intro a b hab ha hPa hPb
    have hd : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => -Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) (-deriv (Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) t) t := by
      intro t ht
      obtain ⟨yd, zd, hdt, -, -⟩ := deriv_facts k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t (lt_of_lt_of_le ha ht.1)
      exact (hdt.differentiableAt.hasDerivAt).neg
    refine one_crossing (fun s => -Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 s) (fun s => -deriv (Psi k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2) s) a b hab hd ?_ (by simp [hPa]) (by simp [hPb])
    intro t ht h0
    obtain ⟨p, hp, hneg⟩ := slope_neg k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2 t (lt_of_lt_of_le ha ht.1) (by simpa using h0)
    rw [hp.deriv]; linarith
  rcases lt_trichotomy x x' with h | h | h
  · exact (main x x' h hx h3 h3').elim
  · subst h; exact ⟨rfl, h1.trans h1'.symm, h2.trans h2'.symm⟩
  · exact (main x' x h hx' h3' h3).elim

theorem atmostone_1550 (k : Fin 6 → ℝ) (u d x y : Fin 3 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, CSTR.F.field (![![1, 0, 0], ![0, 2, 0], ![2, 0, 0], ![0, 0, 1], ![1, 0, 1], ![0, 1, 0]] : Fin 6 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 1], ![2, 0, 0], ![0, 1, 0], ![1, 0, 1]] k u d x i = 0) (hfy : ∀ i, CSTR.F.field (![![1, 0, 0], ![0, 2, 0], ![2, 0, 0], ![0, 0, 1], ![1, 0, 1], ![0, 1, 0]] : Fin 6 → Fin 3 → ℕ) ![![0, 2, 0], ![1, 0, 0], ![0, 0, 1], ![2, 0, 0], ![0, 1, 0], ![1, 0, 1]] k u d y i = 0) : x = y := by
  have EAx : -d 0*x 0 - k 0*x 0 + k 1*x 1^2 - 2*k 2*x 0^2 + 2*k 3*x 2 - k 4*x 0*x 2 + k 5*x 1 + u 0 = 0 := by
    have h := hfx 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have EAy : -d 0*y 0 - k 0*y 0 + k 1*y 1^2 - 2*k 2*y 0^2 + 2*k 3*y 2 - k 4*y 0*y 2 + k 5*y 1 + u 0 = 0 := by
    have h := hfy 0; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have EBx : -d 1*x 1 + 2*k 0*x 0 - 2*k 1*x 1^2 + k 4*x 0*x 2 - k 5*x 1 + u 1 = 0 := by
    have h := hfx 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have EBy : -d 1*y 1 + 2*k 0*y 0 - 2*k 1*y 1^2 + k 4*y 0*y 2 - k 5*y 1 + u 1 = 0 := by
    have h := hfy 1; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have ECx : -d 2*x 2 + k 2*x 0^2 - k 3*x 2 - k 4*x 0*x 2 + k 5*x 1 + u 2 = 0 := by
    have h := hfx 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  have ECy : -d 2*y 2 + k 2*y 0^2 - k 3*y 2 - k 4*y 0*y 2 + k 5*y 1 + u 2 = 0 := by
    have h := hfy 2; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h
  obtain ⟨h0, h1, h2⟩ := core (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) (d 0) (d 1) (d 2) (u 0) (u 1) (u 2)
    (hk 0) (hk 1) (hk 2) (hk 3) (hk 4) (hk 5) (hd 0) (hd 1) (hd 2) (hu 0) (hu 1) (hu 2)
    (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) (hx 0) (hx 1) (hx 2) (hy 0) (hy 1) (hy 2) EAx EBx ECx EAy EBy ECy
  funext i; fin_cases i <;> assumption

end CSTR.Hand1550
