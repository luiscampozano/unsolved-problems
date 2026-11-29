import Sludge.L21

/-!
# L1.3 (d): nunca más de dos equilibrios con biomasa

Para cualquier valor de los parámetros (con `Y ≤ 1`, `0 ≤ fP ≤ 1`), el modelo de la fase 1 tiene a lo
más dos equilibrios con `X > 0`. Junto con `L13_unique` y `two_equilibria`, la clasificación es completa:
uno si `μ(S_in) > b + 1/TRS`; cero o dos si `μ(S_in) < b + 1/TRS`.

Prueba: `S` queda fijado; cada equilibrio da una raíz `r = Xs/X` del polinomio
`Q(r) = (mK − cYA − cY d r)(KX + r) − kh Y K r`, que no es el polinomio cero; y `r` determina el equilibrio.
-/

namespace Sludge

/-- Un polinomio de grado ≤ 2 no nulo no tiene tres raíces distintas. -/
lemma quad_three {a b c r₁ r₂ r₃ : ℝ} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (h₁ : a * r₁ ^ 2 + b * r₁ + c = 0) (h₂ : a * r₂ ^ 2 + b * r₂ + c = 0)
    (h₃ : a * r₃ ^ 2 + b * r₃ + c = 0) : r₁ = r₂ ∨ r₁ = r₃ ∨ r₂ = r₃ := by
  by_contra hc
  push_neg at hc
  obtain ⟨h12, h13, h23⟩ := hc
  have e12 : a * (r₁ + r₂) + b = 0 := by
    have : (r₁ - r₂) * (a * (r₁ + r₂) + b) = 0 := by linear_combination h₁ - h₂
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) h12
    · exact h
  have e13 : a * (r₁ + r₃) + b = 0 := by
    have : (r₁ - r₃) * (a * (r₁ + r₃) + b) = 0 := by linear_combination h₁ - h₃
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) h13
    · exact h
  have ha : a = 0 := by
    have : a * (r₂ - r₃) = 0 := by linear_combination e12 - e13
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) h23
  have hb : b = 0 := by rw [ha] at e12; linarith
  have hc0 : c = 0 := by rw [ha, hb] at h₁; linarith
  rcases hne with h | h | h
  · exact h ha
  · exact h hb
  · exact h hc0

variable {p : Params}

/-- Cada equilibrio con biomasa da una raíz `r = Xs/X` del polinomio `Q`. -/
lemma eq_root (hKs : 0 < p.Ks) (hY : 0 < p.Y) (hKX : 0 < p.KX) {S Xs X : ℝ} (h : IsEq p S Xs X) :
    ∃ r : ℝ, Xs = r * X ∧ 0 ≤ r ∧
      ((p.b + p.d) / p.Y - (1 - p.fP) * p.b) * X + p.d * Xs = p.D * (p.Sin - S + p.Xsin) ∧
      ((p.b + p.d) * (p.D * (p.Sin - S + p.Xsin))
          - p.D * (p.Sin - S) * p.Y * ((p.b + p.d) / p.Y - (1 - p.fP) * p.b)
          - p.D * (p.Sin - S) * p.Y * p.d * r) * (p.KX + r)
        - p.kh * p.Y * (p.D * (p.Sin - S + p.Xsin)) * r = 0 := by
  have e := monod_eq_of_eq hKs h
  obtain ⟨h1, h2, h3, hS, hXs, hX⟩ := h
  simp only [fS, fXs, fX] at h1 h2 h3
  have hmon : monod p.μm p.Ks S = p.b + p.d := by
    rcases mul_eq_zero.mp h3 with h | h
    · linarith
    · linarith
  rw [hmon] at h1
  obtain ⟨r, hr⟩ : ∃ r, Xs = r * X := ⟨Xs / X, by field_simp⟩
  have hr0 : 0 ≤ r := by
    by_contra hc; push_neg at hc
    have : r * X < 0 := mul_neg_of_neg_of_pos hc hX
    linarith
  have hq : 0 < p.KX * X + Xs := by positivity
  set H := hyd p.kh p.KX Xs X with hH
  have Hc : H * (p.KX * X + Xs) = p.kh * Xs * X := by simp only [hH, hyd]; field_simp
  set m := p.b + p.d with hm
  set A := m / p.Y - (1 - p.fP) * p.b with hA
  have L : A * X + p.d * Xs = p.D * (p.Sin - S + p.Xsin) := by
    have : m * X / p.Y = m / p.Y * X := by ring
    rw [hA]; linarith
  have E : H * p.Y = m * X - p.D * (p.Sin - S) * p.Y := by
    have : m * X / p.Y * p.Y = m * X := by field_simp
    linear_combination p.Y * h1 + this
  refine ⟨r, hr, hr0, L, ?_⟩
  subst hr
  have Hc' : H * (p.KX + r) = p.kh * r * X := by
    have : X * (H * (p.KX + r) - p.kh * r * X) = 0 := by linear_combination Hc
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  linear_combination (-(A + p.d * r) * (p.KX + r)) * E + ((A + p.d * r) * p.Y) * Hc'
    - (m * (p.KX + r) - p.kh * p.Y * r) * L

/-- `r = Xs/X` determina el equilibrio sobre la recta `A X + d Xs = K`. -/
lemma det_of_r {A d K ra rb Xa Xb Xsa Xsb : ℝ} (hA : 0 < A) (hd : 0 < d)
    (ha : Xsa = ra * Xa) (hb : Xsb = rb * Xb) (hra : 0 ≤ ra)
    (La : A * Xa + d * Xsa = K) (Lb : A * Xb + d * Xsb = K) (hrr : ra = rb) :
    Xsa = Xsb ∧ Xa = Xb := by
  subst hrr
  have hpos : 0 < A + d * ra := add_pos_of_pos_of_nonneg hA (mul_nonneg hd.le hra)
  have hX : Xa = Xb := by
    have : (A + d * ra) * (Xa - Xb) = 0 := by
      rw [ha] at La; rw [hb] at Lb; linear_combination La - Lb
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  subst hX
  exact ⟨by rw [ha, hb], rfl⟩

/-- **L1.3 d**: de tres equilibrios con biomasa, dos coinciden. -/
theorem L13_at_most_two (hD : 0 < p.D) (hd : 0 < p.d) (hKs : 0 < p.Ks) (hb : 0 < p.b)
    (hY : 0 < p.Y) (hY1 : p.Y ≤ 1) (hfP : 0 ≤ p.fP) (hfP1 : p.fP ≤ 1) (hkh : 0 < p.kh)
    (hKX : 0 < p.KX)
    {S₁ Xs₁ X₁ S₂ Xs₂ X₂ S₃ Xs₃ X₃ : ℝ}
    (h₁ : IsEq p S₁ Xs₁ X₁) (h₂ : IsEq p S₂ Xs₂ X₂) (h₃ : IsEq p S₃ Xs₃ X₃) :
    (Xs₁ = Xs₂ ∧ X₁ = X₂) ∨ (Xs₁ = Xs₃ ∧ X₁ = X₃) ∨ (Xs₂ = Xs₃ ∧ X₂ = X₃) := by
  have hm0 : 0 < p.b + p.d := by linarith
  have e₁ := monod_eq_of_eq hKs h₁
  have e₂ := monod_eq_of_eq hKs h₂
  have e₃ := monod_eq_of_eq hKs h₃
  have hμ : p.b + p.d < p.μm := rate_gt hm0 hKs h₁.2.2.2.1 e₁
  have s12 : S₁ = S₂ := eq_of_rate hμ e₁ e₂
  have s13 : S₁ = S₃ := eq_of_rate hμ e₁ e₃
  subst s12; subst s13
  obtain ⟨r₁, hr₁, hr₁0, L₁, Q₁⟩ := eq_root hKs hY hKX h₁
  obtain ⟨r₂, hr₂, hr₂0, L₂, Q₂⟩ := eq_root hKs hY hKX h₂
  obtain ⟨r₃, hr₃, hr₃0, L₃, Q₃⟩ := eq_root hKs hY hKX h₃
  have hX₁ := h₁.2.2.2.2.2
  have hX₂ := h₂.2.2.2.2.2
  have hX₃ := h₃.2.2.2.2.2
  set m := p.b + p.d with hm
  set A := m / p.Y - (1 - p.fP) * p.b with hA
  set K := p.D * (p.Sin - S₁ + p.Xsin) with hK
  set c := p.D * (p.Sin - S₁) with hc
  have hA0 : 0 < A := by
    have : m ≤ m / p.Y := by
      rw [le_div_iff₀ hY]
      have := mul_le_mul_of_nonneg_left hY1 hm0.le
      linarith
    have hb1 : (1 - p.fP) * p.b ≤ p.b := by
      have : (1 - p.fP) * p.b = p.b - p.fP * p.b := by ring
      linarith [mul_nonneg hfP hb.le]
    rw [hA]; linarith
  have hK0 : 0 < K := by
    rw [← L₁]
    exact add_pos_of_pos_of_nonneg (mul_pos hA0 hX₁) (mul_nonneg hd.le h₁.2.2.2.2.1)
  -- forma estándar a r² + b r + c₀
  have std : ∀ r : ℝ, (m * K - c * p.Y * A - c * p.Y * p.d * r) * (p.KX + r) - p.kh * p.Y * K * r
      = (-(c * p.Y * p.d)) * r ^ 2 + ((m * K - c * p.Y * A) - c * p.Y * p.d * p.KX - p.kh * p.Y * K) * r
        + (m * K - c * p.Y * A) * p.KX := by intro r; ring
  rw [std] at Q₁ Q₂ Q₃
  have hne : -(c * p.Y * p.d) ≠ 0 ∨ ((m * K - c * p.Y * A) - c * p.Y * p.d * p.KX - p.kh * p.Y * K) ≠ 0
      ∨ (m * K - c * p.Y * A) * p.KX ≠ 0 := by
    by_cases hc0 : c = 0
    · right; right
      rw [hc0]; simp only [zero_mul, sub_zero]
      exact (mul_pos (mul_pos hm0 hK0) hKX).ne'
    · left
      have : c * p.Y * p.d ≠ 0 := mul_ne_zero (mul_ne_zero hc0 hY.ne') hd.ne'
      exact neg_ne_zero.mpr this
  rcases quad_three hne Q₁ Q₂ Q₃ with h | h | h
  · exact Or.inl (det_of_r hA0 hd hr₁ hr₂ hr₁0 L₁ L₂ h)
  · exact Or.inr (Or.inl (det_of_r hA0 hd hr₁ hr₃ hr₁0 L₁ L₃ h))
  · exact Or.inr (Or.inr (det_of_r hA0 hd hr₂ hr₃ hr₂0 L₂ L₃ h))

end Sludge
