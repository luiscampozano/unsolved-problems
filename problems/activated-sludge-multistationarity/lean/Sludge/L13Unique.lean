import Sludge.Model

/-!
# L1.3 (a): si el S_S del influente basta para sostener la biomasa, el equilibrio es único

Hipótesis clave: `μ(S_in) > b + d` (equivale a `S_in > S*`). Entonces dos equilibrios con
biomasa (`X > 0`) son iguales. No se usa nada del TRH salvo `D > 0`.

Idea de la prueba: `μ(S) = b + d` fija `S`. Sumando las ecuaciones de `S` y `Xs` sale una
recta `A X + d Xs = K`. Si `X₁ < X₂`, la recta da `Xs₁ > Xs₂`, y entonces la hidrólisis por
unidad de biomasa `kh Xs/(KX X + Xs)` es mayor en 1. Pero la ecuación de `S` da
`hidrólisis/X = μ/Y - D (S_in - S)/X`, que es mayor en 2 porque `S_in - S > 0`. Contradicción.
-/

namespace Sludge

variable {p : Params}

/-- En un equilibrio con biomasa, `μm S = (b + d)(Ks + S)`. -/
lemma monod_eq_of_eq (hKs : 0 < p.Ks) {S Xs X : ℝ} (h : IsEq p S Xs X) :
    p.μm * S = (p.b + p.d) * (p.Ks + S) := by
  obtain ⟨_, _, h3, hS, _, hX⟩ := h
  simp only [fX, monod] at h3
  have hpos : 0 < p.Ks + S := by linarith
  have h3' : p.μm * S / (p.Ks + S) - p.b - p.d = 0 := by
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · linarith
  field_simp at h3'
  linarith

/-- Núcleo de la prueba: dos soluciones con `x₁ < x₂` sobre la recta son imposibles. -/
lemma key_contra {A d kh KX Y m c x₁ y₁ x₂ y₂ G₁ G₂ : ℝ}
    (hA : 0 < A) (hd : 0 < d) (hkh : 0 < kh) (hKX : 0 < KX) (hY : 0 < Y) (hc0 : 0 < c)
    (hx1 : 0 < x₁) (hy1 : 0 ≤ y₁) (hy2 : 0 ≤ y₂) (hlt : x₁ < x₂)
    (hL : A * x₁ + d * y₁ = A * x₂ + d * y₂)
    (hG1 : G₁ * (KX * x₁ + y₁) = kh * y₁ * x₁) (hG2 : G₂ * (KX * x₂ + y₂) = kh * y₂ * x₂)
    (hq1 : 0 < KX * x₁ + y₁) (hq2 : 0 < KX * x₂ + y₂)
    (hE1 : G₁ * Y = m * x₁ - c * Y) (hE2 : G₂ * Y = m * x₂ - c * Y) : False := by
  have hx2 : 0 < x₂ := by linarith
  have hy : y₂ < y₁ := by
    have : d * (y₁ - y₂) = A * (x₂ - x₁) := by linarith
    have : 0 < d * (y₁ - y₂) := by rw [this]; exact mul_pos hA (by linarith)
    by_contra hc; push_neg at hc
    have : d * (y₁ - y₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.le (by linarith)
    linarith
  -- G/x desde la hidrólisis
  have g1 : G₁ / x₁ = kh * y₁ / (KX * x₁ + y₁) := by
    rw [div_eq_div_iff hx1.ne' hq1.ne']; linear_combination hG1
  have g2 : G₂ / x₂ = kh * y₂ / (KX * x₂ + y₂) := by
    rw [div_eq_div_iff hx2.ne' hq2.ne']; linear_combination hG2
  have hgt : G₂ / x₂ < G₁ / x₁ := by
    rw [g1, g2, div_lt_div_iff₀ hq2 hq1]
    have h1 : y₂ * x₁ < y₁ * x₂ := by
      calc y₂ * x₁ ≤ y₂ * x₂ := mul_le_mul_of_nonneg_left hlt.le hy2
        _ < y₁ * x₂ := mul_lt_mul_of_pos_right hy hx2
    have : kh * y₂ * (KX * x₁ + y₁) - kh * y₁ * (KX * x₂ + y₂)
        = kh * KX * (y₂ * x₁ - y₁ * x₂) := by ring
    nlinarith [mul_pos hkh hKX]
  -- G/x desde la ecuación de S: m/Y - c/x
  have f1 : G₁ / x₁ = m / Y - c / x₁ := by
    field_simp; linear_combination hE1
  have f2 : G₂ / x₂ = m / Y - c / x₂ := by
    field_simp; linear_combination hE2
  have : c / x₂ < c / x₁ := div_lt_div_of_pos_left hc0 hx1 hlt
  rw [f1, f2] at hgt
  linarith

theorem L13_unique
    (hD : 0 < p.D) (hd : 0 < p.d) (hKs : 0 < p.Ks) (hb : 0 < p.b)
    (hY : 0 < p.Y) (hY1 : p.Y ≤ 1) (hfP : 0 ≤ p.fP) (hfP1 : p.fP ≤ 1)
    (hkh : 0 < p.kh) (hKX : 0 < p.KX) (hSin0 : 0 ≤ p.Sin)
    (hSin : p.b + p.d < monod p.μm p.Ks p.Sin)
    {S₁ Xs₁ X₁ S₂ Xs₂ X₂ : ℝ} (h₁ : IsEq p S₁ Xs₁ X₁) (h₂ : IsEq p S₂ Xs₂ X₂) :
    S₁ = S₂ ∧ Xs₁ = Xs₂ ∧ X₁ = X₂ := by
  set m := p.b + p.d with hm
  have hm0 : 0 < m := by linarith
  -- hipótesis sobre el influente sin divisiones
  have hSin' : m * (p.Ks + p.Sin) < p.μm * p.Sin := by
    have hpos : 0 < p.Ks + p.Sin := by linarith
    simp only [monod] at hSin
    rw [lt_div_iff₀ hpos] at hSin
    linarith
  have hμ : m < p.μm := by
    by_contra hc
    push_neg at hc
    nlinarith
  have e₁ := monod_eq_of_eq hKs h₁
  have e₂ := monod_eq_of_eq hKs h₂
  -- S queda fijado
  have hS : S₁ = S₂ := by
    have : (p.μm - m) * (S₁ - S₂) = 0 := by rw [← hm] at e₁ e₂; linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  refine ⟨hS, ?_⟩
  subst hS
  -- el influente aporta más S_S del que queda en el tanque
  have hgap : S₁ < p.Sin := by
    rw [← hm] at e₁
    nlinarith
  obtain ⟨a1, b1, -, hS0, hXs1, hX1⟩ := h₁
  obtain ⟨a2, b2, -, -, hXs2, hX2⟩ := h₂
  have hmon : monod p.μm p.Ks S₁ = m := by
    simp only [monod]
    have hpos : 0 < p.Ks + S₁ := by linarith
    rw [div_eq_iff hpos.ne']
    rw [← hm] at e₁; linarith
  simp only [fS, fXs] at a1 a2 b1 b2
  rw [hmon] at a1 a2
  -- denominadores de la hidrólisis
  have hq1 : 0 < p.KX * X₁ + Xs₁ := by positivity
  have hq2 : 0 < p.KX * X₂ + Xs₂ := by positivity
  set H₁ := hyd p.kh p.KX Xs₁ X₁ with hH₁
  set H₂ := hyd p.kh p.KX Xs₂ X₂ with hH₂
  have hH₁' : H₁ * (p.KX * X₁ + Xs₁) = p.kh * Xs₁ * X₁ := by
    simp only [hH₁, hyd]; field_simp
  have hH₂' : H₂ * (p.KX * X₂ + Xs₂) = p.kh * Xs₂ * X₂ := by
    simp only [hH₂, hyd]; field_simp
  -- la recta A X + d Xs = K
  set A := m / p.Y - (1 - p.fP) * p.b with hA
  have hA0 : 0 < A := by
    have : m ≤ m / p.Y := by
      rw [le_div_iff₀ hY]; nlinarith
    nlinarith
  have L1 : A * X₁ + p.d * Xs₁ = p.D * (p.Sin - S₁ + p.Xsin) := by
    have : m * X₁ / p.Y = m / p.Y * X₁ := by ring
    rw [hA]; linarith
  have L2 : A * X₂ + p.d * Xs₂ = p.D * (p.Sin - S₁ + p.Xsin) := by
    have : m * X₂ / p.Y = m / p.Y * X₂ := by ring
    rw [hA]; linarith
  -- ecuación de S: H = m X / Y - c, con c > 0
  obtain ⟨c, hc⟩ : ∃ c, c = p.D * (p.Sin - S₁) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact mul_pos hD (by linarith)
  have E1 : H₁ * p.Y = m * X₁ - c * p.Y := by
    have : m * X₁ / p.Y * p.Y = m * X₁ := by field_simp
    rw [hc]; linear_combination p.Y * a1 + this
  have E2 : H₂ * p.Y = m * X₂ - c * p.Y := by
    have : m * X₂ / p.Y * p.Y = m * X₂ := by field_simp
    rw [hc]; linear_combination p.Y * a2 + this
  have hX : X₁ = X₂ := by
    rcases lt_trichotomy X₁ X₂ with h | h | h
    · exact (key_contra hA0 hd hkh hKX hY hc0 hX1 hXs1 hXs2 h (by linarith) hH₁' hH₂' hq1 hq2 E1 E2).elim
    · exact h
    · exact (key_contra hA0 hd hkh hKX hY hc0 hX2 hXs2 hXs1 h (by linarith) hH₂' hH₁' hq2 hq1 E2 E1).elim
  refine ⟨?_, hX⟩
  subst hX
  have : p.d * (Xs₁ - Xs₂) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · linarith

end Sludge
