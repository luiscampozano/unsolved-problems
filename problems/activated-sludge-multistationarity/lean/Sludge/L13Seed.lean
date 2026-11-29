import Sludge.L24

/-!
# L1.3 e: con siembra (X_H,in > 0) y afluente con S_S suficiente, el equilibrio es único

Modelo de la fase 1 con heterótrofos en el afluente: la ecuación de `X` pasa a ser
`D·XHin + (μ(S) − b − d)·X = 0`. Entonces `X > 0` en todo equilibrio y el lavado deja de existir.

Teorema: si `XHin > 0` y `μ(S_in) ≥ b + d`, hay a lo más un equilibrio.
Idea: `μX = mX − D·XHin` convierte la ecuación de S en `H·Y = m·X − c′·Y` con
`c′ = D(S_in − S) + D·XHin/Y`, y la suma de balances en la recta `A·X + d·Xs = c′ + D·Xsin`.
Si `S₁ < S₂`: la ecuación de X da `X₁ < X₂`; pero `c′₁ > c′₂ > 0` y la estática comparativa
(`XH_mono`) da `X₂ < X₁`. Contradicción. (`c′ > 0` porque `S < S* ≤ S_in`.)
-/

namespace Sludge

/-- Equilibrio del modelo de la fase 1 con siembra de heterótrofos `XHin`. -/
def IsEqSeed (p : Params) (XHin S Xs X : ℝ) : Prop :=
  fS p S Xs X = 0 ∧ fXs p S Xs X = 0 ∧
  p.D * XHin + (monod p.μm p.Ks S - p.b - p.d) * X = 0 ∧ 0 ≤ S ∧ 0 ≤ Xs ∧ 0 < X

theorem L13_seed_unique {p : Params} (hD : 0 < p.D) (hd : 0 < p.d) (hKs : 0 < p.Ks) (hb : 0 < p.b)
    (hY : 0 < p.Y) (hY1 : p.Y ≤ 1) (hfP : 0 ≤ p.fP) (hfP1 : p.fP ≤ 1) (hkh : 0 < p.kh)
    (hKX : 0 < p.KX) (hμ : 0 < p.μm) {XHin : ℝ} (hXHin : 0 < XHin)
    (hSin : p.b + p.d ≤ monod p.μm p.Ks p.Sin) (hSin0 : 0 ≤ p.Sin)
    {S₁ Xs₁ X₁ S₂ Xs₂ X₂ : ℝ} (h₁ : IsEqSeed p XHin S₁ Xs₁ X₁) (h₂ : IsEqSeed p XHin S₂ Xs₂ X₂) :
    S₁ = S₂ ∧ Xs₁ = Xs₂ ∧ X₁ = X₂ := by
  -- forma de cada equilibrio
  have facts : ∀ {S Xs X : ℝ}, IsEqSeed p XHin S Xs X →
      monod p.μm p.Ks S < p.b + p.d ∧ S < p.Sin ∧
      (∃ H, H * (p.KX * X + Xs) = p.kh * Xs * X ∧
        H * p.Y = (p.b + p.d) * X - (p.D * (p.Sin - S) + p.D * XHin / p.Y) * p.Y) ∧
      ((p.b + p.d) / p.Y - (1 - p.fP) * p.b) * X + p.d * Xs
        = (p.D * (p.Sin - S) + p.D * XHin / p.Y) + p.D * p.Xsin := by
    intro S Xs X h
    obtain ⟨e1, e2, e3, hS, hXs, hX⟩ := h
    simp only [fS, fXs] at e1 e2
    have hlt : monod p.μm p.Ks S < p.b + p.d := by
      by_contra hc; push_neg at hc
      have : 0 ≤ (monod p.μm p.Ks S - p.b - p.d) * X := mul_nonneg (by linarith) hX.le
      have : 0 < p.D * XHin := mul_pos hD hXHin
      linarith
    have hSlt : S < p.Sin := by
      -- monod es creciente: monod S < m ≤ monod Sin ⇒ S < Sin
      by_contra hc; push_neg at hc
      have q1 : 0 < p.Ks + S := by linarith
      have q2 : 0 < p.Ks + p.Sin := by linarith
      have : monod p.μm p.Ks p.Sin ≤ monod p.μm p.Ks S := by
        simp only [monod]
        rw [div_le_div_iff₀ q2 q1]
        nlinarith [mul_pos hμ hKs]
      linarith
    have hq : 0 < p.KX * X + Xs := by positivity
    refine ⟨hlt, hSlt, ⟨hyd p.kh p.KX Xs X, by simp only [hyd]; field_simp, ?_⟩, ?_⟩
    · -- H·Y = m X − c′ Y, usando μX = mX − D·XHin
      have hmuX : monod p.μm p.Ks S * X = (p.b + p.d) * X - p.D * XHin := by linear_combination e3
      have : monod p.μm p.Ks S * X / p.Y * p.Y = monod p.μm p.Ks S * X := by field_simp
      have k : p.D * XHin / p.Y * p.Y = p.D * XHin := by field_simp
      linear_combination p.Y * e1 + this + k + hmuX
    · have hmuX : monod p.μm p.Ks S * X = (p.b + p.d) * X - p.D * XHin := by linear_combination e3
      have e : (p.b + p.d) / p.Y * X - monod p.μm p.Ks S * X / p.Y = p.D * XHin / p.Y := by
        rw [hmuX]; ring
      linarith
  obtain ⟨hm₁, hSl₁, ⟨H₁, Hc₁, E₁⟩, L₁⟩ := facts h₁
  obtain ⟨hm₂, hSl₂, ⟨H₂, Hc₂, E₂⟩, L₂⟩ := facts h₂
  obtain ⟨-, -, x3₁, hS₁, hXs₁, hX₁⟩ := h₁
  obtain ⟨-, -, x3₂, hS₂, hXs₂, hX₂⟩ := h₂
  set m := p.b + p.d with hm
  have hm0 : 0 < m := by linarith
  set A := m / p.Y - (1 - p.fP) * p.b with hA
  have hA0 : 0 < A := by
    have : m ≤ m / p.Y := by
      rw [le_div_iff₀ hY]
      have := mul_le_mul_of_nonneg_left hY1 hm0.le
      linarith
    have hb1 : (1 - p.fP) * p.b ≤ p.b := by
      have : (1 - p.fP) * p.b = p.b - p.fP * p.b := by ring
      linarith [mul_nonneg hfP hb.le]
    rw [hA]; linarith
  have hq₁ : 0 < p.KX * X₁ + Xs₁ := by positivity
  have hq₂ : 0 < p.KX * X₂ + Xs₂ := by positivity
  have hc'pos : ∀ {S : ℝ}, S < p.Sin → 0 < p.D * (p.Sin - S) + p.D * XHin / p.Y := by
    intro S hS
    have : 0 < p.D * (p.Sin - S) := mul_pos hD (by linarith)
    have : 0 < p.D * XHin / p.Y := by positivity
    linarith
  -- monod estrictamente creciente
  have mono : ∀ {a c : ℝ}, 0 ≤ a → a < c → monod p.μm p.Ks a < monod p.μm p.Ks c := by
    intro a c ha hac
    simp only [monod]
    have q1 : 0 < p.Ks + a := by linarith
    have q2 : 0 < p.Ks + c := by linarith
    rw [div_lt_div_iff₀ q1 q2]
    nlinarith [mul_pos hμ hKs]
  -- X como función de S: X (m − μ(S)) = D·XHin
  have Xeq : ∀ {S X : ℝ}, p.D * XHin + (monod p.μm p.Ks S - p.b - p.d) * X = 0 →
      X * (m - monod p.μm p.Ks S) = p.D * XHin := by
    intro S X e; rw [hm]; linear_combination -e
  have key : ∀ {Sa Xsa Xa Ha Sb Xsb Xb Hb : ℝ}, 0 ≤ Sa → Sa < Sb → 0 < Xa → 0 < Xb → 0 ≤ Xsa → 0 ≤ Xsb →
      monod p.μm p.Ks Sb < m → Sb < p.Sin →
      Ha * (p.KX * Xa + Xsa) = p.kh * Xsa * Xa → Hb * (p.KX * Xb + Xsb) = p.kh * Xsb * Xb →
      Ha * p.Y = m * Xa - (p.D * (p.Sin - Sa) + p.D * XHin / p.Y) * p.Y →
      Hb * p.Y = m * Xb - (p.D * (p.Sin - Sb) + p.D * XHin / p.Y) * p.Y →
      A * Xa + p.d * Xsa = (p.D * (p.Sin - Sa) + p.D * XHin / p.Y) + p.D * p.Xsin →
      A * Xb + p.d * Xsb = (p.D * (p.Sin - Sb) + p.D * XHin / p.Y) + p.D * p.Xsin →
      Xa * (m - monod p.μm p.Ks Sa) = p.D * XHin → Xb * (m - monod p.μm p.Ks Sb) = p.D * XHin → False := by
    intro Sa Xsa Xa Ha Sb Xsb Xb Hb hSa hlt hXa hXb hXsa hXsb hmb hSb Hca Hcb Ea Eb La Lb xa xb
    -- (i) por la ecuación de X: Xa < Xb
    have hμ' : monod p.μm p.Ks Sa < monod p.μm p.Ks Sb := mono hSa hlt
    have hXlt : Xa < Xb := by
      have ga : 0 < m - monod p.μm p.Ks Sb := by linarith
      by_contra hc; push_neg at hc
      have : Xb * (m - monod p.μm p.Ks Sb) < Xa * (m - monod p.μm p.Ks Sa) := by
        calc Xb * (m - monod p.μm p.Ks Sb) ≤ Xa * (m - monod p.μm p.Ks Sb) :=
              mul_le_mul_of_nonneg_right hc ga.le
          _ < Xa * (m - monod p.μm p.Ks Sa) := mul_lt_mul_of_pos_left (by linarith) hXa
      linarith
    -- (ii) por la estática comparativa: c′ y K mayores en a ⇒ Xb < Xa
    have hcb : 0 < p.D * (p.Sin - Sb) + p.D * XHin / p.Y := hc'pos hSb
    have hclt : p.D * (p.Sin - Sb) + p.D * XHin / p.Y < p.D * (p.Sin - Sa) + p.D * XHin / p.Y := by
      have : p.D * (p.Sin - Sb) < p.D * (p.Sin - Sa) := mul_lt_mul_of_pos_left (by linarith) hD
      linarith
    have hca : 0 < p.D * (p.Sin - Sa) + p.D * XHin / p.Y := by linarith
    have := XH_mono hA0 hd hkh hKX hY hXb hXa hXsb hXsa hca hclt (by linarith) Lb La Hcb Hca
      (by positivity) (by positivity) Eb Ea
    linarith
  have hS : S₁ = S₂ := by
    rcases lt_trichotomy S₁ S₂ with h | h | h
    · exact (key hS₁ h hX₁ hX₂ hXs₁ hXs₂ hm₂ hSl₂ Hc₁ Hc₂ E₁ E₂ L₁ L₂ (Xeq x3₁) (Xeq x3₂)).elim
    · exact h
    · exact (key hS₂ h hX₂ hX₁ hXs₂ hXs₁ hm₁ hSl₁ Hc₂ Hc₁ E₂ E₁ L₂ L₁ (Xeq x3₂) (Xeq x3₁)).elim
  subst hS
  have hX : X₁ = X₂ := by
    have a := Xeq x3₁; have b := Xeq x3₂
    have g : 0 < m - monod p.μm p.Ks S₁ := by linarith
    have : (X₁ - X₂) * (m - monod p.μm p.Ks S₁) = 0 := by linear_combination a - b
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  subst hX
  have : p.d * (Xs₁ - Xs₂) = 0 := by linear_combination L₁ - L₂
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact ⟨rfl, by linarith, rfl⟩

end Sludge
