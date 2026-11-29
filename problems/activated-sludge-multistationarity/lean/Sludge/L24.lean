import Sludge.L21
import Sludge.L22

/-!
# L2.4: kLa fijo + muerte–regeneración + hidrólisis + nitrificantes + N — coexistencia única

Mismo modelo que L2.1 (amonificación instantánea), pero el oxígeno es un estado:
* crecimiento doble Monod: `μH S O = mH (KS + S)(KOH + O)`, `μA N O = mA (KNH + N)(KOA + O)`
* balance de O: `kLa (Osat − O) = aH XH + aA XA`, con `aH = (1−YH)/YH·mH`, `aA = (4,57−YA)/YA·mA`

Condición (análoga a `γ ≥ 0` de L2.2): `Γ := den·aH − aA·δ ≥ 0`, donde `den`, `δ` son los de L2.1.
Con valores BSM1, `Γ > 0`.

Idea: si `O₁ < O₂`, entonces `S₂ < S₁` y `N₂ < N₁`; eso hace crecer `c = D(Sin − S)` y la constante
de la recta de L2.1, y obliga a `XH₂ > XH₁`. Entonces la demanda de oxígeno sube mientras la oferta
`kLa (Osat − O)` baja: contradicción. Con `O` igual, L2.1 da el resto.
-/

namespace Sludge

/-- Paso de estática comparativa: si `c` y `K` suben (estrictamente `c`), `XH` sube. -/
lemma XH_mono {A dd kh KX Y m c₁ c₂ K₁ K₂ x₁ y₁ x₂ y₂ G₁ G₂ : ℝ}
    (hA : 0 < A) (hdd : 0 < dd) (hkh : 0 < kh) (hKX : 0 < KX) (hY : 0 < Y)
    (hx1 : 0 < x₁) (hx2 : 0 < x₂) (hy1 : 0 ≤ y₁) (hy2 : 0 ≤ y₂)
    (hc2 : 0 < c₂) (hc : c₁ < c₂) (hK : K₁ ≤ K₂)
    (hL1 : A * x₁ + dd * y₁ = K₁) (hL2 : A * x₂ + dd * y₂ = K₂)
    (hG1 : G₁ * (KX * x₁ + y₁) = kh * y₁ * x₁) (hG2 : G₂ * (KX * x₂ + y₂) = kh * y₂ * x₂)
    (hq1 : 0 < KX * x₁ + y₁) (hq2 : 0 < KX * x₂ + y₂)
    (hE1 : G₁ * Y = m * x₁ - c₁ * Y) (hE2 : G₂ * Y = m * x₂ - c₂ * Y) : x₁ < x₂ := by
  by_contra hc'; push_neg at hc'
  -- r₂ ≥ r₁ :  y₂ x₁ ≥ y₁ x₂
  have hK1 : 0 < K₁ := by rw [← hL1]; positivity
  have hr : y₁ * x₂ ≤ y₂ * x₁ := by
    have e1 : dd * (y₂ * x₁) = K₂ * x₁ - A * x₁ * x₂ := by linear_combination x₁ * hL2
    have e2 : dd * (y₁ * x₂) = K₁ * x₂ - A * x₁ * x₂ := by linear_combination x₂ * hL1
    have : K₁ * x₂ ≤ K₂ * x₁ := by
      calc K₁ * x₂ ≤ K₁ * x₁ := mul_le_mul_of_nonneg_left hc' hK1.le
        _ ≤ K₂ * x₁ := mul_le_mul_of_nonneg_right hK hx1.le
    have : dd * (y₁ * x₂) ≤ dd * (y₂ * x₁) := by linarith
    exact le_of_mul_le_mul_left this hdd
  -- g = G/x : g₁ ≤ g₂
  have g1 : G₁ / x₁ = kh * y₁ / (KX * x₁ + y₁) := by
    rw [div_eq_div_iff hx1.ne' hq1.ne']; linear_combination hG1
  have g2 : G₂ / x₂ = kh * y₂ / (KX * x₂ + y₂) := by
    rw [div_eq_div_iff hx2.ne' hq2.ne']; linear_combination hG2
  have hg : G₁ / x₁ ≤ G₂ / x₂ := by
    rw [g1, g2, div_le_div_iff₀ hq1 hq2]
    have : kh * y₁ * (KX * x₂ + y₂) - kh * y₂ * (KX * x₁ + y₁) = kh * KX * (y₁ * x₂ - y₂ * x₁) := by ring
    nlinarith [mul_pos hkh hKX]
  -- c Y = x (m − g Y)
  have k1 : x₁ * (G₁ / x₁ * Y) = G₁ * Y := by field_simp
  have k2 : x₂ * (G₂ / x₂ * Y) = G₂ * Y := by field_simp
  have f1 : c₁ * Y = x₁ * (m - G₁ / x₁ * Y) := by rw [mul_sub, k1]; linarith
  have f2 : c₂ * Y = x₂ * (m - G₂ / x₂ * Y) := by rw [mul_sub, k2]; linarith
  have hpos2 : 0 < m - G₂ / x₂ * Y := by
    have : 0 < x₂ * (m - G₂ / x₂ * Y) := by rw [← f2]; positivity
    exact pos_of_mul_pos_right this hx2.le
  have : x₂ * (m - G₂ / x₂ * Y) ≤ x₁ * (m - G₁ / x₁ * Y) := by
    have h1 : m - G₂ / x₂ * Y ≤ m - G₁ / x₁ * Y := by nlinarith
    calc x₂ * (m - G₂ / x₂ * Y) ≤ x₁ * (m - G₂ / x₂ * Y) := mul_le_mul_of_nonneg_right hc' hpos2.le
      _ ≤ x₁ * (m - G₁ / x₁ * Y) := mul_le_mul_of_nonneg_left h1 hx1.le
  rw [← f1, ← f2] at this
  have : c₂ * Y ≤ c₁ * Y := this
  have := (mul_le_mul_iff_of_pos_right hY).mp this
  linarith

/-- Parámetros del modelo L2.4. -/
structure P24 where
  D : ℝ
  d : ℝ
  bH : ℝ
  bA : ℝ
  YH : ℝ
  YA : ℝ
  fP : ℝ
  iXB : ℝ
  iXP : ℝ
  kh : ℝ
  KX : ℝ
  μH : ℝ
  KS : ℝ
  KOH : ℝ
  μA : ℝ
  KNH : ℝ
  KOA : ℝ
  kLa : ℝ
  Osat : ℝ
  Sin : ℝ
  Xsin : ℝ
  Nin : ℝ

/-- Hipótesis sobre los parámetros, incluida la condición `Γ ≥ 0`. -/
def Good24 (p : P24) : Prop :=
  0 < p.D ∧ 0 < p.d ∧ 0 < p.bH ∧ 0 < p.bA ∧ 0 < p.YH ∧ p.YH ≤ 1 ∧ 0 < p.YA ∧ p.YA < 457/100 ∧
  0 ≤ p.fP ∧ p.fP ≤ 1 ∧ 0 ≤ p.iXB ∧ 0 ≤ p.iXP ∧ 0 < p.kh ∧ 0 < p.KX ∧ 0 < p.μH ∧ 0 < p.KS ∧
  0 < p.KOH ∧ 0 < p.μA ∧ 0 < p.KNH ∧ 0 < p.KOA ∧ 0 < p.kLa ∧
  (457/100 - p.YA) / p.YA * (p.bA + p.d) * (p.iXB * (p.bH + p.d) - (p.iXB - p.fP * p.iXP) * p.bH)
    ≤ ((p.iXB + 1 / p.YA) * (p.bA + p.d) - (p.iXB - p.fP * p.iXP) * p.bA)
      * ((1 - p.YH) / p.YH * (p.bH + p.d))

/-- Equilibrio de coexistencia del modelo L2.4. -/
def IsEq24 (p : P24) (O S N Xs XH XA : ℝ) : Prop :=
  0 < O ∧ 0 < S ∧ S < p.Sin ∧ 0 < N ∧ 0 ≤ Xs ∧ 0 < XH ∧
  p.μH * S * O = (p.bH + p.d) * (p.KS + S) * (p.KOH + O) ∧
  p.μA * N * O = (p.bA + p.d) * (p.KNH + N) * (p.KOA + O) ∧
  p.D * (p.Sin - S) - (p.bH + p.d) * XH / p.YH + p.kh * Xs * XH / (p.KX * XH + Xs) = 0 ∧
  p.D * p.Xsin - p.d * Xs + (1 - p.fP) * (p.bH * XH + p.bA * XA)
    - p.kh * Xs * XH / (p.KX * XH + Xs) = 0 ∧
  p.D * (p.Nin - N) - p.iXB * (p.bH + p.d) * XH - (p.iXB + 1 / p.YA) * (p.bA + p.d) * XA
    + (p.iXB - p.fP * p.iXP) * (p.bH * XH + p.bA * XA) = 0 ∧
  p.kLa * (p.Osat - O) = (1 - p.YH) / p.YH * (p.bH + p.d) * XH
    + (457/100 - p.YA) / p.YA * (p.bA + p.d) * XA

lemma L24_aux {p : P24} (hp : Good24 p) {O₁ S₁ N₁ Xs₁ XH₁ XA₁ O₂ S₂ N₂ Xs₂ XH₂ XA₂ : ℝ}
    (h₁ : IsEq24 p O₁ S₁ N₁ Xs₁ XH₁ XA₁) (h₂ : IsEq24 p O₂ S₂ N₂ Xs₂ XH₂ XA₂)
    (hlt : O₁ < O₂) : False := by
  obtain ⟨hD, hd, hbH, hbA, hYH, hYH1, hYA, hYA2, hfP, hfP1, hiXB, hiXP, hkh, hKX, hμH, hKS,
    hKOH, hμA, hKNH, hKOA, hkLa, hΓ⟩ := hp
  obtain ⟨hO₁, hS₁, hS₁l, hN₁, hXs₁, hXH₁, gH₁, gA₁, eS₁, eX₁, eN₁, eO₁⟩ := h₁
  obtain ⟨hO₂, hS₂, hS₂l, hN₂, hXs₂, hXH₂, gH₂, gA₂, eS₂, eX₂, eN₂, eO₂⟩ := h₂
  have hS : S₂ < S₁ := S_strict_anti hμH hKS hKOH hS₁ hO₁ hlt gH₁ gH₂
  have hN : N₂ < N₁ := S_strict_anti hμA hKNH hKOA hN₁ hO₁ hlt gA₁ gA₂
  set mH := p.bH + p.d with hmH
  set mA := p.bA + p.d with hmA
  have hmH0 : 0 < mH := by linarith
  have hmA0 : 0 < mA := by linarith
  set e := p.iXB - p.fP * p.iXP with he
  set den := (p.iXB + 1 / p.YA) * mA - e * p.bA with hden
  set δ := p.iXB * mH - e * p.bH with hδ
  have he_le : e ≤ p.iXB := by rw [he]; linarith [mul_nonneg hfP hiXP]
  have hinvYA : 0 < 1 / p.YA := by positivity
  have hden0 : 0 < den := by
    rw [hden]
    have h1 : e * p.bA ≤ p.iXB * p.bA := mul_le_mul_of_nonneg_right he_le hbA.le
    have h2 : p.iXB * p.bA ≤ p.iXB * mA := mul_le_mul_of_nonneg_left (by linarith) hiXB
    have h3 : 0 < 1 / p.YA * mA := mul_pos hinvYA hmA0
    have : (p.iXB + 1 / p.YA) * mA = p.iXB * mA + 1 / p.YA * mA := by ring
    linarith
  have hδ0 : 0 ≤ δ := by
    rw [hδ]
    have h1 : e * p.bH ≤ p.iXB * p.bH := mul_le_mul_of_nonneg_right he_le hbH.le
    have h2 : p.iXB * p.bH ≤ p.iXB * mH := mul_le_mul_of_nonneg_left (by linarith) hiXB
    linarith
  -- hidrólisis
  have hq1 : 0 < p.KX * XH₁ + Xs₁ := by positivity
  have hq2 : 0 < p.KX * XH₂ + Xs₂ := by positivity
  obtain ⟨H₁, hH₁⟩ : ∃ H, H = p.kh * Xs₁ * XH₁ / (p.KX * XH₁ + Xs₁) := ⟨_, rfl⟩
  obtain ⟨H₂, hH₂⟩ : ∃ H, H = p.kh * Xs₂ * XH₂ / (p.KX * XH₂ + Xs₂) := ⟨_, rfl⟩
  rw [← hH₁] at eS₁ eX₁
  rw [← hH₂] at eS₂ eX₂
  have hH₁' : H₁ * (p.KX * XH₁ + Xs₁) = p.kh * Xs₁ * XH₁ := by rw [hH₁]; field_simp
  have hH₂' : H₂ * (p.KX * XH₂ + Xs₂) = p.kh * Xs₂ * XH₂ := by rw [hH₂]; field_simp
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = p.D * (p.Sin - S₁) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, c = p.D * (p.Sin - S₂) := ⟨_, rfl⟩
  have hc2pos : 0 < c₂ := by rw [hc₂]; exact mul_pos hD (by linarith)
  have hclt : c₁ < c₂ := by rw [hc₁, hc₂]; exact mul_lt_mul_of_pos_left (by linarith) hD
  have E1 : H₁ * p.YH = mH * XH₁ - c₁ * p.YH := by
    have : mH * XH₁ / p.YH * p.YH = mH * XH₁ := by field_simp
    rw [hc₁]; linear_combination p.YH * eS₁ + this
  have E2 : H₂ * p.YH = mH * XH₂ - c₂ * p.YH := by
    have : mH * XH₂ / p.YH * p.YH = mH * XH₂ := by field_simp
    rw [hc₂]; linear_combination p.YH * eS₂ + this
  have XA₁e : den * XA₁ = p.D * (p.Nin - N₁) - δ * XH₁ := by
    rw [hden, hδ]; linear_combination (-1 : ℝ) * eN₁
  have XA₂e : den * XA₂ = p.D * (p.Nin - N₂) - δ * XH₂ := by
    rw [hden, hδ]; linear_combination (-1 : ℝ) * eN₂
  set A' := den * (mH / p.YH - (1 - p.fP) * p.bH) + (1 - p.fP) * p.bA * δ with hA'
  have hA'0 : 0 < A' := by
    have : mH ≤ mH / p.YH := by
      rw [le_div_iff₀ hYH]
      have := mul_le_mul_of_nonneg_left hYH1 hmH0.le
      linarith
    have hb1 : (1 - p.fP) * p.bH ≤ p.bH := by
      have : (1 - p.fP) * p.bH = p.bH - p.fP * p.bH := by ring
      linarith [mul_nonneg hfP hbH.le]
    have h1 : 0 < mH / p.YH - (1 - p.fP) * p.bH := by linarith
    have h2 : 0 ≤ (1 - p.fP) * p.bA * δ :=
      mul_nonneg (mul_nonneg (by linarith) hbA.le) hδ0
    rw [hA']; linarith [mul_pos hden0 h1]
  have hdd : 0 < den * p.d := mul_pos hden0 hd
  obtain ⟨K₁, hK₁⟩ : ∃ K, K = den * (c₁ + p.D * p.Xsin) + (1 - p.fP) * p.bA * (p.D * (p.Nin - N₁)) :=
    ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K, K = den * (c₂ + p.D * p.Xsin) + (1 - p.fP) * p.bA * (p.D * (p.Nin - N₂)) :=
    ⟨_, rfl⟩
  have L1 : A' * XH₁ + den * p.d * Xs₁ = K₁ := by
    rw [hA', hK₁, hc₁]
    linear_combination -den * (eS₁ + eX₁) + (1 - p.fP) * p.bA * XA₁e
  have L2 : A' * XH₂ + den * p.d * Xs₂ = K₂ := by
    rw [hA', hK₂, hc₂]
    linear_combination -den * (eS₂ + eX₂) + (1 - p.fP) * p.bA * XA₂e
  have hKle : K₁ ≤ K₂ := by
    rw [hK₁, hK₂]
    have h1 : den * (c₁ + p.D * p.Xsin) ≤ den * (c₂ + p.D * p.Xsin) :=
      mul_le_mul_of_nonneg_left (by linarith) hden0.le
    have h2 : (1 - p.fP) * p.bA * (p.D * (p.Nin - N₁)) ≤ (1 - p.fP) * p.bA * (p.D * (p.Nin - N₂)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hD.le)
        (mul_nonneg (by linarith) hbA.le)
    linarith
  have hXH : XH₁ < XH₂ :=
    XH_mono hA'0 hdd hkh hKX hYH hXH₁ hXH₂ hXs₁ hXs₂ hc2pos hclt hKle L1 L2 hH₁' hH₂' hq1 hq2 E1 E2
  -- balance de oxígeno multiplicado por den
  set aH := (1 - p.YH) / p.YH * mH with haH
  set aA := (457/100 - p.YA) / p.YA * mA with haA
  have haA0 : 0 < aA := by
    rw [haA]; exact mul_pos (div_pos (by linarith) hYA) hmA0
  have B1 : den * (p.kLa * (p.Osat - O₁)) = (den * aH - aA * δ) * XH₁ + aA * (p.D * (p.Nin - N₁)) := by
    linear_combination den * eO₁ + aA * XA₁e
  have B2 : den * (p.kLa * (p.Osat - O₂)) = (den * aH - aA * δ) * XH₂ + aA * (p.D * (p.Nin - N₂)) := by
    linear_combination den * eO₂ + aA * XA₂e
  have hΓ' : 0 ≤ den * aH - aA * δ := by
    rw [hden, haH, haA, hδ, he]; linarith
  have lhs : den * (p.kLa * (p.Osat - O₂)) < den * (p.kLa * (p.Osat - O₁)) := by
    apply mul_lt_mul_of_pos_left _ hden0
    exact mul_lt_mul_of_pos_left (by linarith) hkLa
  have r1 : (den * aH - aA * δ) * XH₁ ≤ (den * aH - aA * δ) * XH₂ :=
    mul_le_mul_of_nonneg_left hXH.le hΓ'
  have r2 : aA * (p.D * (p.Nin - N₁)) < aA * (p.D * (p.Nin - N₂)) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (by linarith) hD) haA0
  linarith

/-- **L2.4**: con `Γ ≥ 0`, el equilibrio de coexistencia con kLa fijo es único. -/
theorem L24_unique {p : P24} (hp : Good24 p) {O₁ S₁ N₁ Xs₁ XH₁ XA₁ O₂ S₂ N₂ Xs₂ XH₂ XA₂ : ℝ}
    (h₁ : IsEq24 p O₁ S₁ N₁ Xs₁ XH₁ XA₁) (h₂ : IsEq24 p O₂ S₂ N₂ Xs₂ XH₂ XA₂) :
    O₁ = O₂ ∧ S₁ = S₂ ∧ N₁ = N₂ ∧ XH₁ = XH₂ ∧ Xs₁ = Xs₂ ∧ XA₁ = XA₂ := by
  have hO : O₁ = O₂ := by
    rcases lt_trichotomy O₁ O₂ with h | h | h
    · exact (L24_aux hp h₁ h₂ h).elim
    · exact h
    · exact (L24_aux hp h₂ h₁ h).elim
  subst hO
  obtain ⟨hD, hd, hbH, hbA, hYH, hYH1, hYA, hYA2, hfP, hfP1, hiXB, hiXP, hkh, hKX, hμH, hKS,
    hKOH, hμA, hKNH, hKOA, hkLa, hΓ⟩ := hp
  obtain ⟨hO₁, hS₁, hS₁l, hN₁, hXs₁, hXH₁, gH₁, gA₁, eS₁, eX₁, eN₁, eO₁⟩ := h₁
  obtain ⟨-, hS₂, hS₂l, hN₂, hXs₂, hXH₂, gH₂, gA₂, eS₂, eX₂, eN₂, eO₂⟩ := h₂
  -- tasas efectivas con el O común
  have hq : 0 < p.KOH + O₁ := by linarith
  have hqA : 0 < p.KOA + O₁ := by linarith
  have gH₁' : (p.μH * O₁ / (p.KOH + O₁)) * S₁ = (p.bH + p.d) * (p.KS + S₁) := by
    field_simp; linear_combination gH₁
  have gH₂' : (p.μH * O₁ / (p.KOH + O₁)) * S₂ = (p.bH + p.d) * (p.KS + S₂) := by
    field_simp; linear_combination gH₂
  have gA₁' : (p.μA * O₁ / (p.KOA + O₁)) * N₁ = (p.bA + p.d) * (p.KNH + N₁) := by
    field_simp; linear_combination gA₁
  have gA₂' : (p.μA * O₁ / (p.KOA + O₁)) * N₂ = (p.bA + p.d) * (p.KNH + N₂) := by
    field_simp; linear_combination gA₂
  have hμ' : p.bH + p.d < p.μH * O₁ / (p.KOH + O₁) := rate_gt (by linarith) hKS hS₁.le gH₁'
  have hSin : (p.bH + p.d) * (p.KS + p.Sin) < (p.μH * O₁ / (p.KOH + O₁)) * p.Sin := by
    have key : (p.μH * O₁ / (p.KOH + O₁)) * p.Sin - (p.bH + p.d) * (p.KS + p.Sin)
        = (p.μH * O₁ / (p.KOH + O₁) - (p.bH + p.d)) * (p.Sin - S₁) := by
      linear_combination gH₁'
    have : 0 < (p.μH * O₁ / (p.KOH + O₁) - (p.bH + p.d)) * (p.Sin - S₁) :=
      mul_pos (by linarith) (by linarith)
    linarith
  obtain ⟨a, b, c, d', e'⟩ := L21_unique hD hd hbH hbA hYH hYH1 hYA hfP hfP1 hiXB hiXP hkh hKX hKS hKNH
    hSin hS₁.le hS₂.le hN₁ hN₂ hXs₁ hXs₂ hXH₁ hXH₂ gH₁' gH₂' gA₁' gA₂' eS₁ eS₂ eX₁ eX₂ eN₁ eN₂
  exact ⟨rfl, a, b, c, d', e'⟩

end Sludge
