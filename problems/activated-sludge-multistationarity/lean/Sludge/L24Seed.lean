import Sludge.L24B
import Sludge.L21Seed

/-!
# L2.4 con siembra: kLa fijo + muerte–regeneración + hidrólisis + nitrificantes + N + X_H,in > 0

El caso más cercano a una planta real que cubrimos: oxígeno como estado (kLa fijo) y biomasa heterótrofa
en el afluente. Con `Γ ≥ 0` (que se cumple con rendimientos BSM1/ASM1 para toda edad de lodo) y
`S < S_in` en los equilibrios, la coexistencia es única.

Argumento (O₁ < O₂ ⇒ contradicción):
1. balance de O × den: `Γ (XH₁ − XH₂) > aA D (N₁ − N₂) > 0` ⇒ `XH₁ > XH₂`;
2. si `S₁ < S₂`: μ(S, O) crece en ambos ⇒ `mH − D XHin/XH` crece ⇒ `XH₁ < XH₂`. Contradicción;
3. si `S₁ ≥ S₂`: `c′₁ ≤ c′₂` y `K₁ ≤ K₂` ⇒ (`XH_mono_le`) `XH₁ ≤ XH₂`. Contradicción.
Con O igual: N igual; S igual por estática comparativa; luego XH, Xs y XA.
-/

namespace Sludge

/-- Equilibrio de coexistencia del modelo L2.4 con siembra `XHin`. -/
def IsEq24S (p : P24) (XHin O S N Xs XH XA : ℝ) : Prop :=
  0 < O ∧ 0 < S ∧ S < p.Sin ∧ 0 < N ∧ 0 ≤ Xs ∧ 0 < XH ∧
  p.μH * S * O * XH = (p.KS + S) * (p.KOH + O) * ((p.bH + p.d) * XH - p.D * XHin) ∧
  p.μA * N * O = (p.bA + p.d) * (p.KNH + N) * (p.KOA + O) ∧
  p.D * (p.Sin - S) - ((p.bH + p.d) * XH - p.D * XHin) / p.YH
    + p.kh * Xs * XH / (p.KX * XH + Xs) = 0 ∧
  p.D * p.Xsin - p.d * Xs + (1 - p.fP) * (p.bH * XH + p.bA * XA)
    - p.kh * Xs * XH / (p.KX * XH + Xs) = 0 ∧
  p.D * (p.Nin - N) - p.iXB * ((p.bH + p.d) * XH - p.D * XHin) - (p.iXB + 1 / p.YA) * (p.bA + p.d) * XA
    + (p.iXB - p.fP * p.iXP) * (p.bH * XH + p.bA * XA) = 0 ∧
  p.kLa * (p.Osat - O) = (1 - p.YH) / p.YH * ((p.bH + p.d) * XH - p.D * XHin)
    + (457/100 - p.YA) / p.YA * (p.bA + p.d) * XA

/-- Crecimiento con siembra: si (S, O) sube (uno estrictamente), XH sube. -/
lemma seed_XH_mono {μH KS KOH mH D XHin S₁ O₁ X₁ S₂ O₂ X₂ : ℝ} (hμ : 0 < μH) (hKS : 0 < KS)
    (hKOH : 0 < KOH) (hD : 0 < D) (hXHin : 0 < XHin) (hS₁ : 0 < S₁) (hO₁ : 0 < O₁)
    (hX₁ : 0 < X₁) (hX₂ : 0 < X₂) (hS : S₁ ≤ S₂) (hO : O₁ ≤ O₂) (hstrict : S₁ < S₂ ∨ O₁ < O₂)
    (g₁ : μH * S₁ * O₁ * X₁ = (KS + S₁) * (KOH + O₁) * (mH * X₁ - D * XHin))
    (g₂ : μH * S₂ * O₂ * X₂ = (KS + S₂) * (KOH + O₂) * (mH * X₂ - D * XHin)) : X₁ < X₂ := by
  -- m_i := mH − D XHin / X_i; entonces μH S_i O_i = m_i (KS+S_i)(KOH+O_i)
  have h1 : μH * S₁ * O₁ = (mH - D * XHin / X₁) * (KS + S₁) * (KOH + O₁) := by
    field_simp; linear_combination g₁
  have h2 : μH * S₂ * O₂ = (mH - D * XHin / X₂) * (KS + S₂) * (KOH + O₂) := by
    field_simp; linear_combination g₂
  have lt := dmonod_strict hμ hKS hKOH hS₁ hO₁ hS hO hstrict h1
  rw [h2] at lt
  have q : 0 < (KS + S₂) * (KOH + O₂) := by
    have : 0 < KS + S₂ := by linarith
    have : 0 < KOH + O₂ := by linarith
    positivity
  have : mH - D * XHin / X₁ < mH - D * XHin / X₂ := by
    have e1 : (mH - D * XHin / X₁) * (KS + S₂) * (KOH + O₂) = (mH - D * XHin / X₁) * ((KS + S₂) * (KOH + O₂)) := by ring
    have e2 : (mH - D * XHin / X₂) * (KS + S₂) * (KOH + O₂) = (mH - D * XHin / X₂) * ((KS + S₂) * (KOH + O₂)) := by ring
    rw [e1, e2] at lt
    exact lt_of_mul_lt_mul_right lt q.le
  have : D * XHin / X₂ < D * XHin / X₁ := by linarith
  rw [div_lt_div_iff₀ hX₂ hX₁] at this
  have hp : 0 < D * XHin := mul_pos hD hXHin
  by_contra hc; push_neg at hc
  have : D * XHin * X₂ ≤ D * XHin * X₁ := mul_le_mul_of_nonneg_left hc hp.le
  linarith

noncomputable section abreviaturas
variable (p : P24) (XHin : ℝ)
def den24 : ℝ := (p.iXB + 1 / p.YA) * (p.bA + p.d) - (p.iXB - p.fP * p.iXP) * p.bA
def δ24 : ℝ := p.iXB * (p.bH + p.d) - (p.iXB - p.fP * p.iXP) * p.bH
def A24 : ℝ := den24 p * ((p.bH + p.d) / p.YH - (1 - p.fP) * p.bH) + (1 - p.fP) * p.bA * δ24 p
def cS (S : ℝ) : ℝ := p.D * (p.Sin - S) + p.D * XHin / p.YH
def K24 (S N : ℝ) : ℝ :=
  den24 p * (cS p XHin S + p.D * p.Xsin) + (1 - p.fP) * p.bA * (p.D * (p.Nin - N) + p.iXB * p.D * XHin)
def aA24 : ℝ := (457/100 - p.YA) / p.YA * (p.bA + p.d)
def Γ24 : ℝ := den24 p * ((1 - p.YH) / p.YH * (p.bH + p.d)) - aA24 p * δ24 p
end abreviaturas

lemma good24_pos {p : P24} (hp : Good24 p) :
    0 < den24 p ∧ 0 ≤ δ24 p ∧ 0 < A24 p ∧ 0 < aA24 p ∧ 0 ≤ Γ24 p := by
  obtain ⟨hD, hd, hbH, hbA, hYH, hYH1, hYA, hYA2, hfP, hfP1, hiXB, hiXP, hkh, hKX, hμH, hKS,
    hKOH, hμA, hKNH, hKOA, hkLa, hΓ⟩ := hp
  have hmH0 : 0 < p.bH + p.d := by linarith
  have hmA0 : 0 < p.bA + p.d := by linarith
  have he_le : p.iXB - p.fP * p.iXP ≤ p.iXB := by linarith [mul_nonneg hfP hiXP]
  have hden : 0 < den24 p := by
    simp only [den24]
    have h1 : (p.iXB - p.fP * p.iXP) * p.bA ≤ p.iXB * p.bA := mul_le_mul_of_nonneg_right he_le hbA.le
    have h2 : p.iXB * p.bA ≤ p.iXB * (p.bA + p.d) := mul_le_mul_of_nonneg_left (by linarith) hiXB
    have h3 : 0 < 1 / p.YA * (p.bA + p.d) := mul_pos (by positivity) hmA0
    have : (p.iXB + 1 / p.YA) * (p.bA + p.d) = p.iXB * (p.bA + p.d) + 1 / p.YA * (p.bA + p.d) := by ring
    linarith
  have hδ : 0 ≤ δ24 p := by
    simp only [δ24]
    have h1 : (p.iXB - p.fP * p.iXP) * p.bH ≤ p.iXB * p.bH := mul_le_mul_of_nonneg_right he_le hbH.le
    have h2 : p.iXB * p.bH ≤ p.iXB * (p.bH + p.d) := mul_le_mul_of_nonneg_left (by linarith) hiXB
    linarith
  have hA : 0 < A24 p := by
    simp only [A24]
    have : p.bH + p.d ≤ (p.bH + p.d) / p.YH := by
      rw [le_div_iff₀ hYH]
      have := mul_le_mul_of_nonneg_left hYH1 hmH0.le
      linarith
    have hb1 : (1 - p.fP) * p.bH ≤ p.bH := by
      have : (1 - p.fP) * p.bH = p.bH - p.fP * p.bH := by ring
      linarith [mul_nonneg hfP hbH.le]
    have h1 : 0 < (p.bH + p.d) / p.YH - (1 - p.fP) * p.bH := by linarith
    have h2 : 0 ≤ (1 - p.fP) * p.bA * δ24 p := mul_nonneg (mul_nonneg (by linarith) hbA.le) hδ
    linarith [mul_pos hden h1]
  have haA : 0 < aA24 p := by
    simp only [aA24]; exact mul_pos (div_pos (by linarith) hYA) hmA0
  have hG : 0 ≤ Γ24 p := by
    simp only [Γ24, aA24, den24, δ24]; linarith
  exact ⟨hden, hδ, hA, haA, hG⟩

/-- Hechos derivados de un equilibrio con siembra. -/
lemma eq24S_facts {p : P24} (hp : Good24 p) {XHin O S N Xs XH XA : ℝ}
    (h : IsEq24S p XHin O S N Xs XH XA) :
    ∃ H, H * (p.KX * XH + Xs) = p.kh * Xs * XH ∧
      H * p.YH = (p.bH + p.d) * XH - cS p XHin S * p.YH ∧
      den24 p * XA = p.D * (p.Nin - N) + p.iXB * p.D * XHin - δ24 p * XH ∧
      A24 p * XH + den24 p * p.d * Xs = K24 p XHin S N ∧
      den24 p * (p.kLa * (p.Osat - O)) = Γ24 p * XH + aA24 p * (p.D * (p.Nin - N) + p.iXB * p.D * XHin)
        - den24 p * ((1 - p.YH) / p.YH) * (p.D * XHin) := by
  obtain ⟨hD, hd, hbH, hbA, hYH, hYH1, hYA, hYA2, hfP, hfP1, hiXB, hiXP, hkh, hKX, hμH, hKS,
    hKOH, hμA, hKNH, hKOA, hkLa, hΓ⟩ := hp
  obtain ⟨hO, hS, hSl, hN, hXs, hXH, gH, gA, eS, eX, eN, eO⟩ := h
  have hq : 0 < p.KX * XH + Xs := by positivity
  obtain ⟨H, hH⟩ : ∃ H, H = p.kh * Xs * XH / (p.KX * XH + Xs) := ⟨_, rfl⟩
  rw [← hH] at eS eX
  have Hc : H * (p.KX * XH + Xs) = p.kh * Xs * XH := by rw [hH]; field_simp
  have XAe : den24 p * XA = p.D * (p.Nin - N) + p.iXB * p.D * XHin - δ24 p * XH := by
    simp only [den24, δ24]; linear_combination (-1 : ℝ) * eN
  refine ⟨H, Hc, ?_, XAe, ?_, ?_⟩
  · have k1 : ((p.bH + p.d) * XH - p.D * XHin) / p.YH * p.YH = (p.bH + p.d) * XH - p.D * XHin := by field_simp
    have k2 : p.D * XHin / p.YH * p.YH = p.D * XHin := by field_simp
    simp only [cS]; linear_combination p.YH * eS + k1 + k2
  · have k : ((p.bH + p.d) * XH - p.D * XHin) / p.YH = (p.bH + p.d) / p.YH * XH - p.D * XHin / p.YH := by ring
    simp only [A24, K24, cS]
    linear_combination -(den24 p) * (eS + eX) + (1 - p.fP) * p.bA * XAe + den24 p * k
  · simp only [Γ24]
    have k : (1 - p.YH) / p.YH * ((p.bH + p.d) * XH - p.D * XHin)
        = (1 - p.YH) / p.YH * (p.bH + p.d) * XH - (1 - p.YH) / p.YH * (p.D * XHin) := by ring
    simp only [aA24] at *
    linear_combination den24 p * eO + (457/100 - p.YA) / p.YA * (p.bA + p.d) * XAe + den24 p * k

lemma cS_anti {p : P24} (hD : 0 < p.D) {XHin S₁ S₂ : ℝ} (h : S₁ ≤ S₂) : cS p XHin S₂ ≤ cS p XHin S₁ := by
  simp only [cS]; have := mul_le_mul_of_nonneg_left (show p.Sin - S₂ ≤ p.Sin - S₁ by linarith) hD.le; linarith

lemma cS_strict {p : P24} (hD : 0 < p.D) {XHin S₁ S₂ : ℝ} (h : S₁ < S₂) : cS p XHin S₂ < cS p XHin S₁ := by
  simp only [cS]; have := mul_lt_mul_of_pos_left (show p.Sin - S₂ < p.Sin - S₁ by linarith) hD; linarith

lemma cS_pos {p : P24} (hD : 0 < p.D) (hYH : 0 < p.YH) {XHin S : ℝ} (hX : 0 < XHin) (h : S < p.Sin) :
    0 < cS p XHin S := by
  simp only [cS]
  have : 0 < p.D * (p.Sin - S) := mul_pos hD (by linarith)
  have : 0 < p.D * XHin / p.YH := by positivity
  linarith

lemma K24_mono {p : P24} (hp : Good24 p) {XHin S₁ N₁ S₂ N₂ : ℝ}
    (hc : cS p XHin S₁ ≤ cS p XHin S₂) (hN : N₂ ≤ N₁) : K24 p XHin S₁ N₁ ≤ K24 p XHin S₂ N₂ := by
  obtain ⟨hden, -, -, -, -⟩ := good24_pos hp
  obtain ⟨hD, hd, hbH, hbA, hYH, hYH1, hYA, hYA2, hfP, hfP1, -⟩ := hp
  simp only [K24]
  have h1 : den24 p * (cS p XHin S₁ + p.D * p.Xsin) ≤ den24 p * (cS p XHin S₂ + p.D * p.Xsin) :=
    mul_le_mul_of_nonneg_left (by linarith) hden.le
  have h2 : (1 - p.fP) * p.bA * (p.D * (p.Nin - N₁) + p.iXB * p.D * XHin)
      ≤ (1 - p.fP) * p.bA * (p.D * (p.Nin - N₂) + p.iXB * p.D * XHin) := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith) hbA.le)
    have := mul_le_mul_of_nonneg_left (show p.Nin - N₁ ≤ p.Nin - N₂ by linarith) hD.le
    linarith
  linarith

lemma L24S_aux_O {p : P24} (hp : Good24 p) {XHin : ℝ} (hXHin : 0 < XHin)
    {O₁ S₁ N₁ Xs₁ XH₁ XA₁ O₂ S₂ N₂ Xs₂ XH₂ XA₂ : ℝ}
    (h₁ : IsEq24S p XHin O₁ S₁ N₁ Xs₁ XH₁ XA₁) (h₂ : IsEq24S p XHin O₂ S₂ N₂ Xs₂ XH₂ XA₂)
    (hlt : O₁ < O₂) : False := by
  obtain ⟨hden, hδ, hA, haA, hG⟩ := good24_pos hp
  obtain ⟨H₁, Hc₁, E₁, XA₁e, L₁, B₁⟩ := eq24S_facts hp h₁
  obtain ⟨H₂, Hc₂, E₂, XA₂e, L₂, B₂⟩ := eq24S_facts hp h₂
  obtain ⟨hD, hd, hbH, hbA, hYH, hYH1, hYA, hYA2, hfP, hfP1, hiXB, hiXP, hkh, hKX, hμH, hKS,
    hKOH, hμA, hKNH, hKOA, hkLa, hΓ⟩ := hp
  obtain ⟨hO₁, hS₁, hSl₁, hN₁, hXs₁, hXH₁, gH₁, gA₁, -⟩ := h₁
  obtain ⟨hO₂, hS₂, hSl₂, hN₂, hXs₂, hXH₂, gH₂, gA₂, -⟩ := h₂
  have hN : N₂ < N₁ := S_strict_anti hμA hKNH hKOA hN₁ hO₁ hlt gA₁ gA₂
  -- balance de O: Γ (XH₁ − XH₂) > aA D (N₁ − N₂) > 0
  have hXH : XH₂ < XH₁ := by
    have e : den24 p * (p.kLa * (p.Osat - O₁)) - den24 p * (p.kLa * (p.Osat - O₂))
        = Γ24 p * (XH₁ - XH₂) + aA24 p * (p.D * (N₂ - N₁)) := by linear_combination B₁ - B₂
    have lhs : 0 < den24 p * (p.kLa * (p.Osat - O₁)) - den24 p * (p.kLa * (p.Osat - O₂)) := by
      have : den24 p * (p.kLa * (p.Osat - O₁)) - den24 p * (p.kLa * (p.Osat - O₂)) = den24 p * p.kLa * (O₂ - O₁) := by ring
      rw [this]; exact mul_pos (mul_pos hden hkLa) (by linarith)
    have neg : aA24 p * (p.D * (N₂ - N₁)) < 0 := mul_neg_of_pos_of_neg haA (mul_neg_of_pos_of_neg hD (by linarith))
    by_contra hc; push_neg at hc
    have : Γ24 p * (XH₁ - XH₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hG (by linarith)
    linarith
  have hq1 : 0 < p.KX * XH₁ + Xs₁ := by positivity
  have hq2 : 0 < p.KX * XH₂ + Xs₂ := by positivity
  rcases lt_or_ge S₁ S₂ with hS | hS
  · have := seed_XH_mono hμH hKS hKOH hD hXHin hS₁ hO₁ hXH₁ hXH₂ hS.le hlt.le (Or.inl hS) gH₁ gH₂
    linarith
  · have hc : cS p XHin S₁ ≤ cS p XHin S₂ := cS_anti hD hS
    have hK : K24 p XHin S₁ N₁ ≤ K24 p XHin S₂ N₂ := K24_mono ⟨hD, hd, hbH, hbA, hYH, hYH1, hYA, hYA2,
      hfP, hfP1, hiXB, hiXP, hkh, hKX, hμH, hKS, hKOH, hμA, hKNH, hKOA, hkLa, hΓ⟩ hc hN.le
    have := XH_mono_le hA (mul_pos hden hd) hkh hKX hYH hXH₁ hXH₂ hXs₁ hXs₂
      (cS_pos hD hYH hXHin hSl₁) hc hK L₁ L₂ Hc₁ Hc₂ hq1 hq2 E₁ E₂
    linarith

lemma L24S_aux_S {p : P24} (hp : Good24 p) {XHin : ℝ} (hXHin : 0 < XHin)
    {O S₁ N₁ Xs₁ XH₁ XA₁ S₂ N₂ Xs₂ XH₂ XA₂ : ℝ}
    (h₁ : IsEq24S p XHin O S₁ N₁ Xs₁ XH₁ XA₁) (h₂ : IsEq24S p XHin O S₂ N₂ Xs₂ XH₂ XA₂)
    (hlt : S₁ < S₂) : False := by
  obtain ⟨hden, hδ, hA, haA, hG⟩ := good24_pos hp
  obtain ⟨H₁, Hc₁, E₁, XA₁e, L₁, B₁⟩ := eq24S_facts hp h₁
  obtain ⟨H₂, Hc₂, E₂, XA₂e, L₂, B₂⟩ := eq24S_facts hp h₂
  have hp' := hp
  obtain ⟨hD, hd, hbH, hbA, hYH, hYH1, hYA, hYA2, hfP, hfP1, hiXB, hiXP, hkh, hKX, hμH, hKS,
    hKOH, hμA, hKNH, hKOA, hkLa, hΓ⟩ := hp
  obtain ⟨hO, hS₁, hSl₁, hN₁, hXs₁, hXH₁, gH₁, gA₁, -⟩ := h₁
  obtain ⟨-, hS₂, hSl₂, hN₂, hXs₂, hXH₂, gH₂, gA₂, -⟩ := h₂
  have hNa := S_antitone hμA hKNH hKOA hN₁ hO le_rfl gA₁ gA₂
  have hNb := S_antitone hμA hKNH hKOA hN₂ hO le_rfl gA₂ gA₁
  have hNe : N₁ = N₂ := le_antisymm (by linarith) (by linarith)
  subst hNe
  have hq1 : 0 < p.KX * XH₁ + Xs₁ := by positivity
  have hq2 : 0 < p.KX * XH₂ + Xs₂ := by positivity
  -- crecimiento: XH₁ < XH₂
  have g := seed_XH_mono hμH hKS hKOH hD hXHin hS₁ hO hXH₁ hXH₂ hlt.le le_rfl (Or.inl hlt) gH₁ gH₂
  -- estática comparativa: c′₂ < c′₁, K₂ ≤ K₁ ⇒ XH₂ < XH₁
  have hc : cS p XHin S₂ < cS p XHin S₁ := cS_strict hD hlt
  have hK : K24 p XHin S₂ N₁ ≤ K24 p XHin S₁ N₁ := K24_mono hp' hc.le le_rfl
  have := XH_mono hA (mul_pos hden hd) hkh hKX hYH hXH₂ hXH₁ hXs₂ hXs₁ (cS_pos hD hYH hXHin hSl₁) hc hK
    L₂ L₁ Hc₂ Hc₁ hq2 hq1 E₂ E₁
  linarith

/-- **L2.4 con siembra**: kLa fijo, muerte–regeneración, hidrólisis, nitrificantes, N y X_H,in > 0.
Con `Γ ≥ 0`, el equilibrio de coexistencia (con S < S_in) es único. -/
theorem L24_seed_unique {p : P24} (hp : Good24 p) {XHin : ℝ} (hXHin : 0 < XHin)
    {O₁ S₁ N₁ Xs₁ XH₁ XA₁ O₂ S₂ N₂ Xs₂ XH₂ XA₂ : ℝ}
    (h₁ : IsEq24S p XHin O₁ S₁ N₁ Xs₁ XH₁ XA₁) (h₂ : IsEq24S p XHin O₂ S₂ N₂ Xs₂ XH₂ XA₂) :
    O₁ = O₂ ∧ S₁ = S₂ ∧ N₁ = N₂ ∧ XH₁ = XH₂ ∧ Xs₁ = Xs₂ ∧ XA₁ = XA₂ := by
  have hO : O₁ = O₂ := by
    rcases lt_trichotomy O₁ O₂ with h | h | h
    · exact (L24S_aux_O hp hXHin h₁ h₂ h).elim
    · exact h
    · exact (L24S_aux_O hp hXHin h₂ h₁ h).elim
  subst hO
  have hS : S₁ = S₂ := by
    rcases lt_trichotomy S₁ S₂ with h | h | h
    · exact (L24S_aux_S hp hXHin h₁ h₂ h).elim
    · exact h
    · exact (L24S_aux_S hp hXHin h₂ h₁ h).elim
  subst hS
  obtain ⟨hden, hδ, hA, haA, hG⟩ := good24_pos hp
  obtain ⟨H₁, Hc₁, E₁, XA₁e, L₁, B₁⟩ := eq24S_facts hp h₁
  obtain ⟨H₂, Hc₂, E₂, XA₂e, L₂, B₂⟩ := eq24S_facts hp h₂
  obtain ⟨hD, hd, hbH, hbA, hYH, hYH1, hYA, hYA2, hfP, hfP1, hiXB, hiXP, hkh, hKX, hμH, hKS,
    hKOH, hμA, hKNH, hKOA, hkLa, hΓ⟩ := hp
  obtain ⟨hO, hS₁, hSl₁, hN₁, hXs₁, hXH₁, gH₁, gA₁, -⟩ := h₁
  obtain ⟨-, -, -, hN₂, hXs₂, hXH₂, gH₂, gA₂, -⟩ := h₂
  have hNa := S_antitone hμA hKNH hKOA hN₁ hO le_rfl gA₁ gA₂
  have hNb := S_antitone hμA hKNH hKOA hN₂ hO le_rfl gA₂ gA₁
  have hNe : N₁ = N₂ := le_antisymm (by linarith) (by linarith)
  subst hNe
  have hXH : XH₁ = XH₂ := by
    have q : 0 < (p.KS + S₁) * (p.KOH + O₁) := by
      have : 0 < p.KS + S₁ := by linarith
      have : 0 < p.KOH + O₁ := by linarith
      positivity
    have a : XH₁ * ((p.bH + p.d) * ((p.KS + S₁) * (p.KOH + O₁)) - p.μH * S₁ * O₁)
        = (p.KS + S₁) * (p.KOH + O₁) * (p.D * XHin) := by linear_combination -gH₁
    have b : XH₂ * ((p.bH + p.d) * ((p.KS + S₁) * (p.KOH + O₁)) - p.μH * S₁ * O₁)
        = (p.KS + S₁) * (p.KOH + O₁) * (p.D * XHin) := by linear_combination -gH₂
    have gpos : 0 < (p.bH + p.d) * ((p.KS + S₁) * (p.KOH + O₁)) - p.μH * S₁ * O₁ := by
      have hr : 0 < (p.KS + S₁) * (p.KOH + O₁) * (p.D * XHin) := mul_pos q (mul_pos hD hXHin)
      by_contra hc; push_neg at hc
      have : XH₁ * ((p.bH + p.d) * ((p.KS + S₁) * (p.KOH + O₁)) - p.μH * S₁ * O₁) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hXH₁.le hc
      linarith
    have : (XH₁ - XH₂) * ((p.bH + p.d) * ((p.KS + S₁) * (p.KOH + O₁)) - p.μH * S₁ * O₁) = 0 := by
      linear_combination a - b
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  subst hXH
  have hXs : Xs₁ = Xs₂ := by
    have : den24 p * p.d * (Xs₁ - Xs₂) = 0 := by linear_combination L₁ - L₂
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (mul_pos hden hd).ne'
    · linarith
  have hXA : XA₁ = XA₂ := by
    have : den24 p * (XA₁ - XA₂) = 0 := by linear_combination XA₁e - XA₂e
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hden.ne'
    · linarith
  exact ⟨rfl, rfl, rfl, rfl, hXs, hXA⟩

end Sludge
