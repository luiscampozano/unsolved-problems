import Sludge.L24

/-!
# L2.4 b: kLa fijo + muerte–regeneración — sin histéresis de nitrificación (Γ ≥ 0)

Si existe el equilibrio de coexistencia (con `XA > 0`), el estado solo-heterótrofos es invadible
por los nitrificantes: no hay biestabilidad "nitrifica / no nitrifica".
-/

namespace Sludge

/-- Versión no estricta de `XH_mono`: si `c` y `K` no bajan, `XH` no baja. -/
lemma XH_mono_le {A dd kh KX Y m c₁ c₂ K₁ K₂ x₁ y₁ x₂ y₂ G₁ G₂ : ℝ}
    (hA : 0 < A) (hdd : 0 < dd) (hkh : 0 < kh) (hKX : 0 < KX) (hY : 0 < Y)
    (hx1 : 0 < x₁) (hx2 : 0 < x₂) (hy1 : 0 ≤ y₁) (hy2 : 0 ≤ y₂)
    (hc1 : 0 < c₁) (hc : c₁ ≤ c₂) (hK : K₁ ≤ K₂)
    (hL1 : A * x₁ + dd * y₁ = K₁) (hL2 : A * x₂ + dd * y₂ = K₂)
    (hG1 : G₁ * (KX * x₁ + y₁) = kh * y₁ * x₁) (hG2 : G₂ * (KX * x₂ + y₂) = kh * y₂ * x₂)
    (hq1 : 0 < KX * x₁ + y₁) (hq2 : 0 < KX * x₂ + y₂)
    (hE1 : G₁ * Y = m * x₁ - c₁ * Y) (hE2 : G₂ * Y = m * x₂ - c₂ * Y) : x₁ ≤ x₂ := by
  by_contra hc'; push_neg at hc'
  have hK1 : 0 < K₁ := by rw [← hL1]; positivity
  -- r₂ > r₁ :  y₂ x₁ > y₁ x₂
  have hr : y₁ * x₂ < y₂ * x₁ := by
    have e : dd * (y₂ * x₁ - y₁ * x₂) = K₂ * x₁ - K₁ * x₂ := by
      linear_combination x₁ * hL2 - x₂ * hL1
    have h1 : K₁ * x₂ < K₁ * x₁ := mul_lt_mul_of_pos_left hc' hK1
    have h2 : K₁ * x₁ ≤ K₂ * x₁ := mul_le_mul_of_nonneg_right hK hx1.le
    have : 0 < dd * (y₂ * x₁ - y₁ * x₂) := by rw [e]; linarith
    have := pos_of_mul_pos_right this hdd.le
    linarith
  have g1 : G₁ / x₁ = kh * y₁ / (KX * x₁ + y₁) := by
    rw [div_eq_div_iff hx1.ne' hq1.ne']; linear_combination hG1
  have g2 : G₂ / x₂ = kh * y₂ / (KX * x₂ + y₂) := by
    rw [div_eq_div_iff hx2.ne' hq2.ne']; linear_combination hG2
  have hg : G₁ / x₁ < G₂ / x₂ := by
    rw [g1, g2, div_lt_div_iff₀ hq1 hq2]
    have : kh * y₂ * (KX * x₁ + y₁) - kh * y₁ * (KX * x₂ + y₂) = kh * KX * (y₂ * x₁ - y₁ * x₂) := by ring
    nlinarith [mul_pos hkh hKX]
  have k1 : x₁ * (G₁ / x₁ * Y) = G₁ * Y := by field_simp
  have k2 : x₂ * (G₂ / x₂ * Y) = G₂ * Y := by field_simp
  have f1 : c₁ * Y = x₁ * (m - G₁ / x₁ * Y) := by rw [mul_sub, k1]; linarith
  have f2 : c₂ * Y = x₂ * (m - G₂ / x₂ * Y) := by rw [mul_sub, k2]; linarith
  have hpos1 : 0 < m - G₁ / x₁ * Y := by
    have : 0 < x₁ * (m - G₁ / x₁ * Y) := by rw [← f1]; positivity
    exact pos_of_mul_pos_right this hx1.le
  have h3 : m - G₂ / x₂ * Y < m - G₁ / x₁ * Y := by nlinarith
  have : x₂ * (m - G₂ / x₂ * Y) < x₁ * (m - G₁ / x₁ * Y) := by
    rcases le_or_gt (m - G₂ / x₂ * Y) 0 with h | h
    · have : x₂ * (m - G₂ / x₂ * Y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx2.le h
      nlinarith [mul_pos hx1 hpos1]
    · calc x₂ * (m - G₂ / x₂ * Y) < x₁ * (m - G₂ / x₂ * Y) := mul_lt_mul_of_pos_right hc' h
        _ < x₁ * (m - G₁ / x₁ * Y) := mul_lt_mul_of_pos_left h3 hx1
  rw [← f1, ← f2] at this
  have := (mul_lt_mul_iff_of_pos_right hY).mp this
  linarith

/-- Equilibrio solo-heterótrofos (XA = 0) del modelo L2.4, con el amonio `N0` que deja. -/
def IsH24 (p : P24) (O S Xs XH N0 : ℝ) : Prop :=
  0 < O ∧ 0 < S ∧ S < p.Sin ∧ 0 ≤ Xs ∧ 0 < XH ∧
  p.μH * S * O = (p.bH + p.d) * (p.KS + S) * (p.KOH + O) ∧
  p.D * (p.Sin - S) - (p.bH + p.d) * XH / p.YH + p.kh * Xs * XH / (p.KX * XH + Xs) = 0 ∧
  p.D * p.Xsin - p.d * Xs + (1 - p.fP) * (p.bH * XH) - p.kh * Xs * XH / (p.KX * XH + Xs) = 0 ∧
  p.D * (p.Nin - N0) - p.iXB * (p.bH + p.d) * XH + (p.iXB - p.fP * p.iXP) * (p.bH * XH) = 0 ∧
  p.kLa * (p.Osat - O) = (1 - p.YH) / p.YH * (p.bH + p.d) * XH

/-- **L2.4 b**: con `Γ ≥ 0`, si existe la coexistencia con `XA > 0`, el estado solo-heterótrofos
no puede ser no invadible por los nitrificantes. -/
theorem L24_no_nitrification_hysteresis {p : P24} (hp : Good24 p)
    {Oc Sc Nc Xsc XHc XAc O0 S0 Xs0 XH0 N0 : ℝ}
    (hc : IsEq24 p Oc Sc Nc Xsc XHc XAc) (hXA : 0 < XAc) (h0 : IsH24 p O0 S0 Xs0 XH0 N0)
    (noinv : N0 ≤ 0 ∨ p.μA * N0 * O0 ≤ (p.bA + p.d) * (p.KNH + N0) * (p.KOA + O0)) : False := by
  obtain ⟨hD, hd, hbH, hbA, hYH, hYH1, hYA, hYA2, hfP, hfP1, hiXB, hiXP, hkh, hKX, hμH, hKS,
    hKOH, hμA, hKNH, hKOA, hkLa, hΓ⟩ := hp
  obtain ⟨hOc, hSc, hScl, hNc, hXsc, hXHc, gHc, gAc, eSc, eXc, eNc, eOc⟩ := hc
  obtain ⟨hO0, hS0, hS0l, hXs0, hXH0, gH0, eS0, eX0, eN0, eO0⟩ := h0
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
  set aH := (1 - p.YH) / p.YH * mH with haH
  set aA := (457/100 - p.YA) / p.YA * mA with haA
  have haA0 : 0 < aA := by rw [haA]; exact mul_pos (div_pos (by linarith) hYA) hmA0
  have hΓ' : aA * δ ≤ den * aH := by rw [hden, haH, haA, hδ, he]; linarith
  -- hidrólisis
  have hqc : 0 < p.KX * XHc + Xsc := by positivity
  have hq0 : 0 < p.KX * XH0 + Xs0 := by positivity
  obtain ⟨Hc, hHc⟩ : ∃ H, H = p.kh * Xsc * XHc / (p.KX * XHc + Xsc) := ⟨_, rfl⟩
  obtain ⟨H0, hH0⟩ : ∃ H, H = p.kh * Xs0 * XH0 / (p.KX * XH0 + Xs0) := ⟨_, rfl⟩
  rw [← hHc] at eSc eXc
  rw [← hH0] at eS0 eX0
  have hHc' : Hc * (p.KX * XHc + Xsc) = p.kh * Xsc * XHc := by rw [hHc]; field_simp
  have hH0' : H0 * (p.KX * XH0 + Xs0) = p.kh * Xs0 * XH0 := by rw [hH0]; field_simp
  obtain ⟨cc, hcc⟩ : ∃ c, c = p.D * (p.Sin - Sc) := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c, c = p.D * (p.Sin - S0) := ⟨_, rfl⟩
  have hcc0 : 0 < cc := by rw [hcc]; exact mul_pos hD (by linarith)
  have hc00 : 0 < c0 := by rw [hc0]; exact mul_pos hD (by linarith)
  have Ec : Hc * p.YH = mH * XHc - cc * p.YH := by
    have : mH * XHc / p.YH * p.YH = mH * XHc := by field_simp
    rw [hcc]; linear_combination p.YH * eSc + this
  have E0 : H0 * p.YH = mH * XH0 - c0 * p.YH := by
    have : mH * XH0 / p.YH * p.YH = mH * XH0 := by field_simp
    rw [hc0]; linear_combination p.YH * eS0 + this
  -- rectas en la forma solo-heterótrofos: A0 XH + d Xs = c + D Xsin (+ aporte del decaimiento de XA)
  set A0 := mH / p.YH - (1 - p.fP) * p.bH with hA0
  have hA00 : 0 < A0 := by
    have : mH ≤ mH / p.YH := by
      rw [le_div_iff₀ hYH]
      have := mul_le_mul_of_nonneg_left hYH1 hmH0.le
      linarith
    have hb1 : (1 - p.fP) * p.bH ≤ p.bH := by
      have : (1 - p.fP) * p.bH = p.bH - p.fP * p.bH := by ring
      linarith [mul_nonneg hfP hbH.le]
    rw [hA0]; linarith
  have Lc : A0 * XHc + p.d * Xsc = cc + p.D * p.Xsin + (1 - p.fP) * p.bA * XAc := by
    rw [hA0, hcc]; linear_combination (-1 : ℝ) * (eSc + eXc)
  have L0 : A0 * XH0 + p.d * Xs0 = c0 + p.D * p.Xsin := by
    rw [hA0, hc0]; linear_combination (-1 : ℝ) * (eS0 + eX0)
  have hdecay : 0 ≤ (1 - p.fP) * p.bA * XAc := mul_nonneg (mul_nonneg (by linarith) hbA.le) hXA.le
  -- 1. Oc < O0
  have hlt : Oc < O0 := by
    by_contra hcon; push_neg at hcon
    have hS : Sc ≤ S0 := S_antitone hμH hKS hKOH hS0 hO0 hcon gH0 gHc
    have hcle : c0 ≤ cc := by rw [hc0, hcc]; exact mul_le_mul_of_nonneg_left (by linarith) hD.le
    have hXH : XH0 ≤ XHc :=
      XH_mono_le hA00 hd hkh hKX hYH hXH0 hXHc hXs0 hXsc hc00 hcle (by linarith) L0 Lc
        hH0' hHc' hq0 hqc E0 Ec
    have s1 : p.kLa * (p.Osat - Oc) ≤ p.kLa * (p.Osat - O0) :=
      mul_le_mul_of_nonneg_left (by linarith) hkLa.le
    have s2 : aH * XH0 ≤ aH * XHc := by
      have : 0 ≤ aH := by
        rw [haH]; exact mul_nonneg (div_nonneg (by linarith) hYH.le) hmH0.le
      exact mul_le_mul_of_nonneg_left hXH this
    have s3 : 0 < aA * XAc := mul_pos haA0 hXA
    have eOc' : p.kLa * (p.Osat - Oc) = aH * XHc + aA * XAc := by rw [eOc]
    have eO0' : p.kLa * (p.Osat - O0) = aH * XH0 := by rw [eO0]
    linarith
  -- 2. N0 > Nc
  have XAce : den * XAc = p.D * (p.Nin - Nc) - δ * XHc := by
    rw [hden, hδ]; linear_combination (-1 : ℝ) * eNc
  have N0e : 0 = p.D * (p.Nin - N0) - δ * XH0 := by
    rw [hδ]; linear_combination (-1 : ℝ) * eN0
  have hOdiff : 0 < aH * (XHc - XH0) + aA * XAc := by
    have : p.kLa * (O0 - Oc) = aH * (XHc - XH0) + aA * XAc := by
      have eOc' : p.kLa * (p.Osat - Oc) = aH * XHc + aA * XAc := by rw [eOc]
      have eO0' : p.kLa * (p.Osat - O0) = aH * XH0 := by rw [eO0]
      linear_combination eOc' - eO0'
    rw [← this]; exact mul_pos hkLa (by linarith)
  have hNdiff : p.D * (N0 - Nc) = δ * (XHc - XH0) + den * XAc := by
    linear_combination (-1 : ℝ) * XAce + N0e
  have hNpos : 0 < δ * (XHc - XH0) + den * XAc := by
    rcases le_or_gt XH0 XHc with h | h
    · have : 0 ≤ δ * (XHc - XH0) := mul_nonneg hδ0 (by linarith)
      linarith [mul_pos hden0 hXA]
    · -- XHc < XH0: usar Γ ≥ 0
      have hneg : XHc - XH0 < 0 := by linarith
      have k1 : den * aH * (XHc - XH0) ≤ aA * δ * (XHc - XH0) :=
        mul_le_mul_of_nonpos_right hΓ' hneg.le
      have k2 : 0 < den * (aH * (XHc - XH0) + aA * XAc) := mul_pos hden0 hOdiff
      have k3 : aA * (δ * (XHc - XH0) + den * XAc) = aA * δ * (XHc - XH0) + den * (aA * XAc) := by ring
      have k4 : den * (aH * (XHc - XH0) + aA * XAc) = den * aH * (XHc - XH0) + den * (aA * XAc) := by ring
      have k5 : 0 < aA * (δ * (XHc - XH0) + den * XAc) := by linarith
      exact pos_of_mul_pos_right k5 haA0.le
  have hN : Nc < N0 := by
    have : 0 < p.D * (N0 - Nc) := by rw [hNdiff]; exact hNpos
    have := pos_of_mul_pos_right this hD.le
    linarith
  -- 3. los nitrificantes crecen en el estado solo-heterótrofos
  have grow := dmonod_strict hμA hKNH hKOA hNc hOc hN.le hlt.le (Or.inr hlt) gAc
  rcases noinv with h | h
  · linarith
  · linarith

end Sludge
