import Sludge.L24Seed

/-!
# L2.4 b con siembra: tampoco hay histéresis de nitrificación

Mismo modelo que `L24_seed_unique`. Si existe la coexistencia (con `XA > 0`), el estado sin nitrificantes
(solo heterótrofos, con siembra) es invadible por los nitrificantes.
-/

namespace Sludge

/-- Estado solo heterótrofos (XA = 0) con siembra, y el amonio `N0` que deja. -/
def IsH24S (p : P24) (XHin O S Xs XH N0 : ℝ) : Prop :=
  0 < O ∧ 0 < S ∧ S < p.Sin ∧ 0 ≤ Xs ∧ 0 < XH ∧
  p.μH * S * O * XH = (p.KS + S) * (p.KOH + O) * ((p.bH + p.d) * XH - p.D * XHin) ∧
  p.D * (p.Sin - S) - ((p.bH + p.d) * XH - p.D * XHin) / p.YH
    + p.kh * Xs * XH / (p.KX * XH + Xs) = 0 ∧
  p.D * p.Xsin - p.d * Xs + (1 - p.fP) * (p.bH * XH) - p.kh * Xs * XH / (p.KX * XH + Xs) = 0 ∧
  p.D * (p.Nin - N0) - p.iXB * ((p.bH + p.d) * XH - p.D * XHin) + (p.iXB - p.fP * p.iXP) * (p.bH * XH) = 0 ∧
  p.kLa * (p.Osat - O) = (1 - p.YH) / p.YH * ((p.bH + p.d) * XH - p.D * XHin)

theorem L24_seed_no_nitrification_hysteresis {p : P24} (hp : Good24 p) {XHin : ℝ} (hXHin : 0 < XHin)
    {Oc Sc Nc Xsc XHc XAc O0 S0 Xs0 XH0 N0 : ℝ}
    (hc : IsEq24S p XHin Oc Sc Nc Xsc XHc XAc) (hXA : 0 < XAc) (h0 : IsH24S p XHin O0 S0 Xs0 XH0 N0)
    (noinv : N0 ≤ 0 ∨ p.μA * N0 * O0 ≤ (p.bA + p.d) * (p.KNH + N0) * (p.KOA + O0)) : False := by
  obtain ⟨hden, hδ, hA, haA, hG⟩ := good24_pos hp
  obtain ⟨hD, hd, hbH, hbA, hYH, hYH1, hYA, hYA2, hfP, hfP1, hiXB, hiXP, hkh, hKX, hμH, hKS,
    hKOH, hμA, hKNH, hKOA, hkLa, hΓ⟩ := hp
  obtain ⟨hOc, hSc, hScl, hNc, hXsc, hXHc, gHc, gAc, eSc, eXc, eNc, eOc⟩ := hc
  obtain ⟨hO0, hS0, hS0l, hXs0, hXH0, gH0, eS0, eX0, eN0, eO0⟩ := h0
  set mH := p.bH + p.d with hmH
  set mA := p.bA + p.d with hmA
  have hmH0 : 0 < mH := by linarith
  have hmA0 : 0 < mA := by linarith
  -- hidrólisis y forma E
  have hqc : 0 < p.KX * XHc + Xsc := by positivity
  have hq0 : 0 < p.KX * XH0 + Xs0 := by positivity
  obtain ⟨Hc, hHc⟩ : ∃ H, H = p.kh * Xsc * XHc / (p.KX * XHc + Xsc) := ⟨_, rfl⟩
  obtain ⟨H0, hH0⟩ : ∃ H, H = p.kh * Xs0 * XH0 / (p.KX * XH0 + Xs0) := ⟨_, rfl⟩
  rw [← hHc] at eSc eXc
  rw [← hH0] at eS0 eX0
  have hHc' : Hc * (p.KX * XHc + Xsc) = p.kh * Xsc * XHc := by rw [hHc]; field_simp
  have hH0' : H0 * (p.KX * XH0 + Xs0) = p.kh * Xs0 * XH0 := by rw [hH0]; field_simp
  have Ec : Hc * p.YH = mH * XHc - cS p XHin Sc * p.YH := by
    have k1 : (mH * XHc - p.D * XHin) / p.YH * p.YH = mH * XHc - p.D * XHin := by field_simp
    have k2 : p.D * XHin / p.YH * p.YH = p.D * XHin := by field_simp
    simp only [cS]; linear_combination p.YH * eSc + k1 + k2
  have E0 : H0 * p.YH = mH * XH0 - cS p XHin S0 * p.YH := by
    have k1 : (mH * XH0 - p.D * XHin) / p.YH * p.YH = mH * XH0 - p.D * XHin := by field_simp
    have k2 : p.D * XHin / p.YH * p.YH = p.D * XHin := by field_simp
    simp only [cS]; linear_combination p.YH * eS0 + k1 + k2
  -- rectas en forma solo-heterótrofos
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
  have Lc : A0 * XHc + p.d * Xsc = cS p XHin Sc + p.D * p.Xsin + (1 - p.fP) * p.bA * XAc := by
    have k : (mH * XHc - p.D * XHin) / p.YH = mH / p.YH * XHc - p.D * XHin / p.YH := by ring
    rw [hA0]; simp only [cS]; linear_combination -(eSc + eXc) + k
  have L0 : A0 * XH0 + p.d * Xs0 = cS p XHin S0 + p.D * p.Xsin := by
    have k : (mH * XH0 - p.D * XHin) / p.YH = mH / p.YH * XH0 - p.D * XHin / p.YH := by ring
    rw [hA0]; simp only [cS]; linear_combination -(eS0 + eX0) + k
  have hdecay : 0 ≤ (1 - p.fP) * p.bA * XAc := mul_nonneg (mul_nonneg (by linarith) hbA.le) hXA.le
  set aH := (1 - p.YH) / p.YH * mH with haH
  have haH0 : 0 ≤ aH := by rw [haH]; exact mul_nonneg (div_nonneg (by linarith) hYH.le) hmH0.le
  -- 1. Oc < O0
  have hlt : Oc < O0 := by
    by_contra hcon; push_neg at hcon
    have hXH : XH0 ≤ XHc := by
      rcases lt_or_ge S0 Sc with hS | hS
      · exact (seed_XH_mono hμH hKS hKOH hD hXHin hS0 hO0 hXH0 hXHc hS.le hcon (Or.inl hS) gH0 gHc).le
      · have hcle : cS p XHin S0 ≤ cS p XHin Sc := cS_anti hD hS
        exact XH_mono_le hA00 hd hkh hKX hYH hXH0 hXHc hXs0 hXsc (cS_pos hD hYH hXHin hS0l) hcle
          (by linarith) L0 Lc hH0' hHc' hq0 hqc E0 Ec
    have s1 : p.kLa * (p.Osat - Oc) ≤ p.kLa * (p.Osat - O0) := mul_le_mul_of_nonneg_left (by linarith) hkLa.le
    have eOc' : p.kLa * (p.Osat - Oc) = aH * XHc - (1 - p.YH) / p.YH * (p.D * XHin) + aA24 p * XAc := by
      rw [eOc, haH]; simp only [aA24]; ring
    have eO0' : p.kLa * (p.Osat - O0) = aH * XH0 - (1 - p.YH) / p.YH * (p.D * XHin) := by rw [eO0, haH]; ring
    have s2 : aH * XH0 ≤ aH * XHc := mul_le_mul_of_nonneg_left hXH haH0
    have s3 : 0 < aA24 p * XAc := mul_pos haA hXA
    linarith
  -- 2. N0 > Nc
  have XAce : den24 p * XAc = p.D * (p.Nin - Nc) + p.iXB * p.D * XHin - δ24 p * XHc := by
    simp only [den24, δ24]; linear_combination (-1 : ℝ) * eNc
  have N0e : 0 = p.D * (p.Nin - N0) + p.iXB * p.D * XHin - δ24 p * XH0 := by
    simp only [δ24]; linear_combination (-1 : ℝ) * eN0
  have hOdiff : 0 < aH * (XHc - XH0) + aA24 p * XAc := by
    have : p.kLa * (O0 - Oc) = aH * (XHc - XH0) + aA24 p * XAc := by
      have eOc' : p.kLa * (p.Osat - Oc) = aH * XHc - (1 - p.YH) / p.YH * (p.D * XHin) + aA24 p * XAc := by
        rw [eOc, haH]; simp only [aA24]; ring
      have eO0' : p.kLa * (p.Osat - O0) = aH * XH0 - (1 - p.YH) / p.YH * (p.D * XHin) := by rw [eO0, haH]; ring
      linear_combination eOc' - eO0'
    rw [← this]; exact mul_pos hkLa (by linarith)
  have hNdiff : p.D * (N0 - Nc) = δ24 p * (XHc - XH0) + den24 p * XAc := by
    linear_combination (-1 : ℝ) * XAce + N0e
  have hΓ' : aA24 p * δ24 p ≤ den24 p * aH := by
    have := hG; simp only [Γ24] at this; rw [haH]; linarith
  have hNpos : 0 < δ24 p * (XHc - XH0) + den24 p * XAc := by
    rcases le_or_gt XH0 XHc with h | h
    · have : 0 ≤ δ24 p * (XHc - XH0) := mul_nonneg hδ (by linarith)
      linarith [mul_pos hden hXA]
    · have hneg : XHc - XH0 < 0 := by linarith
      have k1 : den24 p * aH * (XHc - XH0) ≤ aA24 p * δ24 p * (XHc - XH0) :=
        mul_le_mul_of_nonpos_right hΓ' hneg.le
      have k2 : 0 < den24 p * (aH * (XHc - XH0) + aA24 p * XAc) := mul_pos hden hOdiff
      have k3 : aA24 p * (δ24 p * (XHc - XH0) + den24 p * XAc)
          = aA24 p * δ24 p * (XHc - XH0) + den24 p * (aA24 p * XAc) := by ring
      have k4 : den24 p * (aH * (XHc - XH0) + aA24 p * XAc)
          = den24 p * aH * (XHc - XH0) + den24 p * (aA24 p * XAc) := by ring
      have k5 : 0 < aA24 p * (δ24 p * (XHc - XH0) + den24 p * XAc) := by linarith
      exact pos_of_mul_pos_right k5 haA.le
  have hN : Nc < N0 := by
    have : 0 < p.D * (N0 - Nc) := by rw [hNdiff]; exact hNpos
    have := pos_of_mul_pos_right this hD.le
    linarith
  -- 3. los nitrificantes crecen en el estado solo heterótrofos
  have grow := dmonod_strict hμA hKNH hKOA hNc hOc hN.le hlt.le (Or.inr hlt) gAc
  rcases noinv with h | h
  · linarith
  · linarith

end Sludge
