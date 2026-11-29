import Mathlib

/-!
# L2.2: ASM1 aerobio reducido con kLa fijo — sin histéresis de nitrificación (γ ≥ 0)

Equilibrios escritos ya reducidos (ver `scripts/fase2_L22_kla.py`, donde se verifica la reducción
con SymPy). `κ = kLa·TRH`, `iY = i_XB·Y_H`, `cH = 1 − Y_H`, `γ = cH − β iY`.

Coexistencia (heterótrofos y nitrificantes) en `(Oc, Sc, Nc)`:
* `μHm Sc Oc = mH (KS + Sc)(KOH + Oc)`,  `μAm Nc Oc = mA (KNH + Nc)(KOA + Oc)`
* `κ (Osat − Oc) = γ (Sin − Sc) + β (Nin − Nc)`
* nitrificantes con biomasa positiva: `(Nin − Nc) − iY (Sin − Sc) > 0`

Solo heterótrofos en `(O0, S0)`, con `N0 = Nin − iY (Sin − S0)`:
* `μHm S0 O0 = mH (KS + S0)(KOH + O0)`,  `κ (Osat − O0) = cH (Sin − S0)`

Teorema: si `γ ≥ 0`, el estado solo-heterótrofos no puede ser no invadible por los nitrificantes
mientras exista la coexistencia. Es decir, no hay biestabilidad "nitrifica / no nitrifica".
-/

namespace Sludge

/-- Monotonía estricta de la cinética doble Monod en forma polinómica. -/
lemma dmonod_strict {μ m K1 K2 x y x' y' : ℝ} (hμ : 0 < μ) (hK1 : 0 < K1) (hK2 : 0 < K2)
    (hx : 0 < x) (hy : 0 < y) (hxx : x ≤ x') (hyy : y ≤ y') (hstrict : x < x' ∨ y < y')
    (h : μ * x * y = m * (K1 + x) * (K2 + y)) :
    m * (K1 + x') * (K2 + y') < μ * x' * y' := by
  have hx' : 0 < x' := by linarith
  have hy' : 0 < y' := by linarith
  have a1 : x * (K1 + x') ≤ x' * (K1 + x) := by nlinarith
  have a2 : y * (K2 + y') ≤ y' * (K2 + y) := by nlinarith
  have hprod : x * (K1 + x') * (y * (K2 + y')) < x' * (K1 + x) * (y' * (K2 + y)) := by
    rcases hstrict with hs | hs
    · have a1s : x * (K1 + x') < x' * (K1 + x) := by nlinarith
      exact mul_lt_mul a1s a2 (by positivity) (by positivity)
    · have a2s : y * (K2 + y') < y' * (K2 + y) := by nlinarith
      exact mul_lt_mul' a1 a2s (by positivity) (by positivity)
  have hP : 0 < (K1 + x) * (K2 + y) := by positivity
  -- μ x y (K1+x')(K2+y') = m (K1+x)(K2+y)(K1+x')(K2+y')
  have key : m * (K1 + x') * (K2 + y') * ((K1 + x) * (K2 + y))
      < μ * x' * y' * ((K1 + x) * (K2 + y)) := by
    have e : m * (K1 + x') * (K2 + y') * ((K1 + x) * (K2 + y))
        = μ * (x * (K1 + x') * (y * (K2 + y'))) := by
      have : μ * (x * (K1 + x') * (y * (K2 + y'))) = (μ * x * y) * ((K1 + x') * (K2 + y')) := by ring
      rw [this, h]; ring
    rw [e]
    have : μ * x' * y' * ((K1 + x) * (K2 + y)) = μ * (x' * (K1 + x) * (y' * (K2 + y))) := by ring
    rw [this]
    exact mul_lt_mul_of_pos_left hprod hμ
  exact lt_of_mul_lt_mul_right key hP.le

/-- Si `O` sube (no estrictamente), el `S` de equilibrio de los heterótrofos no sube. -/
lemma S_antitone {μ m K1 K2 S1 O1 S2 O2 : ℝ} (hμ : 0 < μ) (hK1 : 0 < K1) (hK2 : 0 < K2)
    (hS1 : 0 < S1) (hO1 : 0 < O1) (hO : O1 ≤ O2)
    (h1 : μ * S1 * O1 = m * (K1 + S1) * (K2 + O1)) (h2 : μ * S2 * O2 = m * (K1 + S2) * (K2 + O2)) :
    S2 ≤ S1 := by
  by_contra hc; push_neg at hc
  have := dmonod_strict hμ hK1 hK2 hS1 hO1 hc.le hO (Or.inl hc) h1
  linarith

lemma S_strict_anti {μ m K1 K2 S1 O1 S2 O2 : ℝ} (hμ : 0 < μ) (hK1 : 0 < K1) (hK2 : 0 < K2)
    (hS1 : 0 < S1) (hO1 : 0 < O1) (hO : O1 < O2)
    (h1 : μ * S1 * O1 = m * (K1 + S1) * (K2 + O1)) (h2 : μ * S2 * O2 = m * (K1 + S2) * (K2 + O2)) :
    S2 < S1 := by
  by_contra hc; push_neg at hc
  have := dmonod_strict hμ hK1 hK2 hS1 hO1 hc hO.le (Or.inr hO) h1
  linarith

theorem L22_no_nitrification_hysteresis
    {μHm KS KOH mH μAm KNH KOA mA κ Osat Sin Nin β cH iY γ : ℝ}
    (hμH : 0 < μHm) (hKS : 0 < KS) (hKOH : 0 < KOH) (hμA : 0 < μAm) (hKNH : 0 < KNH)
    (hKOA : 0 < KOA) (hκ : 0 < κ) (hβ : 0 < β) (hcH : 0 < cH)
    (hγdef : γ = cH - β * iY) (hγ : 0 ≤ γ)
    -- coexistencia
    {Oc Sc Nc : ℝ} (hOc : 0 < Oc) (hSc : 0 < Sc) (hNc : 0 < Nc)
    (gH : μHm * Sc * Oc = mH * (KS + Sc) * (KOH + Oc))
    (gA : μAm * Nc * Oc = mA * (KNH + Nc) * (KOA + Oc))
    (bO : κ * (Osat - Oc) = γ * (Sin - Sc) + β * (Nin - Nc))
    (feas : 0 < (Nin - Nc) - iY * (Sin - Sc))
    -- solo heterótrofos
    {O0 S0 : ℝ} (hO0 : 0 < O0) (hS0 : 0 < S0)
    (gH0 : μHm * S0 * O0 = mH * (KS + S0) * (KOH + O0))
    (bO0 : κ * (Osat - O0) = cH * (Sin - S0))
    -- no invadible por nitrificantes
    (noinv : Nin - iY * (Sin - S0) ≤ 0 ∨
      μAm * (Nin - iY * (Sin - S0)) * O0 ≤ mA * (KNH + (Nin - iY * (Sin - S0))) * (KOA + O0)) :
    False := by
  -- 1. Oc < O0
  have hlt : Oc < O0 := by
    by_contra hc; push_neg at hc
    have hS : Sc ≤ S0 := S_antitone hμH hKS hKOH hS0 hO0 hc gH0 gH
    have : κ * (Osat - Oc) ≤ κ * (Osat - O0) := by nlinarith
    rw [bO, bO0, hγdef] at this
    nlinarith
  -- 2. Sc > S0
  have hS : S0 < Sc := S_strict_anti hμH hKS hKOH hSc hOc hlt gH gH0
  -- 3. N0 > Nc, por la identidad κ (O0 − Oc) = −γ (Sc − S0) + β (N0 − Nc)
  set N0 := Nin - iY * (Sin - S0) with hN0
  have ident : κ * (O0 - Oc) = -γ * (Sc - S0) + β * (N0 - Nc) := by
    rw [hN0]; linear_combination bO - bO0 + (Sin - S0) * hγdef
  have hN : Nc < N0 := by
    have h1 : 0 < κ * (O0 - Oc) := mul_pos hκ (by linarith)
    have h2 : -γ * (Sc - S0) ≤ 0 := by nlinarith
    nlinarith
  -- 4. entonces los nitrificantes sí crecen en el estado solo-heterótrofos
  have grow := dmonod_strict hμA hKNH hKOA hNc hOc hN.le hlt.le (Or.inr hlt) gA
  rcases noinv with h | h
  · linarith
  · linarith

/-- Con `γ ≥ 0` hay a lo más un equilibrio de coexistencia (para cualquier TRH, TRS, kLa, carga). -/
theorem L22_unique_coexistence
    {μHm KS KOH mH μAm KNH KOA mA κ Osat Sin Nin β γ : ℝ}
    (hμH : 0 < μHm) (hKS : 0 < KS) (hKOH : 0 < KOH) (hμA : 0 < μAm) (hKNH : 0 < KNH)
    (hKOA : 0 < KOA) (hκ : 0 < κ) (hβ : 0 < β) (hγ : 0 ≤ γ)
    {O1 S1 N1 O2 S2 N2 : ℝ} (hO1 : 0 < O1) (hS1 : 0 < S1) (hN1 : 0 < N1)
    (hO2 : 0 < O2) (hS2 : 0 < S2) (hN2 : 0 < N2)
    (gH1 : μHm * S1 * O1 = mH * (KS + S1) * (KOH + O1))
    (gA1 : μAm * N1 * O1 = mA * (KNH + N1) * (KOA + O1))
    (bO1 : κ * (Osat - O1) = γ * (Sin - S1) + β * (Nin - N1))
    (gH2 : μHm * S2 * O2 = mH * (KS + S2) * (KOH + O2))
    (gA2 : μAm * N2 * O2 = mA * (KNH + N2) * (KOA + O2))
    (bO2 : κ * (Osat - O2) = γ * (Sin - S2) + β * (Nin - N2)) :
    O1 = O2 ∧ S1 = S2 ∧ N1 = N2 := by
  have aux : ∀ {Oa Sa Na Ob Sb Nb : ℝ}, 0 < Oa → 0 < Sa → 0 < Na → Oa < Ob →
      μHm * Sa * Oa = mH * (KS + Sa) * (KOH + Oa) → μAm * Na * Oa = mA * (KNH + Na) * (KOA + Oa) →
      κ * (Osat - Oa) = γ * (Sin - Sa) + β * (Nin - Na) →
      μHm * Sb * Ob = mH * (KS + Sb) * (KOH + Ob) → μAm * Nb * Ob = mA * (KNH + Nb) * (KOA + Ob) →
      κ * (Osat - Ob) = γ * (Sin - Sb) + β * (Nin - Nb) → False := by
    intro Oa Sa Na Ob Sb Nb hOa hSa hNa hlt ga1 ga2 ba gb1 gb2 bb
    have hS := S_strict_anti hμH hKS hKOH hSa hOa hlt ga1 gb1
    have hN := S_strict_anti hμA hKNH hKOA hNa hOa hlt ga2 gb2
    have : κ * (Ob - Oa) = γ * (Sb - Sa) + β * (Nb - Na) := by linarith
    have h1 : 0 < κ * (Ob - Oa) := mul_pos hκ (by linarith)
    nlinarith
  have hO : O1 = O2 := by
    rcases lt_trichotomy O1 O2 with h | h | h
    · exact (aux hO1 hS1 hN1 h gH1 gA1 bO1 gH2 gA2 bO2).elim
    · exact h
    · exact (aux hO2 hS2 hN2 h gH2 gA2 bO2 gH1 gA1 bO1).elim
  subst hO
  have e1 := S_antitone hμH hKS hKOH hS1 hO1 le_rfl gH1 gH2
  have e2 := S_antitone hμH hKS hKOH hS2 hO1 le_rfl gH2 gH1
  have e3 := S_antitone hμA hKNH hKOA hN1 hO1 le_rfl gA1 gA2
  have e4 := S_antitone hμA hKNH hKOA hN2 hO1 le_rfl gA2 gA1
  exact ⟨rfl, by linarith, by linarith⟩

end Sludge
