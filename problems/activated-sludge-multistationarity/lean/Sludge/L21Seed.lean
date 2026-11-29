import Sludge.L13Seed

/-!
# L2.1 con siembra: OD fijo, heterótrofos + nitrificantes + N, con X_H,in > 0

Igual que `L21_unique`, pero la ecuación de X_H es `D·XHin + (μH s(S) − bH − d)·XH = 0`. Entonces S ya no
queda fijado; lo que se usa es que `μ XH = mH XH − D·XHin`. Si `XHin > 0` y `μH(S_in) ≥ bH + d`, la
coexistencia es única.
-/

namespace Sludge

/-- (mH − μ(S)) decrece con S (forma polinómica). -/
lemma seed_dec {μH mH KS Sa Sb : ℝ} (hμ : 0 < μH) (hKS : 0 < KS) (hlt : Sa < Sb) :
    (mH * (KS + Sb) - μH * Sb) * (KS + Sa) < (mH * (KS + Sa) - μH * Sa) * (KS + Sb) := by
  have e : (mH * (KS + Sb) - μH * Sb) * (KS + Sa) - (mH * (KS + Sa) - μH * Sa) * (KS + Sb)
      = μH * KS * (Sa - Sb) := by ring
  have : μH * KS * (Sa - Sb) < 0 := mul_neg_of_pos_of_neg (mul_pos hμ hKS) (by linarith)
  linarith

/-- Con siembra, en el equilibrio μ(S) < mH, y si μ(S_in) ≥ mH entonces S < S_in. -/
lemma seed_growth {μH mH KS D XHin Sin S X : ℝ} (hμ : 0 < μH) (hKS : 0 < KS) (hD : 0 < D)
    (hXHin : 0 < XHin) (hS : 0 ≤ S) (hX : 0 < X) (hSin : mH * (KS + Sin) ≤ μH * Sin) (hSin0 : 0 ≤ Sin)
    (g : μH * S * X = (KS + S) * (mH * X - D * XHin)) :
    μH * S < mH * (KS + S) ∧ S < Sin := by
  have q : 0 < KS + S := by linarith
  have h1 : μH * S < mH * (KS + S) := by
    have e : (mH * (KS + S) - μH * S) * X = (KS + S) * (D * XHin) := by linear_combination -g
    have hp : 0 < (KS + S) * (D * XHin) := by positivity
    by_contra hc; push_neg at hc
    have : (mH * (KS + S) - μH * S) * X ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hX.le
    linarith
  refine ⟨h1, ?_⟩
  by_contra hc; push_neg at hc
  -- μH S (KS+Sin) − μH Sin (KS+S) = μH KS (S − Sin) ≥ 0
  have e1 : μH * S * (KS + Sin) - μH * Sin * (KS + S) = μH * KS * (S - Sin) := by ring
  have e2 : 0 ≤ μH * KS * (S - Sin) := mul_nonneg (mul_pos hμ hKS).le (by linarith)
  have qSin : 0 < KS + Sin := by linarith
  -- mH (KS+Sin)(KS+S) ≤ μH Sin (KS+S) ≤ μH S (KS+Sin) < mH (KS+S)(KS+Sin)
  have a : mH * (KS + Sin) * (KS + S) ≤ μH * Sin * (KS + S) := mul_le_mul_of_nonneg_right hSin q.le
  have b : μH * S * (KS + Sin) < mH * (KS + S) * (KS + Sin) := mul_lt_mul_of_pos_right h1 qSin
  nlinarith

theorem L21_seed_unique
    {D d bH bA YH YA fP iXB iXP kh KX μH KS μA KNH Sin Xsin Nin XHin : ℝ}
    (hD : 0 < D) (hd : 0 < d) (hbH : 0 < bH) (hbA : 0 < bA) (hYH : 0 < YH) (hYH1 : YH ≤ 1)
    (hYA : 0 < YA) (hfP : 0 ≤ fP) (hfP1 : fP ≤ 1) (hiXB : 0 ≤ iXB) (hiXP : 0 ≤ iXP)
    (hkh : 0 < kh) (hKX : 0 < KX) (hKS : 0 < KS) (hKNH : 0 < KNH) (hμH : 0 < μH)
    (hXHin : 0 < XHin) (hSin : (bH + d) * (KS + Sin) ≤ μH * Sin) (hSin0 : 0 ≤ Sin)
    {S₁ Xs₁ XH₁ N₁ XA₁ S₂ Xs₂ XH₂ N₂ XA₂ : ℝ}
    (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hXs₁ : 0 ≤ Xs₁) (hXs₂ : 0 ≤ Xs₂) (hXH₁ : 0 < XH₁) (hXH₂ : 0 < XH₂)
    -- crecimiento heterótrofo con siembra, en forma polinómica: μH S XH = (KS + S)(mH XH − D XHin)
    (gH₁ : μH * S₁ * XH₁ = (KS + S₁) * ((bH + d) * XH₁ - D * XHin))
    (gH₂ : μH * S₂ * XH₂ = (KS + S₂) * ((bH + d) * XH₂ - D * XHin))
    (gA₁ : μA * N₁ = (bA + d) * (KNH + N₁)) (gA₂ : μA * N₂ = (bA + d) * (KNH + N₂))
    -- balances; `G = μ XH` es la tasa de crecimiento heterótrofo (= mH XH − D XHin)
    (eS₁ : D * (Sin - S₁) - ((bH + d) * XH₁ - D * XHin) / YH + kh * Xs₁ * XH₁ / (KX * XH₁ + Xs₁) = 0)
    (eS₂ : D * (Sin - S₂) - ((bH + d) * XH₂ - D * XHin) / YH + kh * Xs₂ * XH₂ / (KX * XH₂ + Xs₂) = 0)
    (eX₁ : D * Xsin - d * Xs₁ + (1 - fP) * (bH * XH₁ + bA * XA₁) - kh * Xs₁ * XH₁ / (KX * XH₁ + Xs₁) = 0)
    (eX₂ : D * Xsin - d * Xs₂ + (1 - fP) * (bH * XH₂ + bA * XA₂) - kh * Xs₂ * XH₂ / (KX * XH₂ + Xs₂) = 0)
    (eN₁ : D * (Nin - N₁) - iXB * ((bH + d) * XH₁ - D * XHin) - (iXB + 1 / YA) * (bA + d) * XA₁
            + (iXB - fP * iXP) * (bH * XH₁ + bA * XA₁) = 0)
    (eN₂ : D * (Nin - N₂) - iXB * ((bH + d) * XH₂ - D * XHin) - (iXB + 1 / YA) * (bA + d) * XA₂
            + (iXB - fP * iXP) * (bH * XH₂ + bA * XA₂) = 0) :
    S₁ = S₂ ∧ N₁ = N₂ ∧ XH₁ = XH₂ ∧ Xs₁ = Xs₂ ∧ XA₁ = XA₂ := by
  set mH := bH + d with hmH
  set mA := bA + d with hmA
  have hmH0 : 0 < mH := by linarith
  have hmA0 : 0 < mA := by linarith
  -- N fijado por los nitrificantes
  have hμA : mA < μA := rate_gt hmA0 hKNH hN₁.le gA₁
  have hN : N₁ = N₂ := eq_of_rate hμA gA₁ gA₂
  subst hN
  -- desde el crecimiento con siembra: μ(S) < mH, luego S < Sin; y XH·(mH − μ(S)) = D XHin
  have growth : ∀ {S X : ℝ}, 0 ≤ S → 0 < X → μH * S * X = (KS + S) * (mH * X - D * XHin) →
      μH * S < mH * (KS + S) ∧ S < Sin := fun hS hX g => seed_growth hμH hKS hD hXHin hS hX hSin hSin0 g
  obtain ⟨hlt₁, hSl₁⟩ := growth hS₁ hXH₁ gH₁
  obtain ⟨hlt₂, hSl₂⟩ := growth hS₂ hXH₂ gH₂
  -- hidrólisis
  have hq1 : 0 < KX * XH₁ + Xs₁ := by positivity
  have hq2 : 0 < KX * XH₂ + Xs₂ := by positivity
  obtain ⟨H₁, hH₁⟩ : ∃ H, H = kh * Xs₁ * XH₁ / (KX * XH₁ + Xs₁) := ⟨_, rfl⟩
  obtain ⟨H₂, hH₂⟩ : ∃ H, H = kh * Xs₂ * XH₂ / (KX * XH₂ + Xs₂) := ⟨_, rfl⟩
  rw [← hH₁] at eS₁ eX₁
  rw [← hH₂] at eS₂ eX₂
  have hH₁' : H₁ * (KX * XH₁ + Xs₁) = kh * Xs₁ * XH₁ := by rw [hH₁]; field_simp
  have hH₂' : H₂ * (KX * XH₂ + Xs₂) = kh * Xs₂ * XH₂ := by rw [hH₂]; field_simp
  -- c′ = D(Sin − S) + D XHin / YH
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = D * (Sin - S₁) + D * XHin / YH := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, c = D * (Sin - S₂) + D * XHin / YH := ⟨_, rfl⟩
  have hcpos : ∀ {S : ℝ}, S < Sin → 0 < D * (Sin - S) + D * XHin / YH := by
    intro S hS
    have : 0 < D * (Sin - S) := mul_pos hD (by linarith)
    have : 0 < D * XHin / YH := by positivity
    linarith
  have E1 : H₁ * YH = mH * XH₁ - c₁ * YH := by
    have k1 : (mH * XH₁ - D * XHin) / YH * YH = mH * XH₁ - D * XHin := by field_simp
    have k2 : D * XHin / YH * YH = D * XHin := by field_simp
    rw [hc₁]; linear_combination YH * eS₁ + k1 + k2
  have E2 : H₂ * YH = mH * XH₂ - c₂ * YH := by
    have k1 : (mH * XH₂ - D * XHin) / YH * YH = mH * XH₂ - D * XHin := by field_simp
    have k2 : D * XHin / YH * YH = D * XHin := by field_simp
    rw [hc₂]; linear_combination YH * eS₂ + k1 + k2
  -- eliminar XA
  set e := iXB - fP * iXP with he
  set den := (iXB + 1 / YA) * mA - e * bA with hden
  set δ := iXB * mH - e * bH with hδ
  have he_le : e ≤ iXB := by rw [he]; linarith [mul_nonneg hfP hiXP]
  have hden0 : 0 < den := by
    rw [hden]
    have h1 : e * bA ≤ iXB * bA := mul_le_mul_of_nonneg_right he_le hbA.le
    have h2 : iXB * bA ≤ iXB * mA := mul_le_mul_of_nonneg_left (by linarith) hiXB
    have h3 : 0 < 1 / YA * mA := mul_pos (by positivity) hmA0
    have : (iXB + 1 / YA) * mA = iXB * mA + 1 / YA * mA := by ring
    linarith
  have hδ0 : 0 ≤ δ := by
    rw [hδ]
    have h1 : e * bH ≤ iXB * bH := mul_le_mul_of_nonneg_right he_le hbH.le
    have h2 : iXB * bH ≤ iXB * mH := mul_le_mul_of_nonneg_left (by linarith) hiXB
    linarith
  have XA₁e : den * XA₁ = D * (Nin - N₁) + iXB * D * XHin - δ * XH₁ := by
    rw [hden, hδ]; linear_combination (-1 : ℝ) * eN₁
  have XA₂e : den * XA₂ = D * (Nin - N₁) + iXB * D * XHin - δ * XH₂ := by
    rw [hden, hδ]; linear_combination (-1 : ℝ) * eN₂
  set A' := den * (mH / YH - (1 - fP) * bH) + (1 - fP) * bA * δ with hA'
  have hA'0 : 0 < A' := by
    have : mH ≤ mH / YH := by
      rw [le_div_iff₀ hYH]
      have := mul_le_mul_of_nonneg_left hYH1 hmH0.le
      linarith
    have hb1 : (1 - fP) * bH ≤ bH := by
      have : (1 - fP) * bH = bH - fP * bH := by ring
      linarith [mul_nonneg hfP hbH.le]
    have h1 : 0 < mH / YH - (1 - fP) * bH := by linarith
    have h2 : 0 ≤ (1 - fP) * bA * δ := mul_nonneg (mul_nonneg (by linarith) hbA.le) hδ0
    rw [hA']; linarith [mul_pos hden0 h1]
  have hdd : 0 < den * d := mul_pos hden0 hd
  have L1 : A' * XH₁ + den * d * Xs₁ = den * (c₁ + D * Xsin) + (1 - fP) * bA * (D * (Nin - N₁) + iXB * D * XHin) := by
    have k : (mH * XH₁ - D * XHin) / YH = mH / YH * XH₁ - D * XHin / YH := by ring
    rw [hA', hc₁]; linear_combination -den * (eS₁ + eX₁) + (1 - fP) * bA * XA₁e + den * k
  have L2 : A' * XH₂ + den * d * Xs₂ = den * (c₂ + D * Xsin) + (1 - fP) * bA * (D * (Nin - N₁) + iXB * D * XHin) := by
    have k : (mH * XH₂ - D * XHin) / YH = mH / YH * XH₂ - D * XHin / YH := by ring
    rw [hA', hc₂]; linear_combination -den * (eS₂ + eX₂) + (1 - fP) * bA * XA₂e + den * k
  -- S₁ < S₂ ⇒ XH₁ < XH₂ (crecimiento con siembra) pero c′₁ > c′₂ ⇒ XH₂ < XH₁ (estática comparativa)
  have key : ∀ {Sa Xsa XHa Ha ca Sb Xsb XHb Hb cb : ℝ}, 0 ≤ Sa → Sa < Sb → 0 < XHa → 0 < XHb →
      0 ≤ Xsa → 0 ≤ Xsb → Sb < Sin →
      μH * Sa * XHa = (KS + Sa) * (mH * XHa - D * XHin) → μH * Sb * XHb = (KS + Sb) * (mH * XHb - D * XHin) →
      μH * Sb < mH * (KS + Sb) →
      ca = D * (Sin - Sa) + D * XHin / YH → cb = D * (Sin - Sb) + D * XHin / YH →
      Ha * (KX * XHa + Xsa) = kh * Xsa * XHa → Hb * (KX * XHb + Xsb) = kh * Xsb * XHb →
      Ha * YH = mH * XHa - ca * YH → Hb * YH = mH * XHb - cb * YH →
      A' * XHa + den * d * Xsa = den * (ca + D * Xsin) + (1 - fP) * bA * (D * (Nin - N₁) + iXB * D * XHin) →
      A' * XHb + den * d * Xsb = den * (cb + D * Xsin) + (1 - fP) * bA * (D * (Nin - N₁) + iXB * D * XHin) →
      False := by
    intro Sa Xsa XHa Ha ca Sb Xsb XHb Hb cb hSa hlt hXa hXb hXsa hXsb hSb ga gb hgb hca hcb Hca Hcb Ea Eb La Lb
    -- (i) XHa < XHb: XH (mH(KS+S) − μH S) = (KS+S) D XHin, y la fracción crece con S
    have hXlt : XHa < XHb := by
      have qa : 0 < KS + Sa := by linarith
      have qb : 0 < KS + Sb := by linarith
      have ea : XHa * (mH * (KS + Sa) - μH * Sa) = (KS + Sa) * (D * XHin) := by linear_combination -ga
      have eb : XHb * (mH * (KS + Sb) - μH * Sb) = (KS + Sb) * (D * XHin) := by linear_combination -gb
      -- (mH − μ(S)) decrece con S: (mH(KS+Sb) − μH Sb)(KS+Sa) < (mH(KS+Sa) − μH Sa)(KS+Sb)
      have dec : (mH * (KS + Sb) - μH * Sb) * (KS + Sa) < (mH * (KS + Sa) - μH * Sa) * (KS + Sb) :=
        seed_dec hμH hKS hlt
      have pb : 0 < mH * (KS + Sb) - μH * Sb := by linarith
      by_contra hc; push_neg at hc
      have hDX : 0 < D * XHin := mul_pos hD hXHin
      have : XHb * (mH * (KS + Sb) - μH * Sb) * (KS + Sa) < XHa * (mH * (KS + Sa) - μH * Sa) * (KS + Sb) := by
        calc XHb * (mH * (KS + Sb) - μH * Sb) * (KS + Sa) = XHb * ((mH * (KS + Sb) - μH * Sb) * (KS + Sa)) := by ring
          _ ≤ XHa * ((mH * (KS + Sb) - μH * Sb) * (KS + Sa)) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
          _ < XHa * ((mH * (KS + Sa) - μH * Sa) * (KS + Sb)) := mul_lt_mul_of_pos_left dec hXa
          _ = XHa * (mH * (KS + Sa) - μH * Sa) * (KS + Sb) := by ring
      rw [ea, eb] at this
      have : (KS + Sb) * (D * XHin) * (KS + Sa) < (KS + Sa) * (D * XHin) * (KS + Sb) := this
      linarith
    -- (ii) estática comparativa
    have hcbpos : 0 < cb := by rw [hcb]; exact hcpos hSb
    have hclt : cb < ca := by
      rw [hca, hcb]; have : D * (Sin - Sb) < D * (Sin - Sa) := mul_lt_mul_of_pos_left (by linarith) hD
      linarith
    have hcapos : 0 < ca := by linarith
    have hK : den * (cb + D * Xsin) + (1 - fP) * bA * (D * (Nin - N₁) + iXB * D * XHin)
        ≤ den * (ca + D * Xsin) + (1 - fP) * bA * (D * (Nin - N₁) + iXB * D * XHin) := by
      have : den * (cb + D * Xsin) ≤ den * (ca + D * Xsin) := mul_le_mul_of_nonneg_left (by linarith) hden0.le
      linarith
    have := XH_mono hA'0 hdd hkh hKX hYH hXb hXa hXsb hXsa hcapos hclt hK Lb La Hcb Hca
      (by positivity) (by positivity) Eb Ea
    linarith
  have hS : S₁ = S₂ := by
    rcases lt_trichotomy S₁ S₂ with h | h | h
    · exact (key hS₁ h hXH₁ hXH₂ hXs₁ hXs₂ hSl₂ gH₁ gH₂ hlt₂ hc₁ hc₂ hH₁' hH₂' E1 E2 L1 L2).elim
    · exact h
    · exact (key hS₂ h hXH₂ hXH₁ hXs₂ hXs₁ hSl₁ gH₂ gH₁ hlt₁ hc₂ hc₁ hH₂' hH₁' E2 E1 L2 L1).elim
  subst hS
  have hX : XH₁ = XH₂ := by
    have q : 0 < KS + S₁ := by linarith
    have a : XH₁ * (mH * (KS + S₁) - μH * S₁) = (KS + S₁) * (D * XHin) := by linear_combination -gH₁
    have b : XH₂ * (mH * (KS + S₁) - μH * S₁) = (KS + S₁) * (D * XHin) := by linear_combination -gH₂
    have g : 0 < mH * (KS + S₁) - μH * S₁ := by linarith
    have : (XH₁ - XH₂) * (mH * (KS + S₁) - μH * S₁) = 0 := by linear_combination a - b
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  subst hX
  have hXs : Xs₁ = Xs₂ := by
    have hc12 : c₁ = c₂ := by rw [hc₁, hc₂]
    have : den * d * (Xs₁ - Xs₂) = 0 := by rw [hc12] at L1; linear_combination L1 - L2
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hXA : XA₁ = XA₂ := by
    have : den * (XA₁ - XA₂) = 0 := by linear_combination XA₁e - XA₂e
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  exact ⟨rfl, rfl, rfl, hXs, hXA⟩

end Sludge
