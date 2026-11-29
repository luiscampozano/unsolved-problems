import Sludge.L13Unique

/-!
# L2.1: ASM1 aerobio con OD fijo — heterótrofos, nitrificantes y nitrógeno: coexistencia única

Modelo (OD fijo; los factores de oxígeno se absorben en `μH`, `μA`, `kh`; amonificación instantánea,
es decir el N orgánico liberado por el decaimiento pasa directo a S_NH):

* `μH S/(KS+S) = mH := bH + d`,  `μA N/(KNH+N) = mA := bA + d`   (crecimiento = pérdidas)
* (S)   `D (Sin − S) − mH XH / YH + H = 0`
* (Xs)  `D Xsin − d Xs + (1 − fP)(bH XH + bA XA) − H = 0`
* (NH)  `D (Nin − N) − iXB mH XH − (iXB + 1/YA) mA XA + e (bH XH + bA XA) = 0`,  `e = iXB − fP iXP`
* `H = kh Xs XH / (KX XH + Xs)` (hidrólisis)

Novedad respecto de L1.3: el decaimiento de los nitrificantes alimenta a los heterótrofos (vía X_S),
y los heterótrofos le quitan N a los nitrificantes. Aun así, si `μH(S_in) > bH + d`, el equilibrio de
coexistencia (XH > 0, XA > 0) es único.
-/

namespace Sludge

lemma rate_gt {μ m K x : ℝ} (hm : 0 < m) (hK : 0 < K) (hx : 0 ≤ x)
    (h : μ * x = m * (K + x)) : m < μ := by
  by_contra hc; push_neg at hc
  have h1 : (μ - m) * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hx
  have h2 : 0 < m * K := mul_pos hm hK
  nlinarith

lemma eq_of_rate {μ m K x y : ℝ} (hlt : m < μ)
    (h1 : μ * x = m * (K + x)) (h2 : μ * y = m * (K + y)) : x = y := by
  have : (μ - m) * (x - y) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h <;> linarith

lemma lt_of_rate {μ m K x y : ℝ} (hlt : m < μ)
    (h1 : μ * x = m * (K + x)) (h2 : m * (K + y) < μ * y) : x < y := by
  have : 0 < (μ - m) * (y - x) := by linarith
  by_contra hc; push_neg at hc
  have : (μ - m) * (y - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  linarith

theorem L21_unique
    {D d bH bA YH YA fP iXB iXP kh KX μH KS μA KNH Sin Xsin Nin : ℝ}
    (hD : 0 < D) (hd : 0 < d) (hbH : 0 < bH) (hbA : 0 < bA) (hYH : 0 < YH) (hYH1 : YH ≤ 1)
    (hYA : 0 < YA) (hfP : 0 ≤ fP) (hfP1 : fP ≤ 1) (hiXB : 0 ≤ iXB) (hiXP : 0 ≤ iXP)
    (hkh : 0 < kh) (hKX : 0 < KX) (hKS : 0 < KS) (hKNH : 0 < KNH)
    (hSin : (bH + d) * (KS + Sin) < μH * Sin)
    {S₁ Xs₁ XH₁ N₁ XA₁ S₂ Xs₂ XH₂ N₂ XA₂ : ℝ}
    (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hXs₁ : 0 ≤ Xs₁) (hXs₂ : 0 ≤ Xs₂) (hXH₁ : 0 < XH₁) (hXH₂ : 0 < XH₂)
    (gH₁ : μH * S₁ = (bH + d) * (KS + S₁)) (gH₂ : μH * S₂ = (bH + d) * (KS + S₂))
    (gA₁ : μA * N₁ = (bA + d) * (KNH + N₁)) (gA₂ : μA * N₂ = (bA + d) * (KNH + N₂))
    (eS₁ : D * (Sin - S₁) - (bH + d) * XH₁ / YH + kh * Xs₁ * XH₁ / (KX * XH₁ + Xs₁) = 0)
    (eS₂ : D * (Sin - S₂) - (bH + d) * XH₂ / YH + kh * Xs₂ * XH₂ / (KX * XH₂ + Xs₂) = 0)
    (eX₁ : D * Xsin - d * Xs₁ + (1 - fP) * (bH * XH₁ + bA * XA₁)
            - kh * Xs₁ * XH₁ / (KX * XH₁ + Xs₁) = 0)
    (eX₂ : D * Xsin - d * Xs₂ + (1 - fP) * (bH * XH₂ + bA * XA₂)
            - kh * Xs₂ * XH₂ / (KX * XH₂ + Xs₂) = 0)
    (eN₁ : D * (Nin - N₁) - iXB * (bH + d) * XH₁ - (iXB + 1 / YA) * (bA + d) * XA₁
            + (iXB - fP * iXP) * (bH * XH₁ + bA * XA₁) = 0)
    (eN₂ : D * (Nin - N₂) - iXB * (bH + d) * XH₂ - (iXB + 1 / YA) * (bA + d) * XA₂
            + (iXB - fP * iXP) * (bH * XH₂ + bA * XA₂) = 0) :
    S₁ = S₂ ∧ N₁ = N₂ ∧ XH₁ = XH₂ ∧ Xs₁ = Xs₂ ∧ XA₁ = XA₂ := by
  set mH := bH + d with hmH
  set mA := bA + d with hmA
  have hmH0 : 0 < mH := by linarith
  have hmA0 : 0 < mA := by linarith
  -- S fijado por el crecimiento heterótrofo
  have hμH : mH < μH := rate_gt hmH0 hKS hS₁ gH₁
  have hS : S₁ = S₂ := eq_of_rate hμH gH₁ gH₂
  -- N fijado por el crecimiento nitrificante
  have hμA : mA < μA := rate_gt hmA0 hKNH hN₁.le gA₁
  have hN : N₁ = N₂ := eq_of_rate hμA gA₁ gA₂
  subst hS; subst hN
  have hgap : S₁ < Sin := lt_of_rate hμH gH₁ hSin
  obtain ⟨c, hc⟩ : ∃ c, c = D * (Sin - S₁) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact mul_pos hD (by linarith)
  -- denominadores y forma de la hidrólisis
  have hq1 : 0 < KX * XH₁ + Xs₁ := by positivity
  have hq2 : 0 < KX * XH₂ + Xs₂ := by positivity
  obtain ⟨H₁, hH₁⟩ : ∃ H, H = kh * Xs₁ * XH₁ / (KX * XH₁ + Xs₁) := ⟨_, rfl⟩
  obtain ⟨H₂, hH₂⟩ : ∃ H, H = kh * Xs₂ * XH₂ / (KX * XH₂ + Xs₂) := ⟨_, rfl⟩
  rw [← hH₁] at eS₁ eX₁
  rw [← hH₂] at eS₂ eX₂
  have hH₁' : H₁ * (KX * XH₁ + Xs₁) = kh * Xs₁ * XH₁ := by rw [hH₁]; field_simp
  have hH₂' : H₂ * (KX * XH₂ + Xs₂) = kh * Xs₂ * XH₂ := by rw [hH₂]; field_simp
  have E1 : H₁ * YH = mH * XH₁ - c * YH := by
    have : mH * XH₁ / YH * YH = mH * XH₁ := by field_simp
    rw [hc]; linear_combination YH * eS₁ + this
  have E2 : H₂ * YH = mH * XH₂ - c * YH := by
    have : mH * XH₂ / YH * YH = mH * XH₂ := by field_simp
    rw [hc]; linear_combination YH * eS₂ + this
  -- eliminar XA con el balance de N
  set e := iXB - fP * iXP with he
  set den := (iXB + 1 / YA) * mA - e * bA with hden
  set δ := iXB * mH - e * bH with hδ
  have he_le : e ≤ iXB := by rw [he]; linarith [mul_nonneg hfP hiXP]
  have hinvYA : 0 < 1 / YA := by positivity
  have hden0 : 0 < den := by
    rw [hden]
    have h1 : e * bA ≤ iXB * bA := mul_le_mul_of_nonneg_right he_le hbA.le
    have h2 : iXB * bA ≤ iXB * mA := mul_le_mul_of_nonneg_left (by linarith) hiXB
    have h3 : 0 < 1 / YA * mA := mul_pos hinvYA hmA0
    have : (iXB + 1 / YA) * mA = iXB * mA + 1 / YA * mA := by ring
    linarith
  have hδ0 : 0 ≤ δ := by
    rw [hδ]
    have h1 : e * bH ≤ iXB * bH := mul_le_mul_of_nonneg_right he_le hbH.le
    have h2 : iXB * bH ≤ iXB * mH := mul_le_mul_of_nonneg_left (by linarith) hiXB
    linarith
  have XA₁e : den * XA₁ = D * (Nin - N₁) - δ * XH₁ := by
    rw [hden, hδ]; linear_combination (-1 : ℝ) * eN₁
  have XA₂e : den * XA₂ = D * (Nin - N₁) - δ * XH₂ := by
    rw [hden, hδ]; linear_combination (-1 : ℝ) * eN₂
  -- la recta A' XH + dd Xs = K, igual para las dos soluciones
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
    have h2 : 0 ≤ (1 - fP) * bA * δ :=
      mul_nonneg (mul_nonneg (by linarith) hbA.le) hδ0
    rw [hA']; linarith [mul_pos hden0 h1]
  have hdd : 0 < den * d := mul_pos hden0 hd
  have hL : A' * XH₁ + den * d * Xs₁ = A' * XH₂ + den * d * Xs₂ := by
    rw [hA']
    linear_combination -den * (eS₁ + eX₁) + den * (eS₂ + eX₂) + (1 - fP) * bA * (XA₁e - XA₂e)
  have hXH : XH₁ = XH₂ := by
    rcases lt_trichotomy XH₁ XH₂ with h | h | h
    · exact (key_contra hA'0 hdd hkh hKX hYH hc0 hXH₁ hXs₁ hXs₂ h hL hH₁' hH₂' hq1 hq2 E1 E2).elim
    · exact h
    · exact (key_contra hA'0 hdd hkh hKX hYH hc0 hXH₂ hXs₂ hXs₁ h hL.symm hH₂' hH₁' hq2 hq1 E2 E1).elim
  subst hXH
  have hXs : Xs₁ = Xs₂ := by
    have : den * d * (Xs₁ - Xs₂) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hXA : XA₁ = XA₂ := by
    have : den * (XA₁ - XA₂) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  exact ⟨rfl, rfl, rfl, hXs, hXA⟩

end Sludge
