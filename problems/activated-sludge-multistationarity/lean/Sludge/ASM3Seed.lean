import Sludge.ASM3

/-!
# ASM3 con siembra (X_H,in > 0), OD fijo: el equilibrio es único

Con siembra la ecuación de X_H es `D·XHin + G − (bH + d)·XH = 0`, con `G = μH Xsto XH/(KSTO XH + Xsto)`.
Llamando `P = G/XH = m − D·XHin/XH`, si `XH₁ < XH₂`:
* `P₁ < P₂` ⇒ la razón `Xsto/XH` crece ⇒ `κ = kSTO s(S)` crece (balance de X_STO) ⇒ `S₁ < S₂`;
* la recta `κ XH + d Xs = D(Sin − S + Xsin)` ⇒ `Xs₂ < Xs₁` ⇒ la hidrólisis por biomasa `h` baja;
* la ecuación de S, `h = κ − D(Sin − S)/XH`, exige que `h` suba. Contradicción.
Se supone `S < Sin` en los equilibrios (el tanque no tiene más S_S que el afluente).
-/

namespace Sludge

def IsEq3S (p : P3) (XHin S Xs Xsto XH : ℝ) : Prop :=
  0 ≤ S ∧ S < p.Sin ∧ 0 ≤ Xs ∧ 0 ≤ Xsto ∧ 0 < XH ∧
  p.D * (p.Sin - S) + p.kH * Xs * XH / (p.KX * XH + Xs) - p.kSTO * (S / (p.KS + S)) * XH = 0 ∧
  p.D * p.Xsin - p.d * Xs - p.kH * Xs * XH / (p.KX * XH + Xs) = 0 ∧
  p.YSTO * p.kSTO * (S / (p.KS + S)) * XH
    - p.μH * (Xsto * XH / (p.KSTO * XH + Xsto)) / p.YH - (p.bSTO + p.d) * Xsto = 0 ∧
  p.D * XHin + p.μH * (Xsto * XH / (p.KSTO * XH + Xsto)) - (p.bH + p.d) * XH = 0

/-- Hechos por equilibrio: `S > 0`, `Xsto > 0`, y las identidades por unidad de biomasa. -/
lemma eq3S_facts {p : P3} (hD : 0 < p.D) (hd : 0 < p.d) (hkH : 0 < p.kH) (hKX : 0 < p.KX)
    (hkSTO : 0 < p.kSTO) (hKS : 0 < p.KS) (hKSTO : 0 < p.KSTO) (hμH : 0 < p.μH) (hbSTO : 0 ≤ p.bSTO)
    (hYSTO : 0 < p.YSTO) (hYH : 0 < p.YH) {XHin S Xs Xsto XH : ℝ} (hX : 0 < XHin)
    (h : IsEq3S p XHin S Xs Xsto XH) :
    0 < S ∧ 0 < Xsto ∧
    -- P = μH Xsto/(KSTO XH + Xsto) = m − D XHin/XH
    p.μH * Xsto / (p.KSTO * XH + Xsto) = (p.bH + p.d) - p.D * XHin / XH ∧
    -- balance de X_STO por unidad de X_H
    p.YSTO * (p.kSTO * (S / (p.KS + S))) =
      (p.μH * Xsto / (p.KSTO * XH + Xsto)) / p.YH + (p.bSTO + p.d) * (Xsto / XH) ∧
    -- recta
    p.kSTO * (S / (p.KS + S)) * XH + p.d * Xs = p.D * (p.Sin - S + p.Xsin) ∧
    -- ecuación de S por unidad de X_H
    p.kH * Xs / (p.KX * XH + Xs) = p.kSTO * (S / (p.KS + S)) - p.D * (p.Sin - S) / XH := by
  obtain ⟨hS, hSl, hXs, hXsto, hXH, eS, eX, eT, eG⟩ := h
  have hq : 0 < p.KX * XH + Xs := by positivity
  have hHnn : 0 ≤ p.kH * Xs * XH / (p.KX * XH + Xs) := by positivity
  have hSpos : 0 < S := by
    by_contra hc; push_neg at hc
    have h0 : S = 0 := le_antisymm hc hS
    rw [h0] at eS hSl; simp only [zero_div, mul_zero, zero_mul, sub_zero] at eS
    have : 0 < p.D * p.Sin := mul_pos hD hSl
    linarith
  have hκ : 0 < p.kSTO * (S / (p.KS + S)) := by
    have : 0 < p.KS + S := by linarith
    positivity
  have hXstopos : 0 < Xsto := by
    by_contra hc; push_neg at hc
    have h0 : Xsto = 0 := le_antisymm hc hXsto
    rw [h0] at eT; simp only [zero_mul, zero_div, add_zero, mul_zero, sub_zero] at eT
    have : 0 < p.YSTO * p.kSTO * (S / (p.KS + S)) * XH := by
      have : 0 < p.KS + S := by linarith
      positivity
    linarith
  have hq2 : 0 < p.KSTO * XH + Xsto := by positivity
  refine ⟨hSpos, hXstopos, ?_, ?_, ?_, ?_⟩
  · rw [eq_sub_iff_add_eq, div_add_div _ _ hq2.ne' hXH.ne', div_eq_iff (mul_pos hq2 hXH).ne']
    have : p.μH * (Xsto * XH / (p.KSTO * XH + Xsto)) * (p.KSTO * XH + Xsto) = p.μH * Xsto * XH := by
      field_simp
    nlinarith [this]
  · have e1 : p.μH * (Xsto * XH / (p.KSTO * XH + Xsto)) = p.μH * Xsto / (p.KSTO * XH + Xsto) * XH := by
      field_simp
    rw [e1] at eT
    have e2 : (p.bSTO + p.d) * (Xsto / XH) * XH = (p.bSTO + p.d) * Xsto := by field_simp
    have : (p.YSTO * (p.kSTO * (S / (p.KS + S)))
        - ((p.μH * Xsto / (p.KSTO * XH + Xsto)) / p.YH + (p.bSTO + p.d) * (Xsto / XH))) * XH = 0 := by
      have e3 : p.μH * Xsto / (p.KSTO * XH + Xsto) * XH / p.YH = (p.μH * Xsto / (p.KSTO * XH + Xsto)) / p.YH * XH := by ring
      rw [e3] at eT
      linear_combination eT - e2
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  · linear_combination -(eS + eX)
  · have e : p.kH * Xs * XH / (p.KX * XH + Xs) = p.kH * Xs / (p.KX * XH + Xs) * XH := by field_simp
    rw [e] at eS
    have : (p.kH * Xs / (p.KX * XH + Xs) - (p.kSTO * (S / (p.KS + S)) - p.D * (p.Sin - S) / XH)) * XH = 0 := by
      have e4 : p.D * (p.Sin - S) / XH * XH = p.D * (p.Sin - S) := by field_simp
      linear_combination eS + e4
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith

/-- Contradicción con `XH₁ < XH₂`. -/
lemma asm3_seed_aux {p : P3} (hD : 0 < p.D) (hd : 0 < p.d) (hkH : 0 < p.kH) (hKX : 0 < p.KX)
    (hkSTO : 0 < p.kSTO) (hKS : 0 < p.KS) (hKSTO : 0 < p.KSTO) (hμH : 0 < p.μH) (hbSTO : 0 ≤ p.bSTO)
    (hYSTO : 0 < p.YSTO) (hYH : 0 < p.YH) {XHin : ℝ} (hX : 0 < XHin)
    {S₁ Xs₁ Xsto₁ XH₁ S₂ Xs₂ Xsto₂ XH₂ : ℝ}
    (h₁ : IsEq3S p XHin S₁ Xs₁ Xsto₁ XH₁) (h₂ : IsEq3S p XHin S₂ Xs₂ Xsto₂ XH₂) (hlt : XH₁ < XH₂) : False := by
  obtain ⟨hS₁p, hT₁p, P₁, T₁, L₁, E₁⟩ := eq3S_facts hD hd hkH hKX hkSTO hKS hKSTO hμH hbSTO hYSTO hYH hX h₁
  obtain ⟨hS₂p, hT₂p, P₂, T₂, L₂, E₂⟩ := eq3S_facts hD hd hkH hKX hkSTO hKS hKSTO hμH hbSTO hYSTO hYH hX h₂
  obtain ⟨-, hSl₁, hXs₁, -, hXH₁, -⟩ := h₁
  obtain ⟨-, hSl₂, hXs₂, -, hXH₂, -⟩ := h₂
  have q1 : 0 < p.KSTO * XH₁ + Xsto₁ := by positivity
  have q2 : 0 < p.KSTO * XH₂ + Xsto₂ := by positivity
  -- P₁ < P₂
  have hP : p.μH * Xsto₁ / (p.KSTO * XH₁ + Xsto₁) < p.μH * Xsto₂ / (p.KSTO * XH₂ + Xsto₂) := by
    rw [P₁, P₂]
    have : p.D * XHin / XH₂ < p.D * XHin / XH₁ := div_lt_div_of_pos_left (mul_pos hD hX) hXH₁ hlt
    linarith
  -- razón de almacenamiento: Xsto₁/XH₁ < Xsto₂/XH₂
  have hρ : Xsto₁ / XH₁ < Xsto₂ / XH₂ := by
    rw [div_lt_div_iff₀ q1 q2] at hP
    rw [div_lt_div_iff₀ hXH₁ hXH₂]
    have e : p.μH * Xsto₁ * (p.KSTO * XH₂ + Xsto₂) - p.μH * Xsto₂ * (p.KSTO * XH₁ + Xsto₁)
        = p.μH * p.KSTO * (Xsto₁ * XH₂ - Xsto₂ * XH₁) := by ring
    have : p.μH * p.KSTO * (Xsto₁ * XH₂ - Xsto₂ * XH₁) < 0 := by linarith
    have hk : 0 < p.μH * p.KSTO := mul_pos hμH hKSTO
    by_contra hc; push_neg at hc
    have : 0 ≤ p.μH * p.KSTO * (Xsto₁ * XH₂ - Xsto₂ * XH₁) := mul_nonneg hk.le (by linarith)
    linarith
  -- κ₁ < κ₂
  have hκ : p.kSTO * (S₁ / (p.KS + S₁)) < p.kSTO * (S₂ / (p.KS + S₂)) := by
    have hc : 0 < p.bSTO + p.d := by linarith
    have a : (p.μH * Xsto₁ / (p.KSTO * XH₁ + Xsto₁)) / p.YH < (p.μH * Xsto₂ / (p.KSTO * XH₂ + Xsto₂)) / p.YH :=
      div_lt_div_of_pos_right hP hYH
    have b : (p.bSTO + p.d) * (Xsto₁ / XH₁) < (p.bSTO + p.d) * (Xsto₂ / XH₂) := mul_lt_mul_of_pos_left hρ hc
    have : p.YSTO * (p.kSTO * (S₁ / (p.KS + S₁))) < p.YSTO * (p.kSTO * (S₂ / (p.KS + S₂))) := by
      rw [T₁, T₂]; linarith
    exact lt_of_mul_lt_mul_left this hYSTO.le
  -- S₁ < S₂
  have hS : S₁ < S₂ := by
    by_contra hc; push_neg at hc
    have q₁ : 0 < p.KS + S₁ := by linarith
    have q₂ : 0 < p.KS + S₂ := by linarith
    have : S₂ / (p.KS + S₂) ≤ S₁ / (p.KS + S₁) := by
      rw [div_le_div_iff₀ q₂ q₁]; nlinarith
    have := mul_le_mul_of_nonneg_left this hkSTO.le
    linarith
  have hκ1 : 0 < p.kSTO * (S₁ / (p.KS + S₁)) := by
    have : 0 < p.KS + S₁ := by linarith
    positivity
  -- Xs₂ < Xs₁ por la recta
  have hXs : Xs₂ < Xs₁ := by
    have a : p.kSTO * (S₁ / (p.KS + S₁)) * XH₁ < p.kSTO * (S₂ / (p.KS + S₂)) * XH₂ :=
      mul_lt_mul hκ hlt.le hXH₁ (by linarith)
    have b : p.D * (p.Sin - S₂ + p.Xsin) < p.D * (p.Sin - S₁ + p.Xsin) :=
      mul_lt_mul_of_pos_left (by linarith) hD
    have : p.d * Xs₂ < p.d * Xs₁ := by linarith
    exact lt_of_mul_lt_mul_left this hd.le
  -- hidrólisis por biomasa: h₂ < h₁
  have qh1 : 0 < p.KX * XH₁ + Xs₁ := by positivity
  have qh2 : 0 < p.KX * XH₂ + Xs₂ := by positivity
  have hh : p.kH * Xs₂ / (p.KX * XH₂ + Xs₂) < p.kH * Xs₁ / (p.KX * XH₁ + Xs₁) := by
    rw [div_lt_div_iff₀ qh2 qh1]
    have c1 : Xs₂ * XH₁ ≤ Xs₂ * XH₂ := mul_le_mul_of_nonneg_left hlt.le hXs₂
    have c2 : Xs₂ * XH₂ < Xs₁ * XH₂ := mul_lt_mul_of_pos_right hXs hXH₂
    have e : p.kH * Xs₂ * (p.KX * XH₁ + Xs₁) - p.kH * Xs₁ * (p.KX * XH₂ + Xs₂)
        = p.kH * p.KX * (Xs₂ * XH₁ - Xs₁ * XH₂) := by ring
    have : p.kH * p.KX * (Xs₂ * XH₁ - Xs₁ * XH₂) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hkH hKX) (by linarith)
    linarith
  -- pero la ecuación de S exige h₂ > h₁
  have hE : p.D * (p.Sin - S₂) / XH₂ < p.D * (p.Sin - S₁) / XH₁ := by
    have a : p.D * (p.Sin - S₂) / XH₂ < p.D * (p.Sin - S₂) / XH₁ :=
      div_lt_div_of_pos_left (mul_pos hD (by linarith)) hXH₁ hlt
    have b : p.D * (p.Sin - S₂) / XH₁ < p.D * (p.Sin - S₁) / XH₁ :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hD) hXH₁
    linarith
  rw [E₁, E₂] at hh
  linarith

/-- **ASM3 con siembra**: con X_H,in > 0 (y S < S_in en los equilibrios), el equilibrio es único. -/
theorem asm3_seed_unique {p : P3} (hD : 0 < p.D) (hd : 0 < p.d) (hkH : 0 < p.kH) (hKX : 0 < p.KX)
    (hkSTO : 0 < p.kSTO) (hKS : 0 < p.KS) (hKSTO : 0 < p.KSTO) (hμH : 0 < p.μH) (hbSTO : 0 ≤ p.bSTO)
    (hYSTO : 0 < p.YSTO) (hYH : 0 < p.YH) {XHin : ℝ} (hX : 0 < XHin)
    {S₁ Xs₁ Xsto₁ XH₁ S₂ Xs₂ Xsto₂ XH₂ : ℝ}
    (h₁ : IsEq3S p XHin S₁ Xs₁ Xsto₁ XH₁) (h₂ : IsEq3S p XHin S₂ Xs₂ Xsto₂ XH₂) :
    S₁ = S₂ ∧ Xs₁ = Xs₂ ∧ Xsto₁ = Xsto₂ ∧ XH₁ = XH₂ := by
  have hXH : XH₁ = XH₂ := by
    rcases lt_trichotomy XH₁ XH₂ with h | h | h
    · exact (asm3_seed_aux hD hd hkH hKX hkSTO hKS hKSTO hμH hbSTO hYSTO hYH hX h₁ h₂ h).elim
    · exact h
    · exact (asm3_seed_aux hD hd hkH hKX hkSTO hKS hKSTO hμH hbSTO hYSTO hYH hX h₂ h₁ h).elim
  subst hXH
  obtain ⟨hS₁p, hT₁p, P₁, T₁, L₁, E₁⟩ := eq3S_facts hD hd hkH hKX hkSTO hKS hKSTO hμH hbSTO hYSTO hYH hX h₁
  obtain ⟨hS₂p, hT₂p, P₂, T₂, L₂, E₂⟩ := eq3S_facts hD hd hkH hKX hkSTO hKS hKSTO hμH hbSTO hYSTO hYH hX h₂
  obtain ⟨-, hSl₁, hXs₁, -, hXH₁, -⟩ := h₁
  obtain ⟨-, hSl₂, hXs₂, -, -, -⟩ := h₂
  have q1 : 0 < p.KSTO * XH₁ + Xsto₁ := by positivity
  have q2 : 0 < p.KSTO * XH₁ + Xsto₂ := by positivity
  -- Xsto igual (P igual)
  have hT : Xsto₁ = Xsto₂ := by
    have hP : p.μH * Xsto₁ / (p.KSTO * XH₁ + Xsto₁) = p.μH * Xsto₂ / (p.KSTO * XH₁ + Xsto₂) := by rw [P₁, P₂]
    rw [div_eq_div_iff q1.ne' q2.ne'] at hP
    have : p.μH * p.KSTO * XH₁ * (Xsto₁ - Xsto₂) = 0 := by linear_combination hP
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by positivity)
    · linarith
  subst hT
  -- κ igual ⇒ S igual
  have hκ : p.kSTO * (S₁ / (p.KS + S₁)) = p.kSTO * (S₂ / (p.KS + S₂)) := by
    have : p.YSTO * (p.kSTO * (S₁ / (p.KS + S₁))) = p.YSTO * (p.kSTO * (S₂ / (p.KS + S₂))) := by rw [T₁, T₂]
    exact mul_left_cancel₀ hYSTO.ne' this
  have hS : S₁ = S₂ := by
    have q₁ : 0 < p.KS + S₁ := by linarith
    have q₂ : 0 < p.KS + S₂ := by linarith
    have h' : S₁ / (p.KS + S₁) = S₂ / (p.KS + S₂) := mul_left_cancel₀ hkSTO.ne' hκ
    rw [div_eq_div_iff q₁.ne' q₂.ne'] at h'
    have : p.KS * (S₁ - S₂) = 0 := by linear_combination h'
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  subst hS
  have : p.d * (Xs₁ - Xs₂) = 0 := by linear_combination L₁ - L₂
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact ⟨rfl, by linarith, rfl, rfl⟩

end Sludge
