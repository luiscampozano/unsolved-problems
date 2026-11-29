import Sludge.ASM3
import Sludge.L13AtMostTwo

/-!
# ASM3 (c): nunca más de dos equilibrios con biomasa

Igual que L1.3 d: cada equilibrio da una raíz `r = Xs/XH` del polinomio
`Q(r) = (κ K − c κ − c d r)(KX + r) − kH K r` (con `κ = kSTO s(S*)`), que nunca es el polinomio cero.
-/

namespace Sludge

/-- Parte común de dos equilibrios de ASM3: mismo `S` y misma razón de almacenamiento. -/
lemma asm3_common {p : P3} (hd : 0 < p.d) (hkSTO : 0 < p.kSTO) (hKS : 0 < p.KS) (hKSTO : 0 < p.KSTO)
    (hbH : 0 < p.bH) (hYSTO : 0 < p.YSTO) (hYH : 0 < p.YH)
    {S₁ Xs₁ Xsto₁ XH₁ S₂ Xs₂ Xsto₂ XH₂ : ℝ}
    (h₁ : IsEq3 p S₁ Xs₁ Xsto₁ XH₁) (h₂ : IsEq3 p S₂ Xs₂ Xsto₂ XH₂) :
    S₁ = S₂ ∧ Xsto₁ * XH₂ = Xsto₂ * XH₁ := by
  obtain ⟨g₁, t₁⟩ := eq3_facts hd hbH hKSTO hYH h₁
  obtain ⟨g₂, t₂⟩ := eq3_facts hd hbH hKSTO hYH h₂
  obtain ⟨hS₁, -, hXsto₁, hXH₁, -⟩ := h₁
  obtain ⟨hS₂, -, -, hXH₂, -⟩ := h₂
  set m := p.bH + p.d with hm
  have hm0 : 0 < m := by linarith
  have hμ : m < p.μH := by
    have : (p.μH - m) * Xsto₁ = m * p.KSTO * XH₁ := by linear_combination g₁
    have hpos : 0 < m * p.KSTO * XH₁ := by positivity
    by_contra hc; push_neg at hc
    have : (p.μH - m) * Xsto₁ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hXsto₁
    linarith
  have hρ : Xsto₁ * XH₂ = Xsto₂ * XH₁ := by
    have a : (p.μH - m) * Xsto₁ = m * p.KSTO * XH₁ := by linear_combination g₁
    have b : (p.μH - m) * Xsto₂ = m * p.KSTO * XH₂ := by linear_combination g₂
    have : (p.μH - m) * (Xsto₁ * XH₂ - Xsto₂ * XH₁) = 0 := by linear_combination XH₂ * a - XH₁ * b
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hs : S₁ / (p.KS + S₁) = S₂ / (p.KS + S₂) := by
    have e : p.YSTO * p.kSTO * (S₁ / (p.KS + S₁)) * (XH₁ * XH₂)
        = p.YSTO * p.kSTO * (S₂ / (p.KS + S₂)) * (XH₁ * XH₂) := by
      linear_combination XH₂ * t₁ - XH₁ * t₂ + (p.bSTO + p.d) * hρ
    have hne : p.YSTO * p.kSTO * (XH₁ * XH₂) ≠ 0 := by positivity
    have : (S₁ / (p.KS + S₁) - S₂ / (p.KS + S₂)) * (p.YSTO * p.kSTO * (XH₁ * XH₂)) = 0 := by
      linear_combination e
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hne
  have q1 : 0 < p.KS + S₁ := by linarith
  have q2 : 0 < p.KS + S₂ := by linarith
  rw [div_eq_div_iff q1.ne' q2.ne'] at hs
  have : p.KS * (S₁ - S₂) = 0 := by linear_combination hs
  refine ⟨?_, hρ⟩
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · linarith

/-- Cada equilibrio de ASM3 da una raíz del polinomio `Q`. -/
lemma asm3_root {p : P3} (hKX : 0 < p.KX) {S Xs Xsto XH : ℝ} (h : IsEq3 p S Xs Xsto XH) :
    ∃ r : ℝ, Xs = r * XH ∧ 0 ≤ r ∧
      p.kSTO * (S / (p.KS + S)) * XH + p.d * Xs = p.D * (p.Sin - S + p.Xsin) ∧
      (p.kSTO * (S / (p.KS + S)) * (p.D * (p.Sin - S + p.Xsin))
          - p.D * (p.Sin - S) * (p.kSTO * (S / (p.KS + S)))
          - p.D * (p.Sin - S) * p.d * r) * (p.KX + r)
        - p.kH * (p.D * (p.Sin - S + p.Xsin)) * r = 0 := by
  obtain ⟨hS, hXs, hXsto, hXH, eS, eX, -, -⟩ := h
  obtain ⟨r, hr⟩ : ∃ r, Xs = r * XH := ⟨Xs / XH, by field_simp⟩
  have hr0 : 0 ≤ r := by
    by_contra hc; push_neg at hc
    have : r * XH < 0 := mul_neg_of_neg_of_pos hc hXH
    linarith
  have hq : 0 < p.KX * XH + Xs := by positivity
  obtain ⟨H, hH⟩ : ∃ H, H = p.kH * Xs * XH / (p.KX * XH + Xs) := ⟨_, rfl⟩
  rw [← hH] at eS eX
  have Hc : H * (p.KX * XH + Xs) = p.kH * Xs * XH := by rw [hH]; field_simp
  set κ := p.kSTO * (S / (p.KS + S)) with hκ
  have L : κ * XH + p.d * Xs = p.D * (p.Sin - S + p.Xsin) := by linear_combination -(eS + eX)
  have E : H = κ * XH - p.D * (p.Sin - S) := by linear_combination eS
  refine ⟨r, hr, hr0, L, ?_⟩
  subst hr
  have Hc' : H * (p.KX + r) = p.kH * r * XH := by
    have : XH * (H * (p.KX + r) - p.kH * r * XH) = 0 := by linear_combination Hc
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  linear_combination (-(κ + p.d * r) * (p.KX + r)) * E + (κ + p.d * r) * Hc'
    - (κ * (p.KX + r) - p.kH * r) * L

/-- **ASM3 c**: de tres equilibrios con biomasa, dos coinciden. -/
theorem asm3_at_most_two {p : P3} (hD : 0 < p.D) (hd : 0 < p.d) (hkH : 0 < p.kH) (hKX : 0 < p.KX)
    (hkSTO : 0 < p.kSTO) (hKS : 0 < p.KS) (hKSTO : 0 < p.KSTO) (hbH : 0 < p.bH) (hbSTO : 0 ≤ p.bSTO)
    (hYSTO : 0 < p.YSTO) (hYH : 0 < p.YH)
    {S₁ Xs₁ Xsto₁ XH₁ S₂ Xs₂ Xsto₂ XH₂ S₃ Xs₃ Xsto₃ XH₃ : ℝ}
    (h₁ : IsEq3 p S₁ Xs₁ Xsto₁ XH₁) (h₂ : IsEq3 p S₂ Xs₂ Xsto₂ XH₂) (h₃ : IsEq3 p S₃ Xs₃ Xsto₃ XH₃) :
    (Xs₁ = Xs₂ ∧ XH₁ = XH₂) ∨ (Xs₁ = Xs₃ ∧ XH₁ = XH₃) ∨ (Xs₂ = Xs₃ ∧ XH₂ = XH₃) := by
  obtain ⟨s12, -⟩ := asm3_common hd hkSTO hKS hKSTO hbH hYSTO hYH h₁ h₂
  obtain ⟨s13, -⟩ := asm3_common hd hkSTO hKS hKSTO hbH hYSTO hYH h₁ h₃
  subst s12; subst s13
  -- S > 0 (si S = 0 el almacenamiento es nulo y el balance de X_STO no cierra)
  have hSpos : 0 < S₁ := by
    obtain ⟨-, t₁⟩ := eq3_facts hd hbH hKSTO hYH h₁
    have hS₁ := h₁.1
    have hXsto₁ := h₁.2.2.1
    have hXH₁ := h₁.2.2.2.1
    by_contra hc; push_neg at hc
    have h0 : S₁ = 0 := le_antisymm hc hS₁
    rw [h0] at t₁; simp only [zero_div, mul_zero, zero_mul, add_zero] at t₁
    have h1 : 0 < (p.bH + p.d) * XH₁ / p.YH := by
      have : 0 < p.bH + p.d := by linarith
      positivity
    have h2 : 0 ≤ (p.bSTO + p.d) * Xsto₁ := mul_nonneg (by linarith) hXsto₁
    linarith
  obtain ⟨r₁, hr₁, hr₁0, L₁, Q₁⟩ := asm3_root hKX h₁
  obtain ⟨r₂, hr₂, hr₂0, L₂, Q₂⟩ := asm3_root hKX h₂
  obtain ⟨r₃, hr₃, hr₃0, L₃, Q₃⟩ := asm3_root hKX h₃
  set κ := p.kSTO * (S₁ / (p.KS + S₁)) with hκ
  set K := p.D * (p.Sin - S₁ + p.Xsin) with hK
  set c := p.D * (p.Sin - S₁) with hc
  have hκ0 : 0 < κ := by
    rw [hκ]; have : 0 < p.KS + S₁ := by linarith
    positivity
  have hK0 : 0 < K := by
    rw [← L₁]
    exact add_pos_of_pos_of_nonneg (mul_pos hκ0 h₁.2.2.2.1) (mul_nonneg hd.le h₁.2.1)
  have std : ∀ r : ℝ, (κ * K - c * κ - c * p.d * r) * (p.KX + r) - p.kH * K * r
      = (-(c * p.d)) * r ^ 2 + ((κ * K - c * κ) - c * p.d * p.KX - p.kH * K) * r
        + (κ * K - c * κ) * p.KX := by intro r; ring
  rw [std] at Q₁ Q₂ Q₃
  have hne : -(c * p.d) ≠ 0 ∨ ((κ * K - c * κ) - c * p.d * p.KX - p.kH * K) ≠ 0
      ∨ (κ * K - c * κ) * p.KX ≠ 0 := by
    by_cases hc0 : c = 0
    · right; right
      rw [hc0]; simp only [zero_mul, sub_zero]
      exact (mul_pos (mul_pos hκ0 hK0) hKX).ne'
    · left
      exact neg_ne_zero.mpr (mul_ne_zero hc0 hd.ne')
  rcases quad_three hne Q₁ Q₂ Q₃ with h | h | h
  · exact Or.inl (det_of_r hκ0 hd hr₁ hr₂ hr₁0 L₁ L₂ h)
  · exact Or.inr (Or.inl (det_of_r hκ0 hd hr₁ hr₃ hr₁0 L₁ L₃ h))
  · exact Or.inr (Or.inr (det_of_r hκ0 hd hr₂ hr₃ hr₂0 L₂ L₃ h))

end Sludge
