import Sludge.L13Unique

/-!
# Fase 4: ASM3, núcleo heterótrofo aerobio (OD fijo) — misma clasificación que ASM1

Ver `scripts/fase4_asm3.py`. Estados `S, Xs, Xsto, XH`; `H` hidrólisis, `s(S) = S/(KS+S)`,
`g = Xsto/(KSTO XH + Xsto)`:
* `D(Sin − S) + H − kSTO s(S) XH = 0`
* `D Xsin − d Xs − H = 0`
* `YSTO kSTO s(S) XH − μH g XH / YH − (bSTO + d) Xsto = 0`
* `(μH g − bH − d) XH = 0`

Teorema: si algún equilibrio con biomasa tiene `S < Sin` (el S_S del afluente supera al del tanque),
el equilibrio con biomasa es único. Testigo: con S_S,in = 0 y parámetros ASM3 por defecto hay dos.
-/

namespace Sludge

structure P3 where
  D : ℝ
  d : ℝ
  kH : ℝ
  KX : ℝ
  kSTO : ℝ
  KS : ℝ
  KSTO : ℝ
  μH : ℝ
  bH : ℝ
  bSTO : ℝ
  YSTO : ℝ
  YH : ℝ
  Sin : ℝ
  Xsin : ℝ

/-- Equilibrio con biomasa de ASM3 (núcleo heterótrofo, OD fijo). -/
def IsEq3 (p : P3) (S Xs Xsto XH : ℝ) : Prop :=
  0 ≤ S ∧ 0 ≤ Xs ∧ 0 ≤ Xsto ∧ 0 < XH ∧
  p.D * (p.Sin - S) + p.kH * Xs * XH / (p.KX * XH + Xs) - p.kSTO * (S / (p.KS + S)) * XH = 0 ∧
  p.D * p.Xsin - p.d * Xs - p.kH * Xs * XH / (p.KX * XH + Xs) = 0 ∧
  p.YSTO * p.kSTO * (S / (p.KS + S)) * XH
    - p.μH * (Xsto * XH / (p.KSTO * XH + Xsto)) / p.YH - (p.bSTO + p.d) * Xsto = 0 ∧
  (p.μH * (Xsto / (p.KSTO * XH + Xsto)) - p.bH - p.d) * XH = 0

/-- Datos de un equilibrio: razón de almacenamiento fija y la tasa de almacenamiento por biomasa. -/
lemma eq3_facts {p : P3} (hd : 0 < p.d) (hbH : 0 < p.bH) (hKSTO : 0 < p.KSTO) (hYH : 0 < p.YH)
    {S Xs Xsto XH : ℝ} (h : IsEq3 p S Xs Xsto XH) :
    p.μH * Xsto = (p.bH + p.d) * (p.KSTO * XH + Xsto) ∧
    p.YSTO * p.kSTO * (S / (p.KS + S)) * XH = (p.bH + p.d) * XH / p.YH + (p.bSTO + p.d) * Xsto := by
  obtain ⟨hS, hXs, hXsto, hXH, -, -, e3, e4⟩ := h
  have hq : 0 < p.KSTO * XH + Xsto := by positivity
  have g : p.μH * (Xsto / (p.KSTO * XH + Xsto)) - p.bH - p.d = 0 := by
    rcases mul_eq_zero.mp e4 with h | h
    · exact h
    · linarith
  have g' : p.μH * Xsto = (p.bH + p.d) * (p.KSTO * XH + Xsto) := by
    field_simp at g; linarith
  refine ⟨g', ?_⟩
  have : p.μH * (Xsto * XH / (p.KSTO * XH + Xsto)) = (p.bH + p.d) * XH := by
    have e : p.μH * (Xsto * XH / (p.KSTO * XH + Xsto)) = p.μH * Xsto * XH / (p.KSTO * XH + Xsto) := by
      ring
    rw [e, div_eq_iff hq.ne']
    linear_combination XH * g'
  rw [this] at e3
  linarith

/-- **ASM3, unicidad**: con un equilibrio que tenga `S < Sin`, todos los equilibrios con biomasa coinciden. -/
theorem asm3_unique {p : P3} (hD : 0 < p.D) (hd : 0 < p.d) (hkH : 0 < p.kH) (hKX : 0 < p.KX)
    (hkSTO : 0 < p.kSTO) (hKS : 0 < p.KS) (hKSTO : 0 < p.KSTO) (hbH : 0 < p.bH) (hbSTO : 0 ≤ p.bSTO)
    (hYSTO : 0 < p.YSTO) (hYH : 0 < p.YH)
    {S₁ Xs₁ Xsto₁ XH₁ S₂ Xs₂ Xsto₂ XH₂ : ℝ}
    (h₁ : IsEq3 p S₁ Xs₁ Xsto₁ XH₁) (h₂ : IsEq3 p S₂ Xs₂ Xsto₂ XH₂) (hlt : S₁ < p.Sin) :
    S₁ = S₂ ∧ Xs₁ = Xs₂ ∧ Xsto₁ = Xsto₂ ∧ XH₁ = XH₂ := by
  obtain ⟨g₁, t₁⟩ := eq3_facts hd hbH hKSTO hYH h₁
  obtain ⟨g₂, t₂⟩ := eq3_facts hd hbH hKSTO hYH h₂
  obtain ⟨hS₁, hXs₁, hXsto₁, hXH₁, eS₁, eX₁, -, -⟩ := h₁
  obtain ⟨hS₂, hXs₂, hXsto₂, hXH₂, eS₂, eX₂, -, -⟩ := h₂
  set m := p.bH + p.d with hm
  have hm0 : 0 < m := by linarith
  -- 1. razón de almacenamiento común: Xsto₁ XH₂ = Xsto₂ XH₁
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
  -- 2. S común
  have hs : S₁ / (p.KS + S₁) = S₂ / (p.KS + S₂) := by
    -- YSTO kSTO s_i = m/YH + (bSTO+d) Xsto_i/XH_i, y las razones coinciden
    have k : 0 < p.YSTO * p.kSTO := mul_pos hYSTO hkSTO
    have e : p.YSTO * p.kSTO * (S₁ / (p.KS + S₁)) * (XH₁ * XH₂)
        = p.YSTO * p.kSTO * (S₂ / (p.KS + S₂)) * (XH₁ * XH₂) := by
      linear_combination XH₂ * t₁ - XH₁ * t₂ + (p.bSTO + p.d) * hρ
    have hne : p.YSTO * p.kSTO * (XH₁ * XH₂) ≠ 0 := by positivity
    have : (S₁ / (p.KS + S₁) - S₂ / (p.KS + S₂)) * (p.YSTO * p.kSTO * (XH₁ * XH₂)) = 0 := by
      linear_combination e
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hne
  have hS : S₁ = S₂ := by
    have q1 : 0 < p.KS + S₁ := by linarith
    have q2 : 0 < p.KS + S₂ := by linarith
    rw [div_eq_div_iff q1.ne' q2.ne'] at hs
    have : p.KS * (S₁ - S₂) = 0 := by linear_combination hs
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  subst hS
  -- 3. estructura de L1.3: recta κ0 XH + d Xs = K y H = κ0 XH − c
  have hS₁pos : 0 < S₁ := by
    by_contra hc; push_neg at hc
    have h0 : S₁ = 0 := le_antisymm hc hS₁
    rw [h0] at t₁
    simp at t₁
    have : 0 < m * XH₁ / p.YH := by positivity
    have : 0 ≤ (p.bSTO + p.d) * Xsto₁ := mul_nonneg (by linarith) hXsto₁
    linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = p.kSTO * (S₁ / (p.KS + S₁)) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; have : 0 < p.KS + S₁ := by linarith
                         positivity
  obtain ⟨c, hc⟩ : ∃ c, c = p.D * (p.Sin - S₁) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact mul_pos hD (by linarith)
  have hq1 : 0 < p.KX * XH₁ + Xs₁ := by positivity
  have hq2 : 0 < p.KX * XH₂ + Xs₂ := by positivity
  obtain ⟨H₁, hH₁⟩ : ∃ H, H = p.kH * Xs₁ * XH₁ / (p.KX * XH₁ + Xs₁) := ⟨_, rfl⟩
  obtain ⟨H₂, hH₂⟩ : ∃ H, H = p.kH * Xs₂ * XH₂ / (p.KX * XH₂ + Xs₂) := ⟨_, rfl⟩
  rw [← hH₁] at eS₁ eX₁
  rw [← hH₂] at eS₂ eX₂
  have hH₁' : H₁ * (p.KX * XH₁ + Xs₁) = p.kH * Xs₁ * XH₁ := by rw [hH₁]; field_simp
  have hH₂' : H₂ * (p.KX * XH₂ + Xs₂) = p.kH * Xs₂ * XH₂ := by rw [hH₂]; field_simp
  have E1 : H₁ * 1 = κ * XH₁ - c * 1 := by rw [hκ, hc]; linear_combination eS₁
  have E2 : H₂ * 1 = κ * XH₂ - c * 1 := by rw [hκ, hc]; linear_combination eS₂
  have L : κ * XH₁ + p.d * Xs₁ = κ * XH₂ + p.d * Xs₂ := by
    rw [hκ]; linear_combination -(eS₁ + eX₁) + (eS₂ + eX₂)
  have hXH : XH₁ = XH₂ := by
    rcases lt_trichotomy XH₁ XH₂ with h | h | h
    · exact (key_contra hκ0 hd hkH hKX one_pos hc0 hXH₁ hXs₁ hXs₂ h L hH₁' hH₂' hq1 hq2 E1 E2).elim
    · exact h
    · exact (key_contra hκ0 hd hkH hKX one_pos hc0 hXH₂ hXs₂ hXs₁ h L.symm hH₂' hH₁' hq2 hq1 E2 E1).elim
  subst hXH
  have hXs : Xs₁ = Xs₂ := by
    have : p.d * (Xs₁ - Xs₂) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hXsto : Xsto₁ = Xsto₂ := by
    have : XH₁ * (Xsto₁ - Xsto₂) = 0 := by linear_combination hρ
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  exact ⟨rfl, hXs, hXsto, rfl⟩

end Sludge
