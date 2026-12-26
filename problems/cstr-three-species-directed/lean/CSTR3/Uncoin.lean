import CSTR3.Push

/-! # Removing the coincidences: the cases (see `Push.lean`) -/

namespace CSTR3.KB

open Finset Filter Topology

/-- Every reaction that changes species `e` has a reactant made of `e` alone (or empty). -/
def Aut (N : Finset Rx) (e : Fin 3) : Prop := ∀ r ∈ N, dl r e ≠ 0 → ∀ j, j ≠ e → co r.1 j = 0

lemma sum3 {e f g : Fin 3} (h1 : e ≠ f) (h2 : e ≠ g) (h3 : f ≠ g) (F : Fin 3 → ℝ) : ∑ j, F j = F e + F f + F g := by
  rw [Fin.sum_univ_three]
  fin_cases e <;> fin_cases f <;> fin_cases g <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; done) | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; ring)
lemma prod3 {e f g : Fin 3} (h1 : e ≠ f) (h2 : e ≠ g) (h3 : f ≠ g) (F : Fin 3 → ℝ) : ∏ j, F j = F e * F f * F g := by
  rw [Fin.prod_univ_three]
  fin_cases e <;> fin_cases f <;> fin_cases g <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; done) | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; ring)
lemma size3 {e f g : Fin 3} (h1 : e ≠ f) (h2 : e ≠ g) (h3 : f ≠ g) (c : Cx) : size c = co c e + co c f + co c g := by
  simp only [size]
  fin_cases e <;> fin_cases f <;> fin_cases g <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | (simp [co]; try omega)
lemma all3 {e f g : Fin 3} (h1 : e ≠ f) (h2 : e ≠ g) (h3 : f ≠ g) (i : Fin 3) : i = e ∨ i = f ∨ i = g := by
  revert e f g i; decide
lemma det3 {e f g : Fin 3} (h1 : e ≠ f) (h2 : e ≠ g) (h3 : f ≠ g) (J : Matrix (Fin 3) (Fin 3) ℝ) : J.det =
    J e e * J f f * J g g - J e e * J f g * J g f - J e f * J f e * J g g + J e f * J f g * J g e + J e g * J f e * J g f - J e g * J f f * J g e := by
  rw [Matrix.det_fin_three]
  fin_cases e <;> fin_cases f <;> fin_cases g <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; done) | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; ring)

lemma dmono_pos {l : Fin 3 → ℝ} (hl : ∀ i, 0 < l i) {c : Cx} {j : Fin 3} (h : co c j ≠ 0) : 0 < dmono l c j := by
  have a := hl 0; have b := hl 1; have d := hl 2
  have := Nat.pos_of_ne_zero h
  fin_cases j <;> simp only [co, dmono, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this ⊢ <;> positivity

lemma jac_kt (N : Finset Rx) (K κ : Rx → ℝ) (d δ z : Fin 3 → ℝ) (t : ℝ) (i j : Fin 3) :
    jac N (kt K κ t) (fun i => d i + t * δ i) z i j = jac N K d z i j + t * ((if i = j then -δ i else 0) + ∑ r ∈ N, κ r * (dmono z r.1 j * dl r i)) := by
  simp only [jac, kt, add_mul, sum_add_distrib, mul_add, mul_sum, mul_assoc]
  split <;> ring

lemma single_sum {N : Finset Rx} {r0 : Rx} (h : r0 ∈ N) (c : ℝ) (F : Rx → ℝ) : ∑ r ∈ N, (if r = r0 then c else 0) * F r = c * F r0 := by
  rw [sum_eq_single r0]
  · simp
  · intro b _ hb; simp [hb]
  · intro h1; exact absurd h h1

/-- The conclusion that is wanted. -/
def Apart (N : Finset Rx) : Prop :=
  ∃ l, (∀ i, 0 < l i) ∧ BadS N l ∧ ((∀ i, l i ≠ 1) ∨ ∃ e, Aut N e ∧ l e = 1 ∧ ∀ j, j ≠ e → l j ≠ 1)

lemma apart_of {N : Finset Rx} {K : Rx → ℝ} {d l : Fin 3 → ℝ} (h : Pt N K d l) (κ : Rx → ℝ) (v : Fin 3 → ℝ)
    (H : ∀ i, l i ≠ 1 ∨ (l i = 1 ∧ v i ≠ 0 ∧ ∑ r ∈ N, κ r * dl r i * (mono l r.1 - 1) + ∑ j, jac N K d l i j * v j = 0)) : Apart N := by
  obtain ⟨t, ⟨d', h1⟩, h2⟩ := (push h κ v fun i => (H i).elim Or.inl fun h => Or.inr (Or.inl h)).exists
  exact ⟨_, h1.1, h1.badS, Or.inl fun i => h2 i ((H i).elim Or.inl fun h => Or.inr h.2.1)⟩

section
variable {N : Finset Rx} {K : Rx → ℝ} {d l : Fin 3 → ℝ} {e f g : Fin 3}

/-- One coincidence. -/
lemma one_e (h : Pt N K d l) (h1 : e ≠ f) (h2 : e ≠ g) (h3 : f ≠ g) (le : l e = 1) (lf : l f ≠ 1) (lg : l g ≠ 1) : Apart N := by
  by_cases ha : Aut N e
  · exact ⟨l, h.1, h.badS, Or.inr ⟨e, ha, le, fun j hj => by rcases all3 h1 h2 h3 j with rfl | rfl | rfl <;> [exact absurd rfl hj; exact lf; exact lg]⟩⟩
  by_cases h4 : ∃ r ∈ N, dl r e ≠ 0 ∧ mono l r.1 ≠ 1
  · obtain ⟨r0, hr, a, b⟩ := h4
    have b' := sub_ne_zero.2 b
    refine apart_of h (fun r => if r = r0 then -jac N K d l e e / (dl r0 e * (mono l r0.1 - 1)) else 0) (fun j => if j = e then 1 else 0) fun i => ?_
    rcases all3 h1 h2 h3 i with rfl | rfl | rfl
    · refine Or.inr ⟨le, by simp, ?_⟩
      simp only [mul_assoc]
      rw [single_sum hr, sum3 h1 h2 h3]
      simp only [if_true, h1.symm, h2.symm, if_false]
      field_simp; ring
    · exact Or.inl lf
    · exact Or.inl lg
  push Not at h4
  -- a reaction that changes `e` has another species `x` in its reactant
  simp only [Aut] at ha
  push Not at ha
  obtain ⟨r0, hr, a, x, hx, b⟩ := ha
  have fin : ∀ {K d}, Pt N K d l → jac N K d l e x ≠ 0 → Apart N := fun {K d} h hJ => by
    refine apart_of h (fun _ => 0) (fun j => if j = e then 1 else if j = x then -jac N K d l e e / jac N K d l e x else 0) fun i => ?_
    rcases all3 h1 h2 h3 i with rfl | rfl | rfl
    · refine Or.inr ⟨le, by simp, ?_⟩
      have : ∀ j, jac N K d l i j * (if j = i then 1 else if j = x then -jac N K d l i i / jac N K d l i x else 0) =
          (if j = i then jac N K d l i i else 0) + (if j = x then -jac N K d l i i else 0) := fun j => by
        by_cases hj : j = i
        · subst hj; simp [hx.symm]
        · by_cases hj2 : j = x
          · subst hj2; simp only [hj, if_false, if_true, zero_add]; field_simp
          · simp [hj, hj2]
      simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, if_true]; simp
    · exact Or.inl lf
    · exact Or.inl lg
  have s0 : dmono l r0.1 x * dl r0 e ≠ 0 := mul_ne_zero (dmono_pos h.1 b).ne' a
  have E := (nudge h (fun r => if r = r0 then 1 else 0) (fun _ => 0) (fun r hr' h5 => by
    have : r = r0 := by by_contra hc; simp [hc] at h5
    subst this; exact h4 r hr' a) (fun i h => absurd rfl h)).and (aff_ne (a := jac N K d l e x) s0)
  obtain ⟨t, p, q⟩ := E.exists
  refine fin p ?_
  rw [jac_kt, single_sum hr, if_neg hx.symm, zero_add, one_mul]; exact q

/-- The reactant of a reaction takes the same value in both states if and only if it does not contain the only species that differs. -/
lemma mono_f (hl : ∀ i, 0 < l i) (h1 : e ≠ f) (h2 : e ≠ g) (h3 : f ≠ g) (le : l e = 1) (lg : l g = 1) (lf : l f ≠ 1) {c : Cx} (hc : size c ≤ 2) :
    (co c f = 0 → mono l c = 1) ∧ (co c f ≠ 0 → mono l c ≠ 1) := by
  have M : mono l c = l f ^ co c f := by rw [mono, prod3 h1 h2 h3, le, lg]; simp
  have := size3 h1 h2 h3 c
  refine ⟨fun h => by rw [M, h, pow_zero], fun h => ?_⟩
  rw [M]
  have h4 : co c f = 1 ∨ co c f = 2 := by omega
  rcases h4 with h4 | h4 <;> rw [h4]
  · simpa using lf
  · intro h5
    have : (l f - 1) * (l f + 1) = 0 := by linear_combination h5
    rcases mul_eq_zero.1 this with h6 | h6
    · exact lf (by linarith)
    · linarith [hl f]

/-- Two coincidences, one reaction that sees the third species and changes them, and a direction with no zero. -/
lemma two_dir (hN : ∀ r ∈ N, IsRx r) (h : Pt N K d l) (h1 : e ≠ f) (h2 : e ≠ g) (h3 : f ≠ g) (le : l e = 1) (lg : l g = 1) (lf : l f ≠ 1)
    {r1 : Rx} (hr : r1 ∈ N) (hf : co r1.1 f ≠ 0) (hw : dl r1 e ≠ 0 ∨ dl r1 g ≠ 0)
    (b1 : dl r1 g * jac N K d l e e - dl r1 e * jac N K d l g e ≠ 0) (b2 : dl r1 g * jac N K d l e g - dl r1 e * jac N K d l g g ≠ 0) : Apart N := by
  set J := jac N K d l
  have q := sub_ne_zero.2 ((mono_f h.1 h1 h2 h3 le lg lf (hN r1 hr).1).2 hf)
  set β1 := dl r1 g * J e e - dl r1 e * J g e with hβ1
  set β2 := dl r1 g * J e g - dl r1 e * J g g with hβ2
  have W : dl r1 e ^ 2 + dl r1 g ^ 2 ≠ 0 := by
    rcases hw with hw | hw
    · have := pow_pos (abs_pos.2 hw) 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.2 hw) 2; rw [sq_abs] at this; positivity
  set be := J e e * β2 - J e g * β1 with hbe
  set bg := J g e * β2 - J g g * β1 with hbg
  have par : dl r1 g * be = dl r1 e * bg := by simp only [hbe, hbg, hβ1, hβ2]; ring
  refine apart_of h (fun r => if r = r1 then -(be * dl r1 e + bg * dl r1 g) / ((mono l r1.1 - 1) * (dl r1 e ^ 2 + dl r1 g ^ 2)) else 0)
    (fun j => if j = e then β2 else if j = g then -β1 else 0) fun i => ?_
  rcases all3 h1 h2 h3 i with rfl | rfl | rfl
  · refine Or.inr ⟨le, by simpa using b2, ?_⟩
    simp only [mul_assoc]
    rw [single_sum hr, sum3 h1 h2 h3]
    simp only [if_true, h1.symm, h2.symm, if_false, h3]
    change _ + (J i i * β2 + J i f * 0 + J i g * -β1) = 0
    field_simp
    linear_combination (-dl r1 g) * par + (dl r1 i ^ 2 + dl r1 g ^ 2) * (-hbe)
  · exact Or.inl lf
  · refine Or.inr ⟨lg, by simpa [h2.symm] using b1, ?_⟩
    simp only [mul_assoc]
    rw [single_sum hr, sum3 h1 h2 h3]
    simp only [if_true, h1.symm, h2.symm, if_false, h3]
    change _ + (J i e * β2 + J i f * 0 + J i i * -β1) = 0
    field_simp
    linear_combination (dl r1 e) * par + (dl r1 e ^ 2 + dl r1 i ^ 2) * (-hbg)

/-- Two coincidences; the reactions that see the third species do not change `e`, and one of them changes `g`. -/
lemma two_zero (hN : ∀ r ∈ N, IsRx r) (h : Pt N K d l) (h1 : e ≠ f) (h2 : e ≠ g) (h3 : f ≠ g) (le : l e = 1) (lg : l g = 1) (lf : l f ≠ 1)
    {r1 : Rx} (hr : r1 ∈ N) (hf : co r1.1 f ≠ 0) (we : dl r1 e = 0) (wg : dl r1 g ≠ 0) (hP : ∀ r ∈ N, co r.1 f ≠ 0 → dl r e = 0) : Apart N := by
  by_cases h4 : ∃ r ∈ N, dl r e ≠ 0 ∧ co r.1 g ≠ 0
  · obtain ⟨r3, hr3, a, b⟩ := h4
    have m3 : mono l r3.1 = 1 := (mono_f h.1 h1 h2 h3 le lg lf (hN r3 hr3).1).1 (by by_contra hc; exact a (hP r3 hr3 hc))
    have s0 : dmono l r3.1 g * dl r3 e ≠ 0 := mul_ne_zero (dmono_pos h.1 b).ne' a
    obtain ⟨t, p, q⟩ := ((nudge h (fun r => if r = r3 then 1 else 0) (fun _ => 0) (fun r _ h5 => by
      have : r = r3 := by by_contra hc; simp [hc] at h5
      subst this; exact m3) (fun i h => absurd rfl h)).and (aff_ne (a := jac N K d l e g) s0)).exists
    have q' : jac N (kt K (fun r => if r = r3 then 1 else 0) t) (fun i => d i + t * (fun _ => (0 : ℝ)) i) l e g ≠ 0 := by
      rw [jac_kt, single_sum hr3, if_neg h2, zero_add, one_mul]; exact q
    generalize kt K (fun r => if r = r3 then 1 else 0) t = K' at p q'
    generalize (fun i => d i + t * (fun _ => (0 : ℝ)) i) = d' at p q'
    obtain ⟨s, p2, q2⟩ := ((nudge p (fun _ => 0) (fun i => if i = e then 1 else 0) (fun r _ h => absurd rfl h) (fun i h => by
      have : i = e := by by_contra hc; simp [hc] at h
      rw [this]; exact le)).and (aff_ne (a := jac N K' d' l e e) (b := -1) (by norm_num))).exists
    have e1 : jac N (kt K' (fun _ => 0) s) (fun i => d' i + s * (fun i => if i = e then (1 : ℝ) else 0) i) l e e = jac N K' d' l e e + s * -1 := by
      rw [jac_kt]; simp
    have e2 : jac N (kt K' (fun _ => 0) s) (fun i => d' i + s * (fun i => if i = e then (1 : ℝ) else 0) i) l e g = jac N K' d' l e g := by
      rw [jac_kt]; simp [h2]
    refine two_dir hN p2 h1 h2 h3 le lg lf hr hf (Or.inr wg) ?_ ?_
    · rw [e1, we, zero_mul, sub_zero]; exact mul_ne_zero wg q2
    · rw [e2, we, zero_mul, sub_zero]; exact mul_ne_zero wg q'
  push Not at h4
  have ha : Aut N e := fun r hr h5 j hj => by
    rcases all3 h1 h2 h3 j with rfl | rfl | rfl
    · exact absurd rfl hj
    · by_contra hc; exact h5 (hP r hr hc)
    · exact h4 r hr h5
  have q := sub_ne_zero.2 ((mono_f h.1 h1 h2 h3 le lg lf (hN r1 hr).1).2 hf)
  obtain ⟨t, ⟨d', p⟩, p2⟩ := (push h (fun r => if r = r1 then -jac N K d l g g / (dl r1 g * (mono l r1.1 - 1)) else 0) (fun j => if j = g then 1 else 0) fun i => by
    rcases all3 h1 h2 h3 i with rfl | rfl | rfl
    · refine Or.inr (Or.inr ⟨le, by simp [h2], fun t => ?_⟩)
      refine sum_eq_zero fun r hr => ?_
      by_cases h5 : dl r i = 0
      · rw [h5]; ring
      · have a1 := ha r hr h5 f h1.symm
        have a2 := ha r hr h5 g h2.symm
        have a3 : mono (lt' l (fun j => if j = g then 1 else 0) t) r.1 = 1 := by
          rw [mono, prod3 h1 h2 h3, a1, a2]; simp [lt', le, h2]
        rw [a3]; ring
    · exact Or.inl lf
    · refine Or.inr (Or.inl ⟨lg, by simp, ?_⟩)
      simp only [mul_assoc]
      rw [single_sum hr, sum3 h1 h2 h3]
      simp only [if_true, h2, h3, if_false]
      field_simp; ring).exists
  refine ⟨_, p.1, p.badS, Or.inr ⟨e, ha, by simp [lt', le, h2], fun j hj => ?_⟩⟩
  rcases all3 h1 h2 h3 j with rfl | rfl | rfl
  · exact absurd rfl hj
  · exact p2 _ (Or.inl lf)
  · exact p2 _ (Or.inr (by simp))

lemma cram {a b c d m n : ℝ} (p q : ℝ) (hm : m ≠ 0) (hn : n ≠ 0) (h : a * d - c * b ≠ 0) :
    (q * b - p * d) / (m * (a * d - c * b)) * (a * m) + (p * c - q * a) / (n * (a * d - c * b)) * (b * n) + p = 0 ∧
    (q * b - p * d) / (m * (a * d - c * b)) * (c * m) + (p * c - q * a) / (n * (a * d - c * b)) * (d * n) + q = 0 := by
  obtain ⟨D, hD⟩ : ∃ D, D = a * d - c * b := ⟨_, rfl⟩
  rw [← hD] at h ⊢
  constructor <;> (field_simp; rw [hD]; ring)

/-- Two coincidences. -/
lemma two_e (hN : ∀ r ∈ N, IsRx r) (h : Pt N K d l) (h1 : e ≠ f) (h2 : e ≠ g) (h3 : f ≠ g) (le : l e = 1) (lg : l g = 1) (lf : l f ≠ 1) : Apart N := by
  by_cases hA : ∃ r1 ∈ N, ∃ r2 ∈ N, co r1.1 f ≠ 0 ∧ co r2.1 f ≠ 0 ∧ dl r1 e * dl r2 g - dl r1 g * dl r2 e ≠ 0
  · obtain ⟨r1, m1, r2, m2, f1, f2, Δ⟩ := hA
    have q1 := sub_ne_zero.2 ((mono_f h.1 h1 h2 h3 le lg lf (hN r1 m1).1).2 f1)
    have q2 := sub_ne_zero.2 ((mono_f h.1 h1 h2 h3 le lg lf (hN r2 m2).1).2 f2)
    set J := jac N K d l
    set be := J e e + J e g with hbe
    set bg := J g e + J g g with hbg
    refine apart_of h (fun r => (if r = r1 then (bg * dl r2 e - be * dl r2 g) / ((mono l r1.1 - 1) * (dl r1 e * dl r2 g - dl r1 g * dl r2 e)) else 0) +
      (if r = r2 then (be * dl r1 g - bg * dl r1 e) / ((mono l r2.1 - 1) * (dl r1 e * dl r2 g - dl r1 g * dl r2 e)) else 0))
      (fun j => if j = f then 0 else 1) fun i => ?_
    rcases all3 h1 h2 h3 i with rfl | rfl | rfl
    · refine Or.inr ⟨le, by simp [h1], ?_⟩
      simp only [mul_assoc, add_mul, sum_add_distrib]
      rw [single_sum m1, single_sum m2, sum3 h1 h2 h3]
      simp only [if_true, h1, h3.symm, if_false]
      change _ + (J i i * 1 + J i f * 0 + J i g * 1) = 0
      linear_combination (cram be bg q1 q2 Δ).1 + hbe
    · exact Or.inl lf
    · refine Or.inr ⟨lg, by simp [h3.symm], ?_⟩
      simp only [mul_assoc, add_mul, sum_add_distrib]
      rw [single_sum m1, single_sum m2, sum3 h1 h2 h3]
      simp only [if_true, h1, h3.symm, if_false]
      change _ + (J i e * 1 + J i f * 0 + J i i * 1) = 0
      linear_combination (cram be bg q1 q2 Δ).2 + hbg
  push Not at hA
  by_cases hB : ∃ r1 ∈ N, co r1.1 f ≠ 0 ∧ (dl r1 e ≠ 0 ∨ dl r1 g ≠ 0)
  · obtain ⟨r1, m1, f1, w⟩ := hB
    by_cases we : dl r1 e = 0
    · have wg := w.resolve_left fun h => h we
      refine two_zero hN h h1 h2 h3 le lg lf m1 f1 we wg fun r hr hf => ?_
      have := hA r1 m1 r hr f1 hf
      rw [we, zero_mul, zero_sub, neg_eq_zero] at this
      exact (mul_eq_zero.1 this).resolve_left wg
    by_cases wg : dl r1 g = 0
    · refine two_zero hN h h3.symm h2.symm h1.symm lg le lf m1 f1 wg we fun r hr hf => ?_
      have := hA r1 m1 r hr f1 hf
      rw [wg, zero_mul, sub_zero] at this
      exact (mul_eq_zero.1 this).resolve_left we
    -- both change: move the two outflows
    obtain ⟨t, p, q, q'⟩ := ((nudge h (fun _ => 0) (fun i => if i = f then 0 else 1) (fun r _ h => absurd rfl h) (fun i h => by
      rcases all3 h1 h2 h3 i with rfl | rfl | rfl <;> [exact le; exact absurd (by simp) h; exact lg])).and
      ((aff_ne (a := dl r1 g * jac N K d l e e - dl r1 e * jac N K d l g e) (neg_ne_zero.2 wg)).and
        (aff_ne (a := dl r1 g * jac N K d l e g - dl r1 e * jac N K d l g g) we))).exists
    refine two_dir hN p h1 h2 h3 le lg lf m1 f1 w ?_ ?_
    · rw [jac_kt, jac_kt]; simp only [if_true, h1, h2.symm, if_false, zero_mul, sum_const_zero]
      convert q using 1; ring
    · rw [jac_kt, jac_kt]; simp only [if_true, h3.symm, h2, if_false, zero_mul, sum_const_zero]
      convert q' using 1; ring
  -- the two species are autonomous: the determinants have opposite signs
  exfalso
  push Not at hB
  have Z : ∀ i, i = e ∨ i = g → ∀ r ∈ N, co r.1 f ≠ 0 → dl r i = 0 := fun i hi r hr hf => by
    have := hB r hr hf; rcases hi with rfl | rfl <;> [exact this.1; exact this.2]
  have dm : ∀ (z : Fin 3 → ℝ) (c : Cx), co c f = 0 → dmono z c f = 0 := fun z c hc => by
    fin_cases f <;> simp only [co, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc <;> simp [dmono, hc]
  have J0 : ∀ z i, i = e ∨ i = g → jac N K d z i f = 0 := fun z i hi => by
    have hif : i ≠ f := by rcases hi with rfl | rfl <;> [exact h1; exact h3.symm]
    rw [jac, if_neg hif, zero_add]
    refine sum_eq_zero fun r hr => ?_
    by_cases hf : co r.1 f = 0
    · rw [dm z r.1 hf]; ring
    · rw [Z i hi r hr hf]; ring
  have dm2 : ∀ (c : Cx) (j : Fin 3), co c f = 0 → dmono l c j = dmono (fun _ => 1) c j := fun c j hc => by
    have o : ∀ i, i ≠ f → l i = 1 := fun i hi => by rcases all3 h1 h2 h3 i with rfl | rfl | rfl <;> [exact le; exact absurd rfl hi; exact lg]
    fin_cases f <;> simp only [co, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc o
    · have a := o 1 (by decide); have b := o 2 (by decide); fin_cases j <;> simp [dmono, hc, a, b]
    · have a := o 0 (by decide); have b := o 2 (by decide); fin_cases j <;> simp [dmono, hc, a, b]
    · have a := o 0 (by decide); have b := o 1 (by decide); fin_cases j <;> simp [dmono, hc, a, b]
  have J1 : ∀ i, i = e ∨ i = g → ∀ j, jac N K d l i j = jac N K d (fun _ => 1) i j := fun i hi j => by
    simp only [jac]; congr 1
    refine sum_congr rfl fun r hr => ?_
    by_cases hf : co r.1 f = 0
    · rw [dm2 r.1 j hf]
    · rw [Z i hi r hr hf]; ring
  have k := h.badS
  have K1 := sum_jac_kill hN K (fun i => d i - SS N K i) d (fun _ => 1) l f
  rw [field_l, field_one, h.2.2.2.2.1, sum3 h1 h2 h3, le, lg] at K1
  have K2 : jac N K d (fun _ => 1) f f + jac N K d l f f = 0 := by
    have : (jac N K d (fun _ => 1) f f + jac N K d l f f) * (l f - 1) = 0 := by linear_combination K1
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 lf)
  obtain ⟨-, -, -, -, -, D1, D2⟩ := h
  rw [det3 h1 h2 h3, J0 _ e (Or.inl rfl), J0 _ g (Or.inr rfl)] at D1 D2
  rw [J1 e (Or.inl rfl), J1 g (Or.inr rfl), J1 e (Or.inl rfl), J1 g (Or.inr rfl)] at D2
  have : jac N K d l f f = -jac N K d (fun _ => 1) f f := by linarith
  rw [this] at D2
  nlinarith
end

/-- **Coincidences can be removed**, except in an autonomous species. -/
theorem uncoincide {N : Finset Rx} (hN : ∀ r ∈ N, IsRx r) {l : Fin 3 → ℝ} (hl : ∀ i, 0 < l i) (hne : l ≠ fun _ => 1) (h : BadS N l) : Apart N := by
  obtain ⟨K, d, p⟩ := h.pt hl
  by_cases a : l 0 = 1 <;> by_cases b : l 1 = 1 <;> by_cases c : l 2 = 1
  · exact absurd (funext fun i => by fin_cases i <;> [exact a; exact b; exact c]) hne
  · exact two_e hN p (e := 0) (f := 2) (g := 1) (by decide) (by decide) (by decide) a b c
  · exact two_e hN p (e := 0) (f := 1) (g := 2) (by decide) (by decide) (by decide) a c b
  · exact one_e p (e := 0) (f := 1) (g := 2) (by decide) (by decide) (by decide) a b c
  · exact two_e hN p (e := 1) (f := 0) (g := 2) (by decide) (by decide) (by decide) b c a
  · exact one_e p (e := 1) (f := 0) (g := 2) (by decide) (by decide) (by decide) b a c
  · exact one_e p (e := 2) (f := 0) (g := 1) (by decide) (by decide) (by decide) c a b
  · exact ⟨l, hl, h, Or.inl fun i => by fin_cases i <;> [exact a; exact b; exact c]⟩

end CSTR3.KB
