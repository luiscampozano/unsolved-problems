import CSTR3.Uncoin

/-!
# Networks with an autonomous species

* `aut_one`: if the states agree in an autonomous species `e` and, without `e`, the reactions that change the other species have at most one
  bimolecular reactant, the two determinants cannot be negative.
* `flat`: a network of two species (the third one does not appear), when the products of its bimolecular reactions have the right signs.
-/

namespace CSTR3.KB

open Finset

lemma lin_dmono {c : Cx} (h : size c ≤ 1) (x y : Fin 3 → ℝ) (j : Fin 3) : dmono y c j = dmono x c j := by
  obtain ⟨a, b, e⟩ := c
  simp only [size] at h
  have ha : a ≤ 1 := by omega
  have hb : b ≤ 1 := by omega
  have hc : e ≤ 1 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases e <;> first | (exfalso; omega) | (fin_cases j <;> simp [dmono])

lemma size_rem_le (e : Fin 3) (c : Cx) : size (rem e c) ≤ size c := by fin_cases e <;> simp [rem, size] <;> omega

theorem aut_one {N : Finset Rx} (hN : ∀ r ∈ N, IsRx r) {e : Fin 3} (ha : Aut N e) (c : Cx)
    (h1 : ∀ r ∈ N, (∃ i, i ≠ e ∧ dl r i ≠ 0) → size (rem e r.1) = 2 → rem e r.1 = c) {l : Fin 3 → ℝ} (le : l e = 1) (hl : l ≠ fun _ => 1) : ¬ BadS N l := by
  rintro ⟨K, u, d, hK, hu, hd, f1, f2, d1, d2⟩
  set P := jac N K d fun _ => 1 with hP
  set Q := jac N K d l with hQ
  -- row `e` is the same in both states and has only its diagonal entry
  have dz : ∀ (z : Fin 3 → ℝ) (c : Cx) (j : Fin 3), co c j = 0 → dmono z c j = 0 := fun z c j hc => by
    fin_cases j <;> simp only [co, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc <;> simp [dmono, hc]
  have R0 : ∀ z j, j ≠ e → jac N K d z e j = 0 := fun z j hj => by
    rw [jac, if_neg hj.symm, zero_add]
    refine sum_eq_zero fun r hr => ?_
    by_cases h : dl r e = 0
    · rw [h]; ring
    · rw [dz z r.1 j (ha r hr h j hj)]; ring
  have Re : P e e = Q e e := by
    simp only [hP, hQ, jac]; congr 1
    refine sum_congr rfl fun r hr => ?_
    by_cases h : dl r e = 0
    · rw [h]; ring
    · have a := ha r hr h
      have : dmono (fun _ => 1) r.1 e = dmono l r.1 e := by
        fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at a le ⊢
        · have x := a 1 (by decide); have y := a 2 (by decide); simp only [co, Matrix.cons_val_one, Matrix.cons_val] at x y; simp [dmono, x, y, le]
        · have x := a 0 (by decide); have y := a 2 (by decide); simp only [co, Matrix.cons_val_zero, Matrix.cons_val] at x y; simp [dmono, x, y, le]
        · have x := a 0 (by decide); have y := a 1 (by decide); simp only [co, Matrix.cons_val_zero, Matrix.cons_val_one] at x y; simp [dmono, x, y, le]
      rw [this]
  -- without the rest of column `e`
  set P' : Matrix (Fin 3) (Fin 3) ℝ := fun i j => if j = e ∧ i ≠ e then 0 else P i j with hP'
  set Q' : Matrix (Fin 3) (Fin 3) ℝ := fun i j => if j = e ∧ i ≠ e then 0 else Q i j with hQ'
  have eP : P.det = P'.det := det_inert e (fun j hj => R0 _ j hj) (fun j hj => by simp only [hP', hj, false_and, if_false]; exact R0 _ j hj) (by simp [hP'])
    fun i j hj => by simp [hP', hj]
  have eQ : Q.det = Q'.det := det_inert e (fun j hj => R0 _ j hj) (fun j hj => by simp only [hQ', hj, false_and, if_false]; exact R0 _ j hj) (by simp [hQ'])
    fun i j hj => by simp [hQ', hj]
  have := det_add_zero (P := P') (Q := Q') (v := fun j => l j - 1) (a := fun i => if i = e then 0 else ∑ r ∈ N, if size (rem e r.1) = 2 then K r * dl r i else 0)
    (b := fun j => if j = e then 0 else dmono l c j - dmono (fun _ => 1) c j)
    (fun h0 => hl (funext fun j => by have := congrFun h0 j; simp only [Pi.zero_apply] at this; linarith))
    (fun i => by
      have k := sum_jac_kill hN K u d (fun _ => 1) l i
      rw [f1, f2] at k
      rw [← (by ring : (2 : ℝ) * (0 - 0) = 0), ← k]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j = e
      · rw [hj, le]; ring
      · simp only [hP', hQ', hj, false_and, if_false]; rfl)
    (fun i j => by
      by_cases hi : i = e
      · by_cases hj : j = e
        · simp only [hP', hQ', hi, hj, ne_eq, not_true, and_false, if_false, if_true]; rw [Re]; ring
        · simp only [hP', hQ', hi, hj, false_and, if_false, if_true]
          have a := R0 (fun _ => 1) j hj; have b := R0 l j hj
          change Q e j - P e j = _
          rw [show Q e j = 0 from b, show P e j = 0 from a]; ring
      · by_cases hj : j = e
        · simp [hP', hQ', hi, hj]
        · simp only [hP', hQ', hj, hi, false_and, if_false]
          simp only [hP, hQ, jac, add_sub_add_left_eq_sub]
          rw [← sum_sub_distrib, sum_mul]
          refine sum_congr rfl fun r hr => ?_
          rw [← rem_dmono le r.1 hj, ← rem_dmono (z := fun _ => 1) rfl r.1 hj]
          by_cases h2 : size (rem e r.1) = 2
          · rw [if_pos h2]
            by_cases h3 : dl r i = 0
            · rw [h3]; ring
            · rw [h1 r hr ⟨i, hi, h3⟩ h2]; ring
          · have : size (rem e r.1) ≤ 1 := by have := size_rem_le e r.1; have := (hN r hr).1; omega
            rw [if_neg h2, lin_dmono this (fun _ => 1) l]; ring)
  linarith

/-- Coefficient of the plane determinant. -/
def crs (r s : Rx) (f g : Fin 3) : ℝ := dl r f * dl s g - dl r g * dl s f

theorem flat {N : Finset Rx} (hN : ∀ r ∈ N, IsRx r) {e f g : Fin 3} (h1 : e ≠ f) (h2 : e ≠ g) (h3 : f ≠ g) (hd0 : ∀ r ∈ N, dl r e = 0) (hc0 : ∀ r ∈ N, co r.1 e = 0)
    (H : ∀ r ∈ N, ∀ s ∈ N, (co r.1 f = 2 → co s.1 f = 1 ∧ co s.1 g = 1 → crs r s f g ≤ 0) ∧ (co r.1 f = 2 → co s.1 g = 2 → crs r s f g = 0) ∧
      (co r.1 f = 1 ∧ co r.1 g = 1 → co s.1 g = 2 → crs r s f g ≤ 0)) : ¬ Bistable N := by
  rintro ⟨K, u, d, x, y, hK, hu, hd, hx, hy, hxy, f1, f2, s1, s2⟩
  have d1 := s1.det_neg
  have d2 := s2.det_neg
  set P := jac N K d x with hP
  set Q := jac N K d y with hQ
  have F : ∀ z, field N K u d z e = u e - d e * z e := fun z => by
    rw [field, sum_eq_zero fun r hr => by rw [hd0 r hr, mul_zero], add_zero]
  have xe : x e = y e := by
    have a := f1 e; have b := f2 e; rw [F] at a b
    have : d e * (x e - y e) = 0 := by linear_combination b - a
    linarith [(mul_eq_zero.1 this).resolve_left (hd e).ne']
  have R : ∀ z j, jac N K d z e j = if e = j then -d e else 0 := fun z j => by
    rw [jac, sum_eq_zero fun r hr => by rw [hd0 r hr]; ring, add_zero]
  have Ree : ∀ z, jac N K d z e e = -d e := fun z => by rw [R, if_pos rfl]
  have Ref : ∀ z, jac N K d z e f = 0 := fun z => by rw [R, if_neg h1]
  have Reg : ∀ z, jac N K d z e g = 0 := fun z => by rw [R, if_neg h2]
  rw [det3 h1 h2 h3, hP, Ree, Ref, Reg] at d1
  rw [det3 h1 h2 h3, hQ, Ree, Ref, Reg] at d2
  have kf := sum_jac_kill hN K u d x y f
  have kg := sum_jac_kill hN K u d x y g
  rw [f1, f2, sum3 h1 h2 h3, xe] at kf kg
  -- the three classes of bimolecular reactants
  set v := y f - x f
  set w := y g - x g
  set X : Fin 3 → ℝ := fun i => ∑ r ∈ N, (if co r.1 f = 2 then K r else 0) * dl r i with hX
  set Y : Fin 3 → ℝ := fun i => ∑ r ∈ N, (if co r.1 f = 1 ∧ co r.1 g = 1 then K r else 0) * dl r i with hY
  set Z : Fin 3 → ℝ := fun i => ∑ r ∈ N, (if co r.1 g = 2 then K r else 0) * dl r i with hZ
  have D : ∀ i, Q i f - P i f = 2 * v * X i + w * Y i ∧ Q i g - P i g = v * Y i + 2 * w * Z i := fun i => by
    simp only [hP, hQ, jac, add_sub_add_left_eq_sub, hX, hY, hZ]
    simp only [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    have key : ∀ r ∈ N, (dmono y r.1 f - dmono x r.1 f = (if co r.1 f = 2 then 2 * v else 0) + (if co r.1 f = 1 ∧ co r.1 g = 1 then w else 0)) ∧
        (dmono y r.1 g - dmono x r.1 g = (if co r.1 f = 1 ∧ co r.1 g = 1 then v else 0) + (if co r.1 g = 2 then 2 * w else 0)) := fun r hr => by
      have a := hc0 r hr
      have b := (hN r hr).1
      obtain ⟨⟨p, q, s⟩, t⟩ := r
      simp only [size] at b
      have hp : p ≤ 2 := by omega
      have hq : q ≤ 2 := by omega
      have hs : s ≤ 2 := by omega
      fin_cases e <;> fin_cases f <;> fin_cases g <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | skip
      all_goals
        simp only [co, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at a
        subst a
        simp only [co, dmono, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, v, w]
        (try interval_cases p) <;> (try interval_cases q) <;> (try interval_cases s) <;> first | (exfalso; omega) | (norm_num; done) | (norm_num; ring_nf; try simp)
    constructor
    · refine sum_congr rfl fun r hr => ?_
      have := (key r hr).1
      rw [← mul_sub, ← sub_mul, this]; split <;> split <;> ring
    · refine sum_congr rfl fun r hr => ?_
      have := (key r hr).2
      rw [← mul_sub, ← sub_mul, this]; split <;> split <;> ring
  have cr : ∀ (α β : Rx → ℝ), (∑ r ∈ N, α r * dl r f) * (∑ s ∈ N, β s * dl s g) - (∑ r ∈ N, α r * dl r g) * (∑ s ∈ N, β s * dl s f) =
      ∑ r ∈ N, ∑ s ∈ N, α r * β s * crs r s f g := fun α β => by
    rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [← sum_sub_distrib]; exact sum_congr rfl fun s _ => by rw [crs]; ring
  have XY : X f * Y g - X g * Y f ≤ 0 := by
    simp only [hX, hY]; rw [cr]
    refine sum_nonpos fun r hr => sum_nonpos fun s hs => ?_
    split_ifs with a b
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (hK r hr) (hK s hs)).le ((H r hr s hs).1 a b)
    all_goals simp
  have XZ : X f * Z g - X g * Z f = 0 := by
    simp only [hX, hZ]; rw [cr]
    refine sum_eq_zero fun r hr => sum_eq_zero fun s hs => ?_
    split_ifs with a b
    · rw [(H r hr s hs).2.1 a b]; ring
    all_goals simp
  have YZ : Y f * Z g - Y g * Z f ≤ 0 := by
    simp only [hY, hZ]; rw [cr]
    refine sum_nonpos fun r hr => sum_nonpos fun s hs => ?_
    split_ifs with a b
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (hK r hr) (hK s hs)).le ((H r hr s hs).2.2 a b)
    all_goals simp
  obtain ⟨D1, D2⟩ := D f
  obtain ⟨D3, D4⟩ := D g
  -- the sum of the two matrices is singular
  have S : (P f f + Q f f) * (P g g + Q g g) - (P f g + Q f g) * (P g f + Q g f) = 0 := by
    have a : (P f f + Q f f) * v + (P f g + Q f g) * w = 0 := by linear_combination kf
    have b : (P g f + Q g f) * v + (P g g + Q g g) * w = 0 := by linear_combination kg
    have nz : v ≠ 0 ∨ w ≠ 0 := by
      by_contra hc; push Not at hc
      refine hxy (funext fun i => ?_)
      rcases all3 h1 h2 h3 i with rfl | rfl | rfl <;> [exact xe; linarith [hc.1]; linarith [hc.2]]
    rcases nz with h | h
    · refine (mul_eq_zero.1 (?_ : _ * v = 0)).resolve_right h; linear_combination (P g g + Q g g) * a - (P f g + Q f g) * b
    · refine (mul_eq_zero.1 (?_ : _ * w = 0)).resolve_right h; linear_combination (P f f + Q f f) * b - (P g f + Q g f) * a
  have T : 2 * ((P f f * P g g - P f g * P g f) + (Q f f * Q g g - Q f g * Q g f)) = (Q f f - P f f) * (Q g g - P g g) - (Q f g - P f g) * (Q g f - P g f) := by
    linear_combination S
  rw [D1, D2, D3, D4] at T
  have T2 : (2 * v * X f + w * Y f) * (v * Y g + 2 * w * Z g) - (v * Y f + 2 * w * Z f) * (2 * v * X g + w * Y g) =
      2 * v ^ 2 * (X f * Y g - X g * Y f) + 4 * v * w * (X f * Z g - X g * Z f) + 2 * w ^ 2 * (Y f * Z g - Y g * Z f) := by ring
  rw [T2, XZ] at T
  have t1 : 2 * v ^ 2 * (X f * Y g - X g * Y f) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) XY
  have t2 : 2 * w ^ 2 * (Y f * Z g - Y g * Z f) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) YZ
  have q1 : 0 < P f f * P g g - P f g * P g f := by
    by_contra hc; push Not at hc; have := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (hd e).le) hc; simp only [hP] at this; linarith
  have q2 : 0 < Q f f * Q g g - Q f g * Q g f := by
    by_contra hc; push Not at hc; have := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (hd e).le) hc; simp only [hQ] at this; linarith
  linarith

end CSTR3.KB
