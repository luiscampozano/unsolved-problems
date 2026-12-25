import CSTR3.CaseTree
import CSTR3.NoBist

/-!
# From two stable states to the checker

`Bad N l`: in units where one state is `(1,1,1)` and the other is `l`, both Jacobian determinants are negative.  A bistable network has
such an `l ≠ 1` (`bad_of_bistable`), and a checked certificate excludes the ratios `l` of an open cone (`not_bad_of_chk`).
-/

namespace CSTR3.KB

open Finset

def Bad (N : Finset Rx) (l : Fin 3 → ℝ) : Prop :=
  ∃ (K : Rx → ℝ) (u d : Fin 3 → ℝ), (∀ r ∈ N, 0 < K r) ∧ (∀ i, 0 < u i) ∧ (∀ i, 0 < d i) ∧
    (∀ i, sA N K l i = d i * (l i - 1)) ∧ (∀ i, sB N K l i = u i * (l i - 1)) ∧ (jac N K d fun _ => 1).det < 0 ∧ (jac N K d l).det < 0

lemma Bad.two {N : Finset Rx} {l : Fin 3 → ℝ} (h : Bad N l) : Two N l := by
  obtain ⟨K, u, d, h1, h2, h3, h4, h5, _⟩ := h; exact ⟨K, u, d, h1, h2, h3, h4, h5⟩

/-- A network of the checker: list of reactions and tree of cases. -/
structure NetD where
  rl : List ℕ
  T : Tr

def rs (rl : List ℕ) (a : ℕ) : Rx := rxi (rl.getD a 0)
def sgn (s : List ℤ) (i : ℕ) : ℤ := s.getD i 1

def sgOK (R s : List ℤ) : Bool := (List.range 3).all fun i =>
  (decide (sgn s i = 1) && ((List.range 3).all fun h => decide (0 ≤ rg R h i)) && (List.range 3).any fun h => decide (0 < rg R h i)) ||
  (decide (sgn s i = -1) && ((List.range 3).all fun h => decide (rg R h i ≤ 0)) && (List.range 3).any fun h => decide (rg R h i < 0))

def chkNet (R s : List ℤ) (nn gl : ℕ) (gT : ℕ → P3) (x : NetD) : Bool :=
  decide x.rl.Nodup && (x.rl.all fun i => Nat.blt i 84) && fN x.rl.length fun n =>
  wT (fun y => hP nn (rs x.rl) (sgn s) n (y / n) (y % n)) (fun hT =>
    wT (fun y => jP nn (rs x.rl) (y / n / 9) (y / n / 3 % 3) (y / n % 3) (y % n)) (fun jT =>
      chkTr R nn n gl (sgn s 0 * sgn s 1 * sgn s 2) hT jT gT x.T []) (18 * n) []) ((n + 6) * n) []

def chkCh (R s : List ℤ) (nn : ℕ) (G : List ℕ) (nets : List NetD) : Bool :=
  sgOK R s && (G.all fun f => dirOK R (dc f)) &&
    wT (fun i => lP nn nn (dc (G.getD i 0))) (fun gT => nets.all (chkNet R s nn G.length gT)) G.length []

lemma L3_fin (l : Fin 3 → ℝ) (i : Fin 3) : L3 (l 0) (l 1) (l 2) i.val = l i := by fin_cases i <;> rfl
lemma cn_fin (a : Cx) (i : Fin 3) : cn a i.val = co a i := by fin_cases i <;> rfl
lemma dz_fin (r : Rx) (i : Fin 3) : ((dz r i.val : ℤ) : ℝ) = dl r i := by simp [dz, dl, cn_fin]
lemma mo_fin (l : Fin 3 → ℝ) (a : Cx) : mo (l 0) (l 1) (l 2) a = mono l a := by simp [mo, mono, Fin.prod_univ_three, co]
lemma dmR_fin (l : Fin 3 → ℝ) (x : ℕ) (a : Cx) (j : Fin 3) :
    dmR (l 0) (l 1) (l 2) x a j.val = dmono (if x = 0 then fun _ => 1 else l) a j := by
  unfold dmR
  split
  · fin_cases j <;> simp [mo, dmono, cn]
  · fin_cases j <;> simp [mo, dmono, cn, low] <;> ring

lemma sum_list {rl : List ℕ} (h1 : rl.Nodup) (h2 : ∀ i ∈ rl, i < 84) (f : Rx → ℝ) :
    ∑ r ∈ (rl.map rxi).toFinset, f r = ∑ a ∈ range rl.length, f (rs rl a) := by
  have nd : (rl.map rxi).Nodup := List.Nodup.map_on (fun a ha b hb h => rxi_inj (h2 a ha) (h2 b hb) h) h1
  rw [List.sum_toFinset _ nd, List.map_map, Finset.sum_range, ← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i h3 h4 => ?_
  simp only [List.getElem_map, List.getElem_ofFn, Function.comp, rs]
  rw [List.getD_eq_getElem _ _ (by simpa using h3)]

lemma d3_det {M : ℕ → ℕ → ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ} {v : Fin 3 → ℝ} (h : ∀ i j : Fin 3, M i.val j.val = v i * J i j) :
    d3 M = v 0 * v 1 * v 2 * J.det := by
  have e : ∀ i j : Fin 3, M i.val j.val = v i * J i j := h
  have := e 0 0; have := e 0 1; have := e 0 2; have := e 1 0; have := e 1 1; have := e 1 2; have := e 2 0; have := e 2 1; have := e 2 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at *
  rw [d3, Matrix.det_fin_three]
  simp only [*]; ring

theorem not_bad_of_chk {R s : List ℤ} {nn : ℕ} {G : List ℕ} {nets : List NetD} (h : chkCh R s nn G nets = true) {x : NetD} (hx : x ∈ nets)
    {l : Fin 3 → ℝ} {c : ℕ → ℝ} (hc : ∀ h, 0 < c h) (hl : ∀ i : Fin 3, l i = lR R c i.val) : ¬ Bad (x.rl.map rxi).toFinset l := by
  rintro ⟨K, u, d, hK, hu, hd, hA, hB, h1, h2⟩
  simp only [chkCh, Bool.and_eq_true, wT_eq, List.all_eq_true] at h
  obtain ⟨⟨hs, hG⟩, hn⟩ := h
  have hN := hn x hx
  simp only [chkNet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.blt_eq, wT_eq, fN_eq] at hN
  obtain ⟨⟨nd, b84⟩, hT⟩ := hN
  set n := x.rl.length with hnd
  set w : ℕ → ℝ := fun a => K (rs x.rl a) with hw
  have S := fun f => sum_list nd b84 f
  have e0 : lR R c 0 = l 0 := (hl 0).symm
  have e1 : lR R c 1 = l 1 := (hl 1).symm
  have e2 : lR R c 2 = l 2 := (hl 2).symm
  have K0 : ∀ a < n, 0 < w a := fun a ha => hK _ (by
    rw [List.mem_toFinset]; refine List.mem_map.2 ⟨x.rl.getD a 0, ?_, rfl⟩
    rw [List.getD_eq_getElem _ _ ha]; exact List.getElem_mem _)
  have sg : ∀ i : Fin 3, 0 < (sgn s i.val : ℝ) * (l i - 1) := fun i => by
    have := (List.all_eq_true.1 hs) i.val (List.mem_range.2 i.2)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, List.mem_range] at this
    have L := hl i
    rw [lR] at L
    rcases this with ⟨⟨a1, a2⟩, h, h3, a3⟩ | ⟨⟨a1, a2⟩, h, h3, a3⟩
    · have p0 : (0 : ℝ) ≤ c 0 * rg R 0 i.val := mul_nonneg (hc 0).le (by exact_mod_cast a2 0 (by norm_num))
      have p1 : (0 : ℝ) ≤ c 1 * rg R 1 i.val := mul_nonneg (hc 1).le (by exact_mod_cast a2 1 (by norm_num))
      have p2 : (0 : ℝ) ≤ c 2 * rg R 2 i.val := mul_nonneg (hc 2).le (by exact_mod_cast a2 2 (by norm_num))
      have p3 : (0 : ℝ) < c h * rg R h i.val := mul_pos (hc h) (by exact_mod_cast a3)
      have : 0 < c 0 * rg R 0 i.val + c 1 * rg R 1 i.val + c 2 * rg R 2 i.val := by interval_cases h <;> linarith
      have := Real.one_lt_exp_iff.2 this
      rw [← L] at this
      rw [a1]; push_cast; linarith
    · have p0 : c 0 * rg R 0 i.val ≤ (0 : ℝ) := mul_nonpos_of_nonneg_of_nonpos (hc 0).le (by exact_mod_cast a2 0 (by norm_num))
      have p1 : c 1 * rg R 1 i.val ≤ (0 : ℝ) := mul_nonpos_of_nonneg_of_nonpos (hc 1).le (by exact_mod_cast a2 1 (by norm_num))
      have p2 : c 2 * rg R 2 i.val ≤ (0 : ℝ) := mul_nonpos_of_nonneg_of_nonpos (hc 2).le (by exact_mod_cast a2 2 (by norm_num))
      have p3 : c h * rg R h i.val < (0 : ℝ) := mul_neg_of_pos_of_neg (hc h) (by exact_mod_cast a3)
      have : c 0 * rg R 0 i.val + c 1 * rg R 1 i.val + c 2 * rg R 2 i.val < 0 := by interval_cases h <;> linarith
      have := (Real.exp_lt_one_iff).2 this
      rw [← L] at this
      rw [a1]; push_cast; linarith
  have eA : ∀ i : Fin 3, ∑ a ∈ range n, ((sgn s i.val * dz (rs x.rl a) i.val : ℤ) : ℝ) * (mo (l 0) (l 1) (l 2) (rs x.rl a).1 - 1) * w a =
      (sgn s i.val : ℝ) * (l i - 1) * d i := fun i => by
    have := hA i
    rw [sA, S] at this
    rw [mul_assoc, mul_comm (l i - 1), ← this, mul_sum]
    exact sum_congr rfl fun a _ => by rw [mo_fin]; push_cast; rw [dz_fin]; ring
  have eB : ∀ i : Fin 3, ∑ a ∈ range n, ((sgn s i.val * dz (rs x.rl a) i.val : ℤ) : ℝ) * (mo (l 0) (l 1) (l 2) (rs x.rl a).1 - L3 (l 0) (l 1) (l 2) i.val) * w a =
      (sgn s i.val : ℝ) * (l i - 1) * u i := fun i => by
    have := hB i
    rw [sB, S] at this
    rw [mul_assoc, mul_comm (l i - 1), ← this, mul_sum]
    exact sum_congr rfl fun a _ => by rw [mo_fin, L3_fin]; push_cast; rw [dz_fin]; ring
  have n0 : 0 < n ∨ n = 0 := by omega
  have main := chkTr_sound (R := R) (c := c) (nn := nn) (n := n) (gl := G.length) (rs := rs x.rl) (s := sgn s) (w := w)
    (gv := fun i => if i < G.length then tv (lR R c 0) (lR R c 1) (lR R c 2) (dc (G.getD i 0)) else 0) hc ?_ ?_ ?_ ?_ ?_ ?_ x.T [] (fun i => by simp [tv]) hT
  · rw [e0, e1, e2] at main
    have M : ∀ y (i j : Fin 3), ∑ a ∈ range n, w a * jR (l 0) (l 1) (l 2) (rs x.rl) y i.val j.val a =
        (l i - 1) * jac (x.rl.map rxi).toFinset K d (if y = 0 then fun _ => 1 else l) i j := fun y i j => by
      have := hA i
      rw [sA, S] at this
      rw [jac, S, mul_add, mul_sum]
      have e3 : (l i - 1) * (if i = j then -d i else 0) = if i = j then -∑ a ∈ range n, K (rs x.rl a) * dl (rs x.rl a) i * (mono l (rs x.rl a).1 - 1) else 0 := by
        split
        · rw [this]; ring
        · ring
      rw [e3]
      by_cases hij : i = j
      · rw [if_pos hij, ← sum_neg_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun a _ => ?_
        rw [jR, dz_fin, dmR_fin, L3_fin, mo_fin, if_pos (congrArg Fin.val hij)]; ring
      · rw [if_neg hij, zero_add]
        refine sum_congr rfl fun a _ => ?_
        rw [jR, dz_fin, dmR_fin, L3_fin, if_neg (fun h => hij (Fin.ext h))]; ring
    rw [d3_det (v := fun i => l i - 1) (M 0), d3_det (v := fun i => l i - 1) (M 1)] at main
    simp only [if_true, one_ne_zero, if_false] at main
    have pp := mul_pos (mul_pos (sg 0) (sg 1)) (sg 2)
    have : (0 : ℝ) ≤ ((sgn s 0 : ℝ) * (l 0 - 1) * ((sgn s 1 : ℝ) * (l 1 - 1)) * ((sgn s 2 : ℝ) * (l 2 - 1))) *
        ((jac (x.rl.map rxi).toFinset K d fun _ => 1).det + (jac (x.rl.map rxi).toFinset K d l).det) := by
      refine le_trans main (le_of_eq ?_); push_cast; ring
    have := (mul_nonneg_iff_of_pos_left pp).1 this
    linarith
  · intro t ht a ha
    rw [cut, if_pos (lt1 ht ha)]
    obtain ⟨u1, u2⟩ := dm1 (x := t) ha
    rw [u1, u2]; exact rep_hP _ _ _ _ _
  · intro y hy i hi j hj a ha
    rw [cut, if_pos (lt1 (X := 18) (by omega) ha)]
    obtain ⟨u1, u2⟩ := dm1 (x := (y * 3 + i) * 3 + j) ha
    rw [u1, u2, show ((y * 3 + i) * 3 + j) / 9 = y by omega, show ((y * 3 + i) * 3 + j) / 3 % 3 = i by omega, show ((y * 3 + i) * 3 + j) % 3 = j by omega]
    exact rep_jP _ _ _ _ _
  · intro i
    unfold cut
    split <;> [exact rep_lP _; exact Rep.zero]
  · intro i
    show 0 ≤ if i < G.length then _ else _
    split
    · rename_i hi; exact (dir_sound hc (hG _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _))).le
    · exact le_rfl
  · intro i hi
    show 0 < if i < G.length then _ else _
    rw [if_pos hi]; exact dir_sound hc (hG _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _))
  · intro t ht
    rw [e0, e1, e2]
    by_cases t1 : t < n
    · simp only [hR, if_pos t1, ite_mul, one_mul, zero_mul]
      rw [sum_ite_eq, if_pos (mem_range.2 t1)]; exact K0 t t1
    · by_cases t2 : t < n + 3
      · simp only [hR, if_neg t1, if_pos t2]
        have := eA ⟨t - n, by omega⟩
        simp only at this
        rw [this]; exact mul_pos (sg ⟨t - n, by omega⟩) (hd _)
      · simp only [hR, if_neg t1, if_neg t2]
        have := eB ⟨t - n - 3, by omega⟩
        simp only at this
        rw [this]; exact mul_pos (sg ⟨t - n - 3, by omega⟩) (hu _)

end CSTR3.KB
