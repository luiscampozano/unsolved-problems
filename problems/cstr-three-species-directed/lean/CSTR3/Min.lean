import CSTR3.Main
import CSTR3.MinChk

/-! # The atoms are minimal, and no two of them are equivalent -/

namespace CSTR3

def orM (i : ℕ) : ℕ := getM orP i

lemma beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => by rw [h]; exact Nat.beq_refl b⟩

lemma sub_iff (a b : ℕ) : b &&& a = a ↔ ∀ j, a.testBit j = true → b.testBit j = true := by
  constructor
  · intro h j hj
    have := congrArg (fun x => Nat.testBit x j) h
    simp only [Nat.testBit_and, hj, Bool.and_true] at this
    exact this
  · intro h
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_and]
    have := h j
    cases h1 : a.testBit j <;> simp_all

lemma rec_or {b t : Bool} (h : (Bool.rec true t b : Bool) = true) : b = false ∨ t = true := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr h

lemma up1 {i : ℕ} (hi : i < 2048) (b : ℕ) (hb : b < 2) (j : ℕ) (h : (orM (2 * i + b)).testBit j = true) :
    (orM i).testBit j = true := by
  have := allR_spec _ _ _ or_ok i (Nat.zero_le _) (by norm_num; exact hi)
  simp only [orChk, fM_eq, gm_eq, beq_iff] at this
  have := (sub_iff (orM (2 * i) ||| orM (2 * i + 1)) (orM i)).1 (by rw [Nat.and_comm]; exact this) j
  apply this
  rw [Nat.testBit_or, Bool.or_eq_true]
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · exact Or.inl h
  · exact Or.inr h

lemma halve (i d t : ℕ) (ht : t < 2 ^ (d + 1)) : ∃ b m, b < 2 ∧ m < 2 ^ d ∧ i * 2 ^ (d + 1) + t = (2 * i + b) * 2 ^ d + m := by
  have p : 0 < 2 ^ d := by positivity
  refine ⟨t / 2 ^ d, t % 2 ^ d, ?_, Nat.mod_lt _ p, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul p]; rw [pow_succ] at ht; linarith
  · have := Nat.div_add_mod t (2 ^ d); rw [pow_succ]; linear_combination -this

lemma up : ∀ (d i t : ℕ), t < 2 ^ d → i * 2 ^ d + t < 4096 → 0 < i → ∀ j, (orM (i * 2 ^ d + t)).testBit j = true →
    (orM i).testBit j = true := by
  intro d
  induction d with
  | zero => intro i t ht _ _ j h; have : t = 0 := by simpa using ht
            subst this; simpa using h
  | succ d ih =>
    intro i t ht hlt hi j h
    have p : 0 < 2 ^ d := by positivity
    obtain ⟨b, m, hb, hm, e⟩ := halve i d t ht
    rw [e] at h hlt
    have h1 := ih _ _ hm hlt (by omega) j h
    refine up1 ?_ _ hb j h1
    have : 2 * i + b ≤ (2 * i + b) * 2 ^ d := Nat.le_mul_of_pos_right _ p
    omega

lemma srch_spec (c y : ℕ) : ∀ (d i : ℕ), srch c y d i = true → 0 < i → ∀ t < 2 ^ d, i * 2 ^ d + t < 4096 →
    (∀ j, y.testBit j = true → (orM (i * 2 ^ d + t)).testBit j = true) → orM (i * 2 ^ d + t) = y ∧ c = i * 2 ^ d + t := by
  intro d
  induction d with
  | zero =>
    intro i h _ t ht _ hs
    have : t = 0 := by simpa using ht
    subst this
    simp only [pow_zero, mul_one, add_zero] at hs ⊢
    simp only [srch, fM_eq, gm_eq] at h
    rcases rec_or h with h | h
    · exact absurd ((beq_iff _ _).2 ((sub_iff _ _).2 hs)) fun h2 => Bool.false_ne_true (h.symm.trans h2)
    · have h := rec_and h
      exact ⟨(beq_iff _ _).1 h.1, (beq_iff _ _).1 h.2⟩
  | succ d ih =>
    intro i h hi t ht hlt hs
    have hup := up (d + 1) i t ht hlt hi
    have p : 0 < 2 ^ d := by positivity
    obtain ⟨b, m, hb, hm, e⟩ := halve i d t ht
    simp only [srch, fM_eq, gm_eq] at h
    rcases rec_or h with h | h
    · exact absurd ((beq_iff _ _).2 ((sub_iff _ _).2 fun j hj => hup j (hs j hj))) fun h2 => Bool.false_ne_true (h.symm.trans h2)
    · have h := rec_and h
      rw [e] at hs hlt ⊢
      refine ih _ ?_ (by omega) _ hm hlt hs
      rcases (by omega : b = 0 ∨ b = 1) with h0 | h0 <;> rw [h0]
      · exact h.1
      · exact h.2

theorem min_ok {a : ℕ} (ha : a < nImgs) : minChk a = true := by
  have ha' : a < 7752 := ha
  rcases lt_or_ge a 2048 with h | h
  · exact allR_spec _ _ _ min_ok0 a (Nat.zero_le _) (by norm_num; exact h)
  rcases lt_or_ge a 4096 with h1 | h1
  · exact allR_spec _ _ _ min_ok1 a h (by norm_num; exact h1)
  rcases lt_or_ge a 6144 with h2 | h2
  · exact allR_spec _ _ _ min_ok2 a h1 (by norm_num; exact h2)
  · exact allR_spec _ _ _ min_ok3 a h2 (by norm_num; omega)

lemma leaf_eq {q : ℕ} (h : q < nAtoms) : orM (2048 + q) = getM atomsP q := by
  have := leaf_ok q h; rwa [gm_eq, gm_eq] at this

theorem pTab_surj : ∀ s < 6, ∀ j < 84, ∃ r < 84, nthD (pTab.getD s []) r = j := by decide +kernel
theorem pTab_lt : ∀ s < 6, ∀ r < 84, nthD (pTab.getD s []) r < 84 := by decide +kernel
theorem perms_all (s : Equiv.Perm (Fin 3)) : ∃ i < 6, perms.getD i 1 = s := by
  have key : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
      ∃ i < 6, perms.getD i 1 0 = a ∧ perms.getD i 1 1 = b ∧ perms.getD i 1 2 = c := by decide +kernel
  obtain ⟨i, hi, h0, h1, h2⟩ := key (s 0) (s 1) (s 2) (fun h => absurd (s.injective h) (by decide))
    (fun h => absurd (s.injective h) (by decide)) (fun h => absurd (s.injective h) (by decide))
  refine ⟨i, hi, Equiv.ext fun j => ?_⟩
  fin_cases j <;> [exact h0; exact h1; exact h2]

lemma rxi_inj {i j : ℕ} (hi : i < 84) (hj : j < 84) (h : rxi i = rxi j) : i = j := by
  have L : rx.length = 84 := rx_length.1
  have e : ∀ k (hk : k < 84), rxi k = rx[k]'(by rw [L]; exact hk) := fun k hk => by
    simp only [rxi]; exact List.getD_eq_getElem _ _ (by rw [L]; exact hk)
  rw [e i hi, e j hj] at h
  exact (List.Nodup.getElem_inj_iff rx_length.2).1 h

/-- The reactions of atom number `q`, as a network. -/
def atomN (q : ℕ) : Finset Rx := (atom q).toFinset

lemma mem_atomN {q i : ℕ} (hi : i < 84) : rxi i ∈ atomN q ↔ (getM atomsP q).testBit i = true := by
  simp only [atomN, List.mem_toFinset, atom, List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨j, ⟨hj, hb⟩, e⟩; rwa [← rxi_inj hj hi e]
  · intro h; exact ⟨i, ⟨hi, h⟩, rfl⟩

lemma atomN_rx {q : ℕ} {r : Rx} (h : r ∈ atomN q) : ∃ i < 84, rxi i = r := by
  simp only [atomN, List.mem_toFinset, atom, List.mem_map, List.mem_filter, List.mem_range] at h
  obtain ⟨j, ⟨hj, _⟩, e⟩ := h; exact ⟨j, hj, e⟩

/-- If atom `q` contains a permuted copy of atom `q'`, then `q' = q` and the copy is the whole atom. -/
theorem atom_in_atom {q q' : ℕ} (hq : q < nAtoms) (hq' : q' < nAtoms) (s : Equiv.Perm (Fin 3))
    (h : (atomN q').image (pmr s) ⊆ atomN q) : q' = q ∧ (atomN q').image (pmr s) = atomN q := by
  obtain ⟨t, ht, rfl⟩ := perms_all s
  have hq2 : q < 1292 := hq
  have hq3 : q' < 1292 := hq'
  have ha : 6 * q' + t < nImgs := by show 6 * q' + t < 7752; omega
  have M := min_ok ha
  have d1 : (6 * q' + t) / 6 = q' := by omega
  have d2 : (6 * q' + t) % 6 = t := by omega
  simp only [minChk, fM_eq, gm_eq, d1, Bool.or_eq_true, Bool.not_eq_true'] at M
  have M2 := M.resolve_left (by rw [(by rw [Nat.blt_eq]; exact ha : Nat.blt (6 * q' + t) nImgs = true)]; decide)
  have M1 : ∀ r < 84, (getM atomsP q').testBit r = (getM imgP (6 * q' + t)).testBit (nthD (pTab.getD t []) r) := fun r hr => by
    have := img_bits ha r hr
    rwa [d1, d2] at this
  have key : ∀ j < 84, (getM imgP (6 * q' + t)).testBit j = true ↔ rxi j ∈ (atomN q').image (pmr (perms.getD t 1)) := by
    intro j hj
    obtain ⟨r, hr, e⟩ := pTab_surj t ht j hj
    rw [← e, ← M1 r hr, pTab_ok t ht r hr, ← mem_atomN hr, Finset.mem_image]
    constructor
    · intro h; exact ⟨_, h, rfl⟩
    · rintro ⟨r0, h0, e0⟩; rwa [← pmr_inj _ e0]
  have S := srch_spec _ _ 11 1 M2 one_pos q (by norm_num; omega) (by norm_num; omega) (fun j hj => by
    have hj84 := getM_lt hj
    rw [show 1 * 2 ^ 11 + q = 2048 + q by norm_num, leaf_eq hq, ← mem_atomN hj84]
    exact h ((key j hj84).1 hj))
  rw [show 1 * 2 ^ 11 + q = 2048 + q by norm_num, leaf_eq hq] at S
  refine ⟨by omega, Finset.Subset.antisymm h fun r hr => ?_⟩
  obtain ⟨i, hi, rfl⟩ := atomN_rx hr
  rw [← key i hi, ← S.1]
  exact (mem_atomN hi).1 hr

lemma atomN_isRx {q : ℕ} : ∀ r ∈ atomN q, IsRx r := fun r h => (isRx_iff r).2 (atomN_rx h)

lemma hasAtom_iff {N : Finset Rx} : HasAtom N ↔ ∃ q < nAtoms, ∃ s, (atomN q).image (pmr s) ⊆ N := by
  simp only [HasAtom, Finset.image_subset_iff, atomN, List.mem_toFinset]

/-- **Every atom is multistationary.** -/
theorem atom_ms {q : ℕ} (hq : q < nAtoms) : MS (atomN q) :=
  ms_of_hasAtom (hasAtom_iff.2 ⟨q, hq, 1, by intro r hr; obtain ⟨a, h, rfl⟩ := Finset.mem_image.1 hr; rwa [pmr_one]⟩)

/-- **Every atom is minimal**: without any of its reactions there is at most one steady state. -/
theorem atom_minimal {q : ℕ} (hq : q < nAtoms) {N : Finset Rx} (h : N ⊂ atomN q) : ¬ MS N := by
  intro hm
  obtain ⟨q', hq', s, hs⟩ := hasAtom_iff.1 ((classification fun r hr => atomN_isRx r (h.1 hr)).1 hm)
  have := (atom_in_atom hq hq' s (hs.trans h.1)).2
  exact h.2 (this ▸ hs)

/-- **No two atoms are equivalent.** -/
theorem atom_distinct {q q' : ℕ} (hq : q < nAtoms) (hq' : q' < nAtoms) (s : Equiv.Perm (Fin 3))
    (h : (atomN q').image (pmr s) = atomN q) : q' = q := (atom_in_atom hq hq' s h.subset).1

/-- **The minimal multistationary networks are exactly the atoms**, up to a permutation of the species. -/
theorem minimal_iff {N : Finset Rx} (hN : ∀ r ∈ N, IsRx r) :
    (MS N ∧ ∀ N' ⊂ N, ¬ MS N') ↔ ∃ q < nAtoms, ∃ s, (atomN q).image (pmr s) = N := by
  have img : ∀ {q}, q < nAtoms → ∀ s, MS ((atomN q).image (pmr s)) := fun hq s =>
    ms_of_hasAtom (hasAtom_iff.2 ⟨_, hq, s, Finset.Subset.refl _⟩)
  constructor
  · rintro ⟨h, hm⟩
    obtain ⟨q, hq, s, hs⟩ := hasAtom_iff.1 ((classification hN).1 h)
    refine ⟨q, hq, s, ?_⟩
    by_contra hne
    exact hm _ (Finset.ssubset_iff_subset_ne.2 ⟨hs, hne⟩) (img hq s)
  · rintro ⟨q, hq, s, rfl⟩
    refine ⟨img hq s, fun N' hs hm => ?_⟩
    obtain ⟨q', hq', s', h'⟩ := hasAtom_iff.1 ((classification fun r hr => hN r (hs.1 hr)).1 hm)
    have back : ∀ (M : Finset Rx) (a b : Equiv.Perm (Fin 3)), (M.image (pmr a)).image (pmr b) = M.image (pmr (a * b)) :=
      fun M a b => by rw [Finset.image_image]; exact Finset.image_congr fun r _ => pmr_pmr b a r
    have h1 : (atomN q').image (pmr (s' * s⁻¹)) ⊆ atomN q := by
      rw [← back]
      refine (Finset.image_subset_image (h'.trans hs.1)).trans ?_
      rw [back, mul_inv_cancel]
      intro r hr; obtain ⟨a, h, rfl⟩ := Finset.mem_image.1 hr; rwa [pmr_one]
    have h2 := (atom_in_atom hq hq' _ h1).2
    have h3 : (atomN q').image (pmr s') = (atomN q).image (pmr s) := by
      rw [← h2, back]; simp
    exact hs.2 (h3 ▸ h')

/-- Number of atoms with 1, 2, 3, 4, 5, 6 reactions. -/
theorem size_table : (List.range 6).map (fun n => ((List.range nAtoms).filter fun q => (atom q).length == n + 1).length) =
    [0, 22, 397, 515, 358, 0] := by decide +kernel

end CSTR3
