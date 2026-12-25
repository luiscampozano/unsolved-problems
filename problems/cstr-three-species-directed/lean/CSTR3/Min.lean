import CSTR3.Main
import CSTR3.OrData

/-!
# The atoms are minimal, and no two of them are equivalent

`orP` is a binary tree over the atoms (node `i` has children `2 i`, `2 i + 1`; the leaf of atom `q` is `2048 + q`); each
node holds the union of its leaves.  It is only a way to search fast for the atoms that contain a given image.
-/

namespace CSTR3

def orM (i : ℕ) : ℕ := getM orP i

/-- Unions are correct. -/
def orChk (i : ℕ) : Bool :=
  fN (orM (2 * i) ||| orM (2 * i + 1)) fun x => Nat.beq (x &&& orM i) x

theorem or_ok : allR orChk 11 0 = true := by decide +kernel
theorem leaf_ok : ∀ q < nAtoms, orM (2048 + q) = getM atomsP q := by decide +kernel

/-- Below node `i`, at depth `d`, only leaf `c` contains `y`, and it is equal to `y`. -/
def srch (c y : ℕ) : ℕ → ℕ → Bool
  | 0, i => fN (orM i) fun o => !Nat.beq (o &&& y) y || (Nat.beq o y && Nat.beq c i)
  | d + 1, i => fN (orM i) fun o => !Nat.beq (o &&& y) y || (srch c y d (2 * i) && srch c y d (2 * i + 1))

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

lemma up1 {i : ℕ} (hi : i < 2048) (b : ℕ) (hb : b < 2) (j : ℕ) (h : (orM (2 * i + b)).testBit j = true) :
    (orM i).testBit j = true := by
  have := allR_spec _ _ _ or_ok i (Nat.zero_le _) (by norm_num; exact hi)
  simp only [orChk, fN_eq, beq_iff] at this
  have := (sub_iff (orM (2 * i) ||| orM (2 * i + 1)) (orM i)).1 (by rw [Nat.and_comm]; exact this) j
  apply this
  rw [Nat.testBit_or, Bool.or_eq_true]
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · exact Or.inl h
  · exact Or.inr h

lemma up : ∀ (d i t : ℕ), t < 2 ^ d → i * 2 ^ d + t < 4096 → 0 < i → ∀ j, (orM (i * 2 ^ d + t)).testBit j = true →
    (orM i).testBit j = true := by
  intro d
  induction d with
  | zero => intro i t ht _ _ j h; have : t = 0 := by simpa using ht
            subst this; simpa using h
  | succ d ih =>
    intro i t ht hlt hi j h
    have p : 0 < 2 ^ d := by positivity
    have e : i * 2 ^ (d + 1) + t = (2 * i + t / 2 ^ d) * 2 ^ d + t % 2 ^ d := by
      have := Nat.div_add_mod t (2 ^ d); rw [pow_succ]; linear_combination -this
    have hb : t / 2 ^ d < 2 := by rw [Nat.div_lt_iff_lt_mul p]; rw [pow_succ] at ht; linarith
    rw [e] at h hlt
    have h1 := ih _ _ (Nat.mod_lt _ p) hlt (by omega) j h
    refine up1 ?_ _ hb j h1
    have : 2 * i + t / 2 ^ d ≤ (2 * i + t / 2 ^ d) * 2 ^ d := Nat.le_mul_of_pos_right _ p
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
    simp only [srch, fN_eq, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff] at h
    rcases h with h | h
    · exact absurd ((beq_iff _ _).2 ((sub_iff _ _).2 hs)) (by rw [h]; decide)
    · exact h
  | succ d ih =>
    intro i h hi t ht hlt hs
    have hup := up (d + 1) i t ht hlt hi
    have p : 0 < 2 ^ d := by positivity
    have e : i * 2 ^ (d + 1) + t = (2 * i + t / 2 ^ d) * 2 ^ d + t % 2 ^ d := by
      have := Nat.div_add_mod t (2 ^ d); rw [pow_succ]; linear_combination -this
    have hb : t / 2 ^ d < 2 := by rw [Nat.div_lt_iff_lt_mul p]; rw [pow_succ] at ht; linarith
    simp only [srch, fN_eq, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at h
    rcases h with h | h
    · exact absurd ((beq_iff _ _).2 ((sub_iff _ _).2 fun j hj => hup j (hs j hj))) (by rw [h]; decide)
    · rw [e] at hs hlt ⊢
      refine ih _ ?_ (by omega) _ (Nat.mod_lt _ p) hlt hs
      rcases (by omega : t / 2 ^ d = 0 ∨ t / 2 ^ d = 1) with h0 | h0 <;> rw [h0]
      · exact h.1
      · exact h.2

/-- Image `a` is exactly the permuted atom, and it is contained in no other atom. -/
def minChk (a : ℕ) : Bool :=
  !Nat.blt a nImgs || (fN (getM atomsP (a / 6)) fun x => fN (getM imgP a) fun y =>
    ((List.range 84).all fun r => x.testBit r == y.testBit (nthD (pTab.getD (a % 6) []) r)) &&
      srch (2048 + a / 6) y 11 1)

theorem min_ok0 : allR minChk 11 0 = true := by decide +kernel
theorem min_ok1 : allR minChk 11 2048 = true := by decide +kernel
theorem min_ok2 : allR minChk 11 4096 = true := by decide +kernel
theorem min_ok3 : allR minChk 11 6144 = true := by decide +kernel

theorem min_ok {a : ℕ} (ha : a < nImgs) : minChk a = true := by
  have ha' : a < 7752 := ha
  rcases lt_or_ge a 2048 with h | h
  · exact allR_spec _ _ _ min_ok0 a (Nat.zero_le _) (by norm_num; exact h)
  rcases lt_or_ge a 4096 with h1 | h1
  · exact allR_spec _ _ _ min_ok1 a h (by norm_num; exact h1)
  rcases lt_or_ge a 6144 with h2 | h2
  · exact allR_spec _ _ _ min_ok2 a h1 (by norm_num; exact h2)
  · exact allR_spec _ _ _ min_ok3 a h2 (by norm_num; omega)

theorem pTab_surj : ∀ s < 6, ∀ j < 84, ∃ r < 84, nthD (pTab.getD s []) r = j := by decide +kernel
theorem pTab_lt : ∀ s < 6, ∀ r < 84, nthD (pTab.getD s []) r < 84 := by decide +kernel
theorem perms_all : ∀ s : Equiv.Perm (Fin 3), ∃ i < 6, perms.getD i 1 = s := by decide +kernel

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
  simp only [minChk, fN_eq, d1, d2, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq] at M
  rcases M with M | ⟨M1, M2⟩
  · rw [(by rw [Nat.blt_eq]; exact ha : Nat.blt (6 * q' + t) nImgs = true)] at M; exact absurd M (by decide)
  have key : ∀ j < 84, (getM imgP (6 * q' + t)).testBit j = true ↔ rxi j ∈ (atomN q').image (pmr (perms.getD t 1)) := by
    intro j hj
    obtain ⟨r, hr, e⟩ := pTab_surj t ht j hj
    rw [← e, ← M1 r hr, pTab_ok t ht r hr, ← mem_atomN hr, Finset.mem_image]
    constructor
    · intro h; exact ⟨_, h, rfl⟩
    · rintro ⟨r0, h0, e0⟩; rwa [← pmr_inj _ e0]
  have S := srch_spec _ _ 11 1 M2 one_pos q (by norm_num; omega) (by norm_num; omega) (fun j hj => by
    have hj84 := getM_lt hj
    rw [show 1 * 2 ^ 11 + q = 2048 + q by norm_num, leaf_ok q hq, ← mem_atomN hj84]
    exact h ((key j hj84).1 hj))
  rw [show 1 * 2 ^ 11 + q = 2048 + q by norm_num, leaf_ok q hq] at S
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
