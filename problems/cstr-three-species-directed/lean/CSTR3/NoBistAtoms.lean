import CSTR3.BistData
import CSTR3.NoBist

/-!
# Atoms that are not bistable, and bistability with two reactions

416 atoms have a single bimolecular reactant, so they are not bistable.  Among them are 12 of the 22 atoms with two
reactions; the other ten are bistable (`BistData.lean`).
-/

namespace CSTR3

lemma size_eq_sum (c : Cx) : size c = ∑ i, co c i := by simp [size, co, Fin.sum_univ_three]
lemma size_pm (s : Equiv.Perm (Fin 3)) (c : Cx) : size (pm s c) = size c := by
  rw [size_eq_sum, size_eq_sum, ← Equiv.sum_comp s fun i => co c i]
  exact Finset.sum_congr rfl fun i _ => co_pm s c i

/-- All the bimolecular reactants of atom `q` are the same complex. -/
def oneSrc (q : ℕ) : Bool := match ((atom q).filter fun r => size r.1 == 2).map Prod.fst with
  | [] => true
  | c :: l => l.all fun e => e == c

lemma oneSrc_spec {q : ℕ} (h : oneSrc q = true) : ∃ c, ∀ r ∈ atom q, size r.1 = 2 → r.1 = c := by
  unfold oneSrc at h
  have key : ∀ r ∈ atom q, size r.1 = 2 → r.1 ∈ ((atom q).filter fun r => size r.1 == 2).map Prod.fst := fun r hr h2 =>
    List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, by simp [h2]⟩, rfl⟩
  split at h
  · rename_i e; exact ⟨(0,0,0), fun r hr h2 => by have := key r hr h2; rw [e] at this; simp at this⟩
  · rename_i c l e
    refine ⟨c, fun r hr h2 => ?_⟩
    have := key r hr h2
    rw [e] at this
    rcases List.mem_cons.1 this with h1 | h1
    · exact h1
    · simpa using List.all_eq_true.1 h _ h1

theorem not_bistable_image {q : ℕ} (h : oneSrc q = true) (s : Equiv.Perm (Fin 3)) : ¬ Bistable ((atomN q).image (pmr s)) := by
  obtain ⟨c, hc⟩ := oneSrc_spec h
  refine not_bistable_of_one_source (fun r hr => ?_) (pm s c) fun r hr h2 => ?_
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨h1, h2, h3, h4, h5⟩ := atomN_isRx a ha
    refine ⟨by simpa [pmr, size_pm] using h1, by simpa [pmr, size_pm] using h2, fun h => h3 ?_, ?_, ?_⟩
    · have e := congrArg (pm s⁻¹) (show pm s a.1 = pm s a.2 from h)
      rwa [pm_pm, pm_pm, mul_inv_cancel, pm_one, pm_one] at e
    · simpa [pmr, size_pm] using h4
    · simpa [pmr, size_pm] using h5
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hr
    have h2 : size (pm s a.1) = 2 := h2
    rw [size_pm] at h2
    show pm s a.1 = pm s c
    rw [hc a (List.mem_toFinset.1 ha) h2]

/-- **416 atoms are not bistable**, by the criterion of a single bimolecular reactant. -/
theorem not_bistable_atoms {q : ℕ} (h : oneSrc q = true) : ¬ Bistable (atomN q) := by
  have := not_bistable_image h 1
  rwa [show pmr 1 = id from funext pmr_one, Finset.image_id] at this

theorem oneSrc_count : ((List.range nAtoms).filter oneSrc).length = 416 := by decide +kernel

theorem two_table : ∀ q < nAtoms, 2 ≤ (atom q).length ∧ ((atom q).length = 2 → oneSrc q = true ∨ q ∈ List.range' 12 10) := by
  decide +kernel
theorem two_bist : ∀ q ∈ List.range' 12 10, q ∈ bistIdx := by decide +kernel

lemma atomN_card (q : ℕ) : (atomN q).card = (atom q).length := by
  refine List.toFinset_card_of_nodup ?_
  refine List.Nodup.map_on (fun a ha b hb h => ?_) (List.nodup_range.filter _)
  exact rxi_inj (List.mem_range.1 (List.mem_filter.1 ha).1) (List.mem_range.1 (List.mem_filter.1 hb).1) h

/-- **Bistability with at most two reactions**: only atoms 13 to 22 (numbers 12 to 21 here), up to a permutation of the
species. They are bistable by `bistable_atoms` and `two_bist`. -/
theorem bistable_two_reactions {N : Finset Rx} (hN : ∀ r ∈ N, IsRx r) (hc : N.card ≤ 2) (h : Bistable N) :
    ∃ q ∈ List.range' 12 10, ∃ s, (atomN q).image (pmr s) = N := by
  obtain ⟨q, hq, s, hs⟩ := hasAtom_iff.1 ((classification hN).1 h.ms)
  have e : ((atomN q).image (pmr s)).card = (atom q).length := by
    rw [Finset.card_image_of_injective _ (pmr_inj s), atomN_card]
  have h2 := (two_table q hq).1
  have hN2 : (atomN q).image (pmr s) = N := Finset.eq_of_subset_of_card_le hs (by omega)
  have hl : (atom q).length = 2 := by rw [hN2] at e; omega
  rcases (two_table q hq).2 hl with h1 | h1
  · exact absurd (hN2 ▸ h) (not_bistable_image h1 s)
  · exact ⟨q, h1, s, hN2⟩

end CSTR3
