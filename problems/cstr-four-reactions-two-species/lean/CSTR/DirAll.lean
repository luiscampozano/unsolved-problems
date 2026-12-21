import CSTR.DirCover
import CSTR.DirWitnesses
import CSTR.OneSpecies

/-!
# The 16 atoms are the complete list

A network is a list without repetitions of reactions of `dirs`: any of the 26 directed reactions between two different
complexes with at most two molecules, other than the flow reactions.

* `unique_of_not_hasAtom`: without an atom there is at most one positive steady state;
* `classification_dir`: multistationary ⇔ contains an atom, up to exchanging `A` and `B` (and then nondegenerately);
* `minimal_iff`: the networks that are multistationary and stop being so when any reaction is removed are the 16 atoms;
* `atoms_species`: removing a species from an atom leaves at most one positive steady state;
* `reversible_minimal`: among the 8192 reversible networks, the minimal ones are the 13 (none with four or more reactions).
-/

namespace CSTR.Coverage

open CSTR.TwoTanks

/-- `dirs` is exactly the set of reactions between two different complexes of `complexes` that are not flow reactions
(`0 → A`, `0 → B`, `A → 0`, `B → 0`). -/
theorem dirs_complete : dirs.Nodup ∧ dirs.length = 26 ∧ (∀ e ∈ dirs, e.1 ∈ complexes ∧ e.2 ∈ complexes ∧ e.1 ≠ e.2 ∧ isFlow e = false ∧ isFlow (e.2, e.1) = false) ∧
    ∀ a ∈ complexes, ∀ b ∈ complexes, a ≠ b → isFlow (a, b) = false → isFlow (b, a) = false → (a, b) ∈ dirs := by
  decide +kernel

/-- `rx` contains one of the 16 atoms, up to exchanging `A` and `B`. -/
def HasAtom (rx : List (List ℕ × List ℕ)) : Prop :=
  ∃ a ∈ atoms16, (∀ e ∈ a, e ∈ rx) ∨ ∀ e ∈ a.map swE, e ∈ rx

lemma atoms32_spec : ∀ a ∈ atoms32, ∃ b ∈ atoms16, (∀ e ∈ b, ∃ i ∈ a.2, dirs.getD i ([], []) = e) ∨
    ∀ e ∈ b.map swE, ∃ i ∈ a.2, dirs.getD i ([], []) = e := by decide +kernel

lemma dirs_index : ∀ e ∈ dirs, ∃ i < 26, dirs.getD i ([], []) = e := by decide +kernel

lemma full_bits : ∀ i < 26, (2 ^ 26 - 1).testBit i = true := by decide +kernel

/-- **Completeness, uniqueness half.** Without an atom there is at most one positive steady state, for all rate
constants `≥ 0`, inflows `> 0` and outflows `> 0`. -/
theorem unique_of_not_hasAtom (rx : List (List ℕ × List ℕ)) (hd : ∀ e ∈ rx, e ∈ dirs) (hA : ¬ HasAtom rx)
    (k : List ℕ × List ℕ → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ e ∈ rx, 0 ≤ k e) (hu : ∀ i, 0 < u i) (hd' : ∀ i, 0 < d i)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, fieldR rx k u d x i = 0) (hfy : ∀ i, fieldR rx k u d y i = 0) :
    x = y := by
  rcases cov_sound (fun i => i < 26 ∧ dirs.getD i ([], []) ∈ rx) 27 _ cov_all fun i hi => full_bits i hi.1 with
    ⟨M, hM, h⟩ | ⟨a, ha, h⟩
  · obtain ⟨R, hW, hR⟩ := weights36 M hM
    simp only [fieldR_eq] at hfx hfy
    rcases hR with hR | hR
    · refine unique_of_weights hW (fun ρ => ?_) (fun ρ => hk _ (List.getElem_mem ρ.2)) hu hd' hx hy hfx hfy
      have he : rx[ρ] ∈ rx := List.getElem_mem ρ.2
      obtain ⟨i, hi, e⟩ := dirs_index _ (hd _ he)
      have := hR i (List.mem_range.2 hi) (h i ⟨hi, e ▸ he⟩)
      rwa [dv, e] at this
    · refine unique_of_weights_sw hW (fun ρ => ?_) (fun ρ => hk _ (List.getElem_mem ρ.2)) hu hd' hx hy hfx hfy
      have he : rx[ρ] ∈ rx := List.getElem_mem ρ.2
      obtain ⟨i, hi, e⟩ := dirs_index _ (hd _ he)
      have := hR i (List.mem_range.2 hi) (h i ⟨hi, e ▸ he⟩)
      rwa [dv, e] at this
  · obtain ⟨b, hb, h'⟩ := atoms32_spec a ha
    refine absurd ⟨b, hb, ?_⟩ hA
    refine h'.imp (fun H e he => ?_) (fun H e he => ?_) <;>
    · obtain ⟨i, hi, rfl⟩ := H e he
      exact (h i hi).2

lemma nodup16 : ∀ a ∈ atoms16, a.Nodup ∧ (a.map swE).Nodup := by decide +kernel

/-- **Inheritance half.** A network that contains an atom has two nondegenerate positive steady states. -/
theorem strong_of_hasAtom (rx : List (List ℕ × List ℕ)) (hn : rx.Nodup) (hA : HasAtom rx) : StrongMS rx := by
  obtain ⟨a, ha, h | h⟩ := hA
  · exact StrongMS.mono (nodup16 a ha).1 hn h (DirWitnesses.strong16 a ha).1
  · exact StrongMS.mono (nodup16 a ha).2 hn h (DirWitnesses.strong16 a ha).2

/-- **Classification of all networks with directed reactions.** -/
theorem classification_dir (rx : List (List ℕ × List ℕ)) (hn : rx.Nodup) (hd : ∀ e ∈ rx, e ∈ dirs) :
    MultistationaryR rx ↔ HasAtom rx := by
  refine ⟨fun ⟨k, u, d, x, y, hk, hu, hd', hx, hy, hne, hfx, hfy⟩ => ?_, fun h => (strong_of_hasAtom rx hn h).toReal⟩
  by_contra hA
  exact hne (unique_of_not_hasAtom rx hd hA k u d x y (fun e he => (hk e he).le) hu hd' hx hy hfx hfy)

/-- Multistationary networks are nondegenerately so: some constants give two nondegenerate states. -/
theorem multistationary_iff_strong (rx : List (List ℕ × List ℕ)) (hn : rx.Nodup) (hd : ∀ e ∈ rx, e ∈ dirs) :
    MultistationaryR rx ↔ StrongMS rx :=
  ⟨fun h => strong_of_hasAtom rx hn ((classification_dir rx hn hd).1 h), StrongMS.toReal⟩

/-! ### Minimality -/

/-- No atom contains another one, or the image of another one. -/
lemma atoms_antichain : ∀ a ∈ atoms16, ∀ b ∈ atoms16, ((∀ e ∈ b, e ∈ a) ∨ ∀ e ∈ b.map swE, e ∈ a) → a = b := by decide +kernel

/-- The 16 atoms are different, also up to exchanging `A` and `B`. -/
theorem atoms_distinct : atoms16.length = 16 ∧ atoms16.Nodup ∧
    ∀ a ∈ atoms16, ∀ b ∈ atoms16, (∀ e ∈ b.map swE, e ∈ a) → a = b := by decide +kernel

lemma atoms_dirs : ∀ a ∈ atoms16, (∀ e ∈ a, e ∈ dirs) ∧ (∀ e ∈ a.map swE, e ∈ dirs) := by decide +kernel

lemma atoms_erase : ∀ a ∈ atoms16, ∀ c ∈ [a, a.map swE], ∀ e ∈ c, ∀ b ∈ atoms16,
    ¬ ((∀ f ∈ b, f ∈ c.erase e) ∨ ∀ f ∈ b.map swE, f ∈ c.erase e) := by decide +kernel

/-- **The atoms are minimal by reactions**: removing any reaction leaves at most one positive steady state. -/
theorem atoms_minimal : ∀ a ∈ atoms16, ∀ c ∈ [a, a.map swE], MultistationaryR c ∧ ∀ e ∈ c, ¬ MultistationaryR (c.erase e) := by
  intro a ha c hc
  have hs : c.Nodup ∧ (∀ e ∈ c, e ∈ dirs) ∧ StrongMS c := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨(nodup16 _ ha).1, (atoms_dirs _ ha).1, (DirWitnesses.strong16 _ ha).1⟩
    · exact ⟨(nodup16 _ ha).2, (atoms_dirs _ ha).2, (DirWitnesses.strong16 _ ha).2⟩
  refine ⟨hs.2.2.toReal, fun e he h => ?_⟩
  obtain ⟨b, hb, h'⟩ := (classification_dir _ (hs.1.erase e) fun f hf => hs.2.1 f (List.mem_of_mem_erase hf)).1 h
  exact atoms_erase a ha c hc e he b hb h'

/-- **The list is complete**: the minimal multistationary networks are the 16 atoms and their images under `A ↔ B`. -/
theorem minimal_iff (rx : List (List ℕ × List ℕ)) (hn : rx.Nodup) (hd : ∀ e ∈ rx, e ∈ dirs) :
    (MultistationaryR rx ∧ ∀ e ∈ rx, ¬ MultistationaryR (rx.erase e)) ↔ ∃ a ∈ atoms16, rx.Perm a ∨ rx.Perm (a.map swE) := by
  constructor
  · rintro ⟨h, hmin⟩
    obtain ⟨a, ha, h'⟩ := (classification_dir rx hn hd).1 h
    refine ⟨a, ha, ?_⟩
    have key : ∀ c, c ∈ [a, a.map swE] → c.Nodup → StrongMS c → (∀ e ∈ c, e ∈ rx) → rx.Perm c := by
      intro c _ hcn hcs hc
      refine (List.perm_ext_iff_of_nodup hn hcn).2 fun e => ⟨fun he => ?_, hc e⟩
      by_contra hne
      refine hmin e he (StrongMS.mono hcn (hn.erase e) (fun f hf => ?_) hcs).toReal
      exact (List.mem_erase_of_ne (fun h : f = e => hne (h ▸ hf))).2 (hc f hf)
    exact h'.imp (key _ (by simp) (nodup16 a ha).1 (DirWitnesses.strong16 a ha).1)
      (key _ (by simp) (nodup16 a ha).2 (DirWitnesses.strong16 a ha).2)
  · rintro ⟨a, ha, hp⟩
    have key : ∀ c, c ∈ [a, a.map swE] → rx.Perm c → MultistationaryR rx ∧ ∀ e ∈ rx, ¬ MultistationaryR (rx.erase e) := by
      intro c hc hp
      obtain ⟨h1, h2⟩ := atoms_minimal a ha c hc
      have P : ∀ {l₁ l₂ : List (List ℕ × List ℕ)}, l₁.Perm l₂ → MultistationaryR l₁ → MultistationaryR l₂ := by
        rintro l₁ l₂ hp ⟨k, u, d, x, y, hk, hu, hd, hx, hy, hne, hfx, hfy⟩
        have E : ∀ z i, fieldR l₂ k u d z i = fieldR l₁ k u d z i := fun z i => by
          rw [fieldR, fieldR, (hp.map _).sum_eq]
        exact ⟨k, u, d, x, y, fun e he => hk e (hp.mem_iff.2 he), hu, hd, hx, hy, hne, fun i => (E x i).trans (hfx i),
          fun i => (E y i).trans (hfy i)⟩
      exact ⟨P hp.symm h1, fun e he h => h2 e (hp.mem_iff.1 he) (P (hp.erase e) h)⟩
    rcases hp with hp | hp
    · exact key _ (by simp) hp
    · exact key _ (by simp) hp

/-! ### Removing a species -/

lemma dirs_two : ∀ e ∈ dirs, ∀ i < 2, e.1.getD i 0 ≤ 2 ∧ e.2.getD i 0 ≤ 2 := by decide +kernel

/-- **Removing a species**, from any network with reactions of `dirs`, leaves at most one positive steady state. -/
theorem unique_keep (rx : List (List ℕ × List ℕ)) (hd : ∀ e ∈ rx, e ∈ dirs) (i : ℕ) (hi : i < 2) (k : ℕ × ℕ → ℝ)
    (hk : ∀ e ∈ keep i rx, 0 ≤ k e) {u d x y : ℝ} (hu : 0 < u) (hx : 0 < x) (hy : 0 < y)
    (hfx : field1 (keep i rx) k u d x = 0) (hfy : field1 (keep i rx) k u d y = 0) : x = y := by
  refine unique_one_species _ (fun e he => ?_) k hk hu hx hy hfx hfy
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
  exact dirs_two f (hd f hf) i hi

/-- The case of the 16 atoms. -/
theorem atoms_species (a : List (List ℕ × List ℕ)) (ha : a ∈ atoms16) (i : ℕ) (hi : i < 2) (k : ℕ × ℕ → ℝ)
    (hk : ∀ e ∈ keep i a, 0 ≤ k e) {u d x y : ℝ} (hu : 0 < u) (hx : 0 < x) (hy : 0 < y)
    (hfx : field1 (keep i a) k u d x = 0) (hfy : field1 (keep i a) k u d y = 0) : x = y :=
  unique_keep a (atoms_dirs a ha).1 i hi k hk hu hx hy hfx hfy

/-! ### The reversible networks -/

/-- Among the 8192 reversible networks, the minimal ones are the 13 (and their images): they have two or three
reactions, so four reactions give no new minimal network. -/
theorem reversible_minimal : ∀ s < 8192, (hasMin s = true ∧ ∀ i < 13, s.testBit i = true → hasMin (Nat.xor s (2 ^ i)) = false) ↔
    s ∈ minimalAll := by
  have h : ∀ a < 128, ∀ b < 64, (hasMin (64 * a + b) = true ∧ ∀ i < 13, (64 * a + b).testBit i = true →
      hasMin (Nat.xor (64 * a + b) (2 ^ i)) = false) ↔ (64 * a + b) ∈ minimalAll := by decide +kernel
  intro s hs
  have e : 64 * (s / 64) + s % 64 = s := Nat.div_add_mod s 64
  have := h (s / 64) (by omega) (s % 64) (by omega)
  rwa [e] at this

theorem minimal_sizes : ∀ s ∈ minimalAll, size s = 2 ∨ size s = 3 := by decide +kernel

end CSTR.Coverage
