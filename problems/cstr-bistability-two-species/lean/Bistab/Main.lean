import Bistab.Never
import Bistab.Tree
import Bistab.Witness

/-!
# The classification

A network is a list `rx` without repetitions of reactions of `dirs`: any of the 26 reactions between two different complexes
with at most two molecules, other than inflow and outflow, which are always present.

* `classification`: bistable ⇔ contains one of the 162 minimal networks, up to exchanging `A` and `B`;
* `classification_eq`: the same with one common outflow constant for both species;
* `minimal_iff`: the networks that are bistable and stop being so when any reaction is removed are the 162;
* `minimal_sizes`: 44 have three reactions, 100 have four and 18 have five.
-/

namespace Bistab

/-- `rx` contains one of the 162 networks, up to exchanging `A` and `B`. -/
def HasMin (rx : List Rx) : Prop := ∃ a ∈ minimal162, (∀ e ∈ a, e ∈ rx) ∨ ∀ e ∈ a.map sw, e ∈ rx

lemma min_bits : ∀ a ∈ minimal162, (∀ e ∈ a, (maskOf a).testBit (dirs.idxOf e) = true ∧ dirs.getD (dirs.idxOf e) ((0, 0), (0, 0)) = e) ∧
    ∀ e ∈ a.map sw, (maskOf (a.map sw)).testBit (dirs.idxOf e) = true ∧ dirs.getD (dirs.idxOf e) ((0, 0), (0, 0)) = e := by
  decide +kernel

lemma max_bits : ∀ a ∈ maximal33, ∀ i ∈ List.range 26, ((maskOf a).testBit i = true → dirs.getD i ((0, 0), (0, 0)) ∈ a) ∧
    ((maskOf (a.map sw)).testBit i = true → dirs.getD i ((0, 0), (0, 0)) ∈ a.map sw) := by
  decide +kernel

lemma dirs_index : ∀ e ∈ dirs, ∃ i < 26, dirs.getD i ((0, 0), (0, 0)) = e := by decide +kernel

lemma getD_map {α : Type} (f : α → ℕ) (l : List α) (j : ℕ) (hj : j < l.length) : ∃ a ∈ l, (l.map f).getD j 0 = f a :=
  ⟨l[j], List.getElem_mem hj, by simp [List.getD, hj]⟩

lemma full_bits : ∀ i < 26, (2 ^ 26 - 1).testBit i = true := by decide +kernel

/-- A network without a minimal one lies in a maximal set, up to the exchange. -/
theorem cover (rx : List Rx) (hd : ∀ e ∈ rx, e ∈ dirs) (h : ¬ HasMin rx) :
    ∃ R ∈ maximal33, (∀ e ∈ rx, e ∈ R) ∨ ∀ e ∈ rx, e ∈ R.map sw := by
  rcases Tr.sound (fun i => i < 26 ∧ dirs.getD i ((0, 0), (0, 0)) ∈ rx) (fun i hi => hi.1) tree _ _ tree_ok
    (fun i hi => full_bits i hi.1) (fun i hi => by simp at hi) with ⟨b, j, hj, H⟩ | ⟨b, j, hj, H⟩
  · refine absurd ?_ h
    cases b
    · obtain ⟨a, ha, e⟩ := getD_map maskOf minimal162 j hj
      rw [show mm false = minimal162.map maskOf from mm1_eq.symm, e] at H
      refine ⟨a, ha, Or.inl fun e he => ?_⟩
      obtain ⟨h1, h2⟩ := (min_bits a ha).1 e he
      exact h2 ▸ (H _ h1).2
    · obtain ⟨a, ha, e⟩ := getD_map (fun a => maskOf (a.map sw)) minimal162 j hj
      rw [show mm true = minimal162.map (fun a => maskOf (a.map sw)) from mm2_eq.symm, e] at H
      refine ⟨a, ha, Or.inr fun e he => ?_⟩
      obtain ⟨h1, h2⟩ := (min_bits a ha).2 e he
      exact h2 ▸ (H _ h1).2
  · cases b
    · obtain ⟨a, ha, e⟩ := getD_map maskOf maximal33 j hj
      rw [show xm false = maximal33.map maskOf from xm1_eq.symm, e] at H
      refine ⟨a, ha, Or.inl fun e he => ?_⟩
      obtain ⟨i, hi, rfl⟩ := dirs_index e (hd e he)
      exact (max_bits a ha i (List.mem_range.2 hi)).1 (H i ⟨hi, he⟩)
    · obtain ⟨a, ha, e⟩ := getD_map (fun a => maskOf (a.map sw)) maximal33 j hj
      rw [show xm true = maximal33.map (fun a => maskOf (a.map sw)) from xm2_eq.symm, e] at H
      refine ⟨a, ha, Or.inr fun e he => ?_⟩
      obtain ⟨i, hi, rfl⟩ := dirs_index e (hd e he)
      exact (max_bits a ha i (List.mem_range.2 hi)).2 (H i ⟨hi, he⟩)

/-- **Nothing else is bistable.** -/
theorem hasMin_of_bistable (rx : List Rx) (hd : ∀ e ∈ rx, e ∈ dirs) (h : Bistable rx) : HasMin rx := by
  by_contra hm
  obtain ⟨R, hR, H | H⟩ := cover rx hd hm
  · exact never33 R hR rx hd H h
  · refine never33 R hR (rx.map sw) (fun e he => ?_) (fun e he => ?_) h.sw
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
      exact dirs_sw a (hd a ha)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
      obtain ⟨c, hc, e⟩ := List.mem_map.1 (H a ha)
      rw [← e, sw_sw]; exact hc

lemma min_nodup : ∀ a ∈ minimal162, a.Nodup ∧ (a.map sw).Nodup ∧ (∀ e ∈ a, e ∈ dirs) ∧ ∀ e ∈ a.map sw, e ∈ dirs := by decide +kernel

/-- Every network that contains one of the 162 is bistable, even with equal outflow constants. -/
theorem bistableEq_of_hasMin (rx : List Rx) (hn : rx.Nodup) (h : HasMin rx) : BistableEq rx := by
  obtain ⟨a, ha, h | h⟩ := h
  · exact (eq162 a ha).mono (min_nodup a ha).1 hn (min_nodup a ha).2.2.1 h
  · have key : BistableEq (rx.map sw) := (eq162 a ha).mono (min_nodup a ha).1 (hn.map fun _ _ => sw_inj) (min_nodup a ha).2.2.1
      fun e he => List.mem_map.2 ⟨sw e, h _ (List.mem_map.2 ⟨e, he, rfl⟩), sw_sw e⟩
    have := key.sw
    rwa [List.map_map, show sw ∘ sw = id from funext sw_sw, List.map_id] at this

/-- **Classification.** A fully open bimolecular network on two species, with any number of reactions, is bistable if and only
if it contains one of the 162 minimal networks, up to exchanging the species. -/
theorem classification (rx : List Rx) (hn : rx.Nodup) (hd : ∀ e ∈ rx, e ∈ dirs) : Bistable rx ↔ HasMin rx :=
  ⟨hasMin_of_bistable rx hd, fun h => (bistableEq_of_hasMin rx hn h).toBistable⟩

/-- **The same list for equal outflow constants.** -/
theorem classification_eq (rx : List Rx) (hn : rx.Nodup) (hd : ∀ e ∈ rx, e ∈ dirs) : BistableEq rx ↔ HasMin rx :=
  ⟨fun h => hasMin_of_bistable rx hd h.toBistable, bistableEq_of_hasMin rx hn⟩

/-! ### Minimality -/

/-- `a` is contained in `b` (as masks). -/
def subm (a b : ℕ) : Bool := Nat.beq (Nat.land a b) a

/-- The 162 networks are different up to the exchange, and none contains another one or its image. -/
theorem antichain : (∀ i < 162, ∀ j < 162, subm (mm1.getD j 0) (mm1.getD i 0) = true → j = i) ∧
    ∀ i < 162, ∀ j < 162, subm (mm2.getD j 0) (mm1.getD i 0) = true → j = i := by decide +kernel

/-- Removing one reaction from a minimal network leaves a subset of a maximal set. -/
lemma erase_max : ∀ a ∈ minimal162, ∀ e ∈ a, ∃ R ∈ maximal33, (∀ f ∈ a.erase e, f ∈ R) ∨ ∀ f ∈ a.erase e, f ∈ R.map sw := by
  decide +kernel

lemma not_of_max {rx : List Rx} (hd : ∀ e ∈ rx, e ∈ dirs) (h : ∃ R ∈ maximal33, (∀ f ∈ rx, f ∈ R) ∨ ∀ f ∈ rx, f ∈ R.map sw) :
    ¬ Bistable rx := by
  obtain ⟨R, hR, H | H⟩ := h
  · exact never33 R hR rx hd H
  · intro hb
    refine never33 R hR (rx.map sw) (fun e he => ?_) (fun e he => ?_) hb.sw
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
      exact dirs_sw a (hd a ha)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
      obtain ⟨c, hc, e⟩ := List.mem_map.1 (H a ha)
      rw [← e, sw_sw]; exact hc

/-- Each of the 162 is bistable, and removing any reaction destroys bistability. -/
theorem minimal162_minimal : ∀ a ∈ minimal162, Bistable a ∧ ∀ e ∈ a, ¬ Bistable (a.erase e) := fun a ha =>
  ⟨(eq162 a ha).toEq.toBistable, fun e he => not_of_max (fun f hf => (min_nodup a ha).2.2.1 f (List.mem_of_mem_erase hf)) (erase_max a ha e he)⟩

lemma Bistable.perm {l₁ l₂ : List Rx} (hp : l₁.Perm l₂) (h : Bistable l₁) : Bistable l₂ := by
  obtain ⟨k, u1, u2, d1, d2, x, y, X, Y, hk, h1, h2, h3, h4, hne, s, s'⟩ := h
  have T : ∀ φ γ, tot l₂ k φ γ = tot l₁ k φ γ := fun φ γ => ((hp.map _).sum_eq).symm
  refine ⟨k, u1, u2, d1, d2, x, y, X, Y, fun e he => hk e (hp.mem_iff.2 he), h1, h2, h3, h4, hne, ?_, ?_⟩
  · simpa only [Stable, f1, f2, tr, de, j11, j12, j21, j22, T] using s
  · simpa only [Stable, f1, f2, tr, de, j11, j12, j21, j22, T] using s'

/-- **The list is complete**: the minimal bistable networks are the 162 and their images under `A ↔ B`. -/
theorem minimal_iff (rx : List Rx) (hn : rx.Nodup) (hd : ∀ e ∈ rx, e ∈ dirs) :
    (Bistable rx ∧ ∀ e ∈ rx, ¬ Bistable (rx.erase e)) ↔ ∃ a ∈ minimal162, rx.Perm a ∨ rx.Perm (a.map sw) := by
  constructor
  · rintro ⟨h, hmin⟩
    obtain ⟨a, ha, h'⟩ := hasMin_of_bistable rx hd h
    have key : ∀ c : List Rx, c.Nodup → Bistable c → (∀ e ∈ c, e ∈ dirs) → (∀ e ∈ c, e ∈ rx) → rx.Perm c := by
      intro c hcn hcb hcd hc
      refine (List.perm_ext_iff_of_nodup hn hcn).2 fun e => ⟨fun he => ?_, hc e⟩
      by_contra hne
      exact hmin e he (Bistable.mono hcn (hn.erase e) hcd
        (fun f hf => (List.mem_erase_of_ne (fun h : f = e => hne (h ▸ hf))).2 (hc f hf)) hcb)
    have hb := (minimal162_minimal a ha).1
    obtain ⟨n1, n2, n3, n4⟩ := min_nodup a ha
    exact ⟨a, ha, h'.imp (key a n1 hb n3) (key _ n2 hb.sw n4)⟩
  · rintro ⟨a, ha, hp | hp⟩
    · obtain ⟨h1, h2⟩ := minimal162_minimal a ha
      exact ⟨h1.perm hp.symm, fun e he h => h2 e (hp.mem_iff.1 he) (h.perm (hp.erase e))⟩
    · obtain ⟨h1, h2⟩ := minimal162_minimal a ha
      refine ⟨h1.sw.perm hp.symm, fun e he h => ?_⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (hp.mem_iff.1 he)
      refine h2 c hc ?_
      have := (h.perm (hp.erase (sw c))).sw
      rwa [← List.map_erase (fun _ _ => sw_inj), List.map_map, show sw ∘ sw = id from funext sw_sw, List.map_id] at this

/-! ### Counts -/

/-- `0` is not used. -/
def noZero (rx : List Rx) : Bool := rx.all fun e => e.1 != (0, 0) && e.2 != (0, 0)

/-- 44 minimal networks have three reactions, 100 four and 18 five; without the complex `0`: 27, 68 and 10. -/
theorem minimal_sizes : minimal162.length = 162 ∧ (∀ a ∈ minimal162, a.length = 3 ∨ a.length = 4 ∨ a.length = 5) ∧
    (minimal162.filter fun a => a.length == 3).length = 44 ∧ (minimal162.filter fun a => a.length == 4).length = 100 ∧
    (minimal162.filter fun a => a.length == 5).length = 18 ∧
    (minimal162.filter fun a => a.length == 3 && noZero a).length = 27 ∧ (minimal162.filter fun a => a.length == 4 && noZero a).length = 68 ∧
    (minimal162.filter fun a => a.length == 5 && noZero a).length = 10 := by decide +kernel

/-- No network with fewer than three reactions is bistable, and no minimal network has more than five. -/
theorem three_le (rx : List Rx) (hn : rx.Nodup) (hd : ∀ e ∈ rx, e ∈ dirs) (h : Bistable rx) : 3 ≤ rx.length := by
  obtain ⟨a, ha, h'⟩ := hasMin_of_bistable rx hd h
  have h3 : ∀ a ∈ minimal162, 3 ≤ a.length := by decide +kernel
  obtain ⟨n1, n2, -, -⟩ := min_nodup a ha
  rcases h' with h' | h'
  · exact (h3 a ha).trans (n1.subperm h').length_le
  · have := (n2.subperm h').length_le
    rw [List.length_map] at this
    exact (h3 a ha).trans this

end Bistab
