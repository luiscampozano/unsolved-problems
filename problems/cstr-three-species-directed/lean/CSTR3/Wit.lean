import CSTR3.Core
import CSTR3.Feas

/-!
# Every atom is multistationary: a checker of integer witnesses

A witness for an atom is a ratio `l = (P0, P1, P2)/Q` and one positive integer per reaction.  The checker multiplies the
sums `A i, B i` by `Q²` and looks at their signs.
-/

namespace CSTR3

lemma sA_perm {N : Finset Rx} (K : Rx → ℝ) (l : Fin 3 → ℝ) (s : Equiv.Perm (Fin 3)) (i : Fin 3) :
    sA (N.image (pmr s)) (fun r => K (pmr s⁻¹ r)) (l ∘ s) i = sA N K l (s i) := by
  have back : ∀ r, pmr s⁻¹ (pmr s r) = r := fun r => by rw [pmr_pmr, mul_inv_cancel, pmr_one]
  rw [sA, sA, Finset.sum_image fun a _ b _ h => pmr_inj s h]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [back, dl_pmr, show (pmr s r).1 = pm s r.1 from rfl, mono_pm]

lemma sB_perm {N : Finset Rx} (K : Rx → ℝ) (l : Fin 3 → ℝ) (s : Equiv.Perm (Fin 3)) (i : Fin 3) :
    sB (N.image (pmr s)) (fun r => K (pmr s⁻¹ r)) (l ∘ s) i = sB N K l (s i) := by
  have back : ∀ r, pmr s⁻¹ (pmr s r) = r := fun r => by rw [pmr_pmr, mul_inv_cancel, pmr_one]
  rw [sB, sB, Finset.sum_image fun a _ b _ h => pmr_inj s h]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [back, dl_pmr, show (pmr s r).1 = pm s r.1 from rfl, mono_pm]; rfl

lemma Feas.perm {N : Finset Rx} (h : Feas N) (s : Equiv.Perm (Fin 3)) : Feas (N.image (pmr s)) := by
  obtain ⟨K, l, e, hK, hl, hne, H⟩ := h
  refine ⟨fun r => K (pmr s⁻¹ r), l ∘ s, s⁻¹ e, fun r hr => ?_, fun i => hl _, fun i hi => hne _ fun h => hi ?_, fun i hi => ?_⟩
  · obtain ⟨r0, h0, rfl⟩ := Finset.mem_image.1 hr
    simpa only [pmr_pmr, mul_inv_cancel, pmr_one] using hK r0 h0
  · rw [← h]; simp
  · rw [sA_perm, sB_perm]; exact H (s i) hi

abbrev WL := List (ℕ × ℕ)

def cz (c : Cx) (P0 P1 P2 Q : ℕ) : ℤ := (P0 ^ c.1 * P1 ^ c.2.1 * P2 ^ c.2.2 * Q ^ (2 - size c) : ℕ)
def cof (c : Cx) (i : Fin 3) : ℕ := co c i
def zA (P0 P1 P2 Q : ℕ) (i : Fin 3) : WL → ℤ
  | [] => 0
  | t :: L => t.2 * ((co (rxi t.1).2 i : ℤ) - co (rxi t.1).1 i) * (cz (rxi t.1).1 P0 P1 P2 Q - (Q ^ 2 : ℕ)) + zA P0 P1 P2 Q i L
def zB (P0 P1 P2 Q : ℕ) (i : Fin 3) (Pi : ℕ) : WL → ℤ
  | [] => 0
  | t :: L => t.2 * ((co (rxi t.1).2 i : ℤ) - co (rxi t.1).1 i) * (cz (rxi t.1).1 P0 P1 P2 Q - (Pi * Q : ℕ)) + zB P0 P1 P2 Q i Pi L

/-- Reactions with their constants, 48 bits each: number (8 bits) and constant (40 bits). -/
def decL : ℕ → ℕ → WL
  | 0, _ => []
  | f + 1, n => fN n fun n => if n = 0 then [] else (n % 256, n / 256 % 1099511627776) :: decL f (n / 281474976710656)

def witOK (P : Fin 3 → ℕ) (Q : ℕ) (e : Fin 3) (L : WL) : Prop :=
  0 < Q ∧ (∀ i, 0 < P i) ∧ (∀ i, i ≠ e → P i ≠ Q) ∧ (∀ t ∈ L, t.1 < 84 ∧ 0 < t.2) ∧
  (∀ i, P i ≠ Q → 0 < ((P i : ℤ) - Q) * zA (P 0) (P 1) (P 2) Q i L ∧ 0 < ((P i : ℤ) - Q) * zB (P 0) (P 1) (P 2) Q i (P i) L)
instance (P : Fin 3 → ℕ) (Q : ℕ) (e : Fin 3) (L : WL) : Decidable (witOK P Q e L) := by unfold witOK; infer_instance

lemma cz_real {P : Fin 3 → ℕ} {Q : ℕ} (hQ : 0 < Q) {c : Cx} (h : size c ≤ 2) :
    ((cz c (P 0) (P 1) (P 2) Q : ℤ) : ℝ) = mono (fun i => (P i : ℝ) / Q) c * (Q : ℝ) ^ 2 := by
  have q0 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have e : (Q : ℝ) ^ 2 = Q ^ (2 - size c) * Q ^ size c := by rw [← pow_add]; congr 1; omega
  rw [e]
  simp only [cz, mono, Fin.prod_univ_three, co, size, pow_add, div_pow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  field_simp

def KL (L : WL) (r : Rx) : ℝ := (L.map fun t => if rxi t.1 = r then (t.2 : ℝ) else 0).sum

lemma sum_KL (L : WL) (f : Rx → ℝ) (N : Finset Rx) (h : ∀ t ∈ L, rxi t.1 ∈ N) :
    ∑ r ∈ N, KL L r * f r = (L.map fun t => (t.2 : ℝ) * f (rxi t.1)).sum := by
  induction L with
  | nil => simp [KL]
  | cons t L ih =>
    have := ih fun s hs => h s (by simp [hs])
    simp only [KL, List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib] at this ⊢
    rw [this]; congr 1
    rw [Finset.sum_eq_single (rxi t.1)]
    · simp
    · intro r _ hr; simp [Ne.symm hr]
    · intro hr; exact absurd (h t (by simp)) hr

lemma KL_pos (L : WL) (hL : ∀ t ∈ L, 0 < t.2) (r : Rx) (h : ∃ t ∈ L, rxi t.1 = r) : 0 < KL L r := by
  have nn : ∀ L : WL, 0 ≤ KL L r := fun L => List.sum_nonneg fun x hx => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx; split <;> positivity
  induction L with
  | nil => obtain ⟨t, ht, _⟩ := h; simp at ht
  | cons a L ih =>
    have e : KL (a :: L) r = (if rxi a.1 = r then (a.2 : ℝ) else 0) + KL L r := by simp [KL]
    rw [e]
    by_cases ha : rxi a.1 = r
    · have : (0 : ℝ) < a.2 := by exact_mod_cast hL a (by simp)
      rw [if_pos ha]; exact add_pos_of_pos_of_nonneg this (nn L)
    · rw [if_neg ha, zero_add]
      obtain ⟨t, ht, h1⟩ := h
      rcases List.mem_cons.1 ht with rfl | ht
      · exact absurd h1 ha
      · exact ih (fun t ht => hL t (by simp [ht])) ⟨t, ht, h1⟩

theorem feas_of_wit {P : Fin 3 → ℕ} {Q : ℕ} {e : Fin 3} {L : WL} (h : witOK P Q e L) :
    Feas ((L.map fun t => rxi t.1).toFinset) := by
  obtain ⟨hQ, hP, hne, hL, H⟩ := h
  have q0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hmem : ∀ t ∈ L, rxi t.1 ∈ (L.map fun t => rxi t.1).toFinset := fun t ht => by
    rw [List.mem_toFinset]; exact List.mem_map_of_mem (f := fun t => rxi t.1) ht
  have hsz : ∀ t ∈ L, size (rxi t.1).1 ≤ 2 := fun t ht => ((isRx_iff _).2 ⟨t.1, (hL t ht).1, rfl⟩).1
  have ne1 : ∀ i, (P i : ℝ) / Q ≠ 1 ↔ P i ≠ Q := fun i => by
    rw [Ne, div_eq_one_iff_eq q0.ne', Nat.cast_inj]
  have eA : ∀ i, ((zA (P 0) (P 1) (P 2) Q i L : ℤ) : ℝ) =
      sA (L.map fun t => rxi t.1).toFinset (KL L) (fun i => (P i : ℝ) / Q) i * (Q : ℝ) ^ 2 := by
    intro i
    simp only [sA, mul_assoc]
    rw [sum_KL L _ _ hmem]
    clear hmem H hL
    induction L with
    | nil => simp [zA]
    | cons t L ih =>
      have := ih fun s hs => hsz s (by simp [hs])
      simp only [zA, List.map_cons, List.sum_cons, Int.cast_add, this, add_mul]
      congr 1
      push_cast
      rw [cz_real hQ (hsz t (by simp))]; simp only [dl]; ring
  have eB : ∀ i, ((zB (P 0) (P 1) (P 2) Q i (P i) L : ℤ) : ℝ) =
      sB (L.map fun t => rxi t.1).toFinset (KL L) (fun i => (P i : ℝ) / Q) i * (Q : ℝ) ^ 2 := by
    intro i
    simp only [sB, mul_assoc]
    rw [sum_KL L _ _ hmem]
    clear hmem H hL eA
    induction L with
    | nil => simp [zB]
    | cons t L ih =>
      have := ih fun s hs => hsz s (by simp [hs])
      simp only [zB, List.map_cons, List.sum_cons, Int.cast_add, this, add_mul]
      congr 1
      push_cast
      rw [cz_real hQ (hsz t (by simp))]; simp only [dl]; field_simp
  have pull : ∀ (i : Fin 3) (z : ℤ) (s : ℝ), (z : ℝ) = s * (Q : ℝ) ^ 2 → 0 < ((P i : ℤ) - Q) * z → 0 < ((P i : ℝ) / Q - 1) * s := by
    intro i z s e h
    have h' : (0 : ℝ) < ((P i : ℝ) - Q) * z := by exact_mod_cast h
    rw [e] at h'
    have : ((P i : ℝ) - Q) * (s * (Q : ℝ) ^ 2) = ((P i : ℝ) / Q - 1) * s * (Q : ℝ) ^ 3 := by field_simp
    rw [this] at h'
    exact (mul_pos_iff_of_pos_right (by positivity)).1 h'
  refine ⟨KL L, fun i => (P i : ℝ) / Q, e, fun r hr => ?_, fun i => div_pos (by exact_mod_cast hP i) q0,
    fun i hi => (ne1 i).2 (hne i hi), fun i hi => ?_⟩
  · obtain ⟨t, ht, h1⟩ := List.mem_map.1 (List.mem_toFinset.1 hr)
    exact KL_pos L (fun t ht => (hL t ht).2) r ⟨t, ht, h1⟩
  · have h := H i ((ne1 i).1 hi)
    exact ⟨pull i _ _ (eA i) h.1, pull i _ _ (eB i) h.2⟩

/-- One packed witness: `P0, P1, P2, Q` (16 bits each), `e` (4 bits), then the reactions. -/
def witChk (q n : ℕ) : Bool :=
  let L := decL 8 (n >>> 68)
  decide (witOK ![n % 65536, n / 65536 % 65536, n / 4294967296 % 65536] (n / 281474976710656 % 65536)
    (Fin.ofNat 3 (n / 18446744073709551616 % 16)) L) && L.all fun t => (getM atomsP q).testBit t.1

def witAll : ℕ → List ℕ → Bool
  | _, [] => true
  | q, n :: l => witChk q n && witAll (q + 1) l

/-- `N` contains the permuted atom `q`, so it is multistationary. -/
theorem feas_of_witChk {q n : ℕ} (h : witChk q n = true) (s : Equiv.Perm (Fin 3)) {N : Finset Rx}
    (hN : ∀ r ∈ atom q, pmr s r ∈ N) : Feas N := by
  simp only [witChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ((feas_of_wit h.1).perm s).mono fun r hr => ?_
  obtain ⟨r0, h0, rfl⟩ := Finset.mem_image.1 hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h0)
  refine hN _ ?_
  simp only [atom, List.mem_map, List.mem_filter, List.mem_range]
  exact ⟨t.1, ⟨(h.1.2.2.2.1 t ht).1, h.2 t ht⟩, rfl⟩

lemma witAll_spec : ∀ (l : List ℕ) (q : ℕ), witAll q l = true → ∀ i < l.length, ∃ n, witChk (q + i) n = true := by
  intro l
  induction l with
  | nil => intro q _ i hi; simp at hi
  | cons n l ih =>
    intro q h i hi
    simp only [witAll, Bool.and_eq_true] at h
    rcases i with _ | i
    · exact ⟨n, h.1⟩
    · obtain ⟨m, hm⟩ := ih (q + 1) h.2 i (by simpa using hi)
      exact ⟨m, by rwa [show q + (i + 1) = q + 1 + i by omega]⟩

end CSTR3
