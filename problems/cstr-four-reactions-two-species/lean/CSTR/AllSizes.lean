import CSTR.Families
import CSTR.All

/-!
# Every reversible network on two species, all sizes: the classification

`MultistationaryR rx` is multistationarity over `ℝ` for a list of directed reactions, with one positive rate constant for
each reaction.  For each of the 8192 sets `s` of the 13 reversible reactions (`netOf s`):

* `unique_of_not_hasMin`: if `s` contains none of the 13 minimal networks (up to exchanging `A` and `B`), there is at most
  one positive steady state, for all rate constants `≥ 0`, all inflows `> 0` and all outflows `> 0`;
* `classification`: the network is multistationary if and only if it contains one of the 13 minimal networks.
-/

namespace CSTR.Coverage

open CSTR.TwoTanks

/-- A complex given as a list, as a vector. -/
def cx (l : List ℕ) : Cx := ![l.getD 0 0, l.getD 1 0]

/-- The mass-action field of the fully open network with the reactions of `rx`; `k e` is the constant of reaction `e`. -/
noncomputable def fieldR (rx : List (List ℕ × List ℕ)) (k : List ℕ × List ℕ → ℝ) (u d x : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  u i - d i * x i + (rx.map fun e => k e * F.mono x (cx e.1) * ((cx e.2 i : ℝ) - cx e.1 i)).sum

/-- Two different positive steady states for some positive rate constants. -/
def MultistationaryR (rx : List (List ℕ × List ℕ)) : Prop :=
  ∃ (k : List ℕ × List ℕ → ℝ) (u d x y : Fin 2 → ℝ), (∀ e ∈ rx, 0 < k e) ∧ (∀ i, 0 < u i) ∧ (∀ i, 0 < d i) ∧
    (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧ x ≠ y ∧ (∀ i, fieldR rx k u d x i = 0) ∧ (∀ i, fieldR rx k u d y i = 0)

/-! ### The list form and the `Fin` form of the field -/

lemma fieldR_eq (rx : List (List ℕ × List ℕ)) (k : List ℕ × List ℕ → ℝ) (u d x : Fin 2 → ℝ) (i : Fin 2) :
    fieldR rx k u d x i = F.field (fun ρ : Fin rx.length => cx rx[ρ].1) (fun ρ => cx rx[ρ].2) (fun ρ => k rx[ρ]) u d x i := by
  rw [fieldR, F.field, ← Fin.sum_univ_fun_getElem]
  rfl

/-! ### Masks -/

lemma mem_netOf {s : ℕ} {e : List ℕ × List ℕ} :
    e ∈ netOf s ↔ ∃ p ∈ pairs.zipIdx, s.testBit p.2 = true ∧ (e = p.1 ∨ e = (p.1.2, p.1.1)) := by
  simp only [netOf, List.mem_flatMap, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, and_assoc]

lemma netOf_mono {s t : ℕ} (h : sub s t = true) {e : List ℕ × List ℕ} (he : e ∈ netOf s) : e ∈ netOf t := by
  obtain ⟨p, hp, hb, h'⟩ := mem_netOf.1 he
  refine mem_netOf.2 ⟨p, hp, ?_, h'⟩
  have h1 : s &&& t = s := Nat.eq_of_beq_eq_true h
  rw [← h1, Nat.testBit_and, Bool.and_eq_true] at hb
  exact hb.2

/-- The 7 maximal networks without a minimal one, up to exchanging `A` and `B`. -/
def maximal7 : List ℕ := [2727, 6797, 311, 1079, 359, 317, 4157]

/-- The families of `Families.lean` are the networks of `maximal7`. -/
def famOf (R : List (Cx × Cx)) (t : ℕ) : Prop := HasWeights R ∧ ∀ e ∈ netOf t, (cx e.1, cx e.2) ∈ R

lemma families : ∀ t ∈ maximal7, ∃ R, famOf R t := by
  simp only [maximal7, List.forall_mem_cons]
  exact ⟨⟨R1, weights1, by decide +kernel⟩, ⟨R2, weights2, by decide +kernel⟩, ⟨R3, weights3, by decide +kernel⟩,
    ⟨R4, weights4, by decide +kernel⟩, ⟨R5, weights5, by decide +kernel⟩, ⟨R6, weights6, by decide +kernel⟩,
    ⟨R7, weights7, by decide +kernel⟩, fun _ h => absurd h List.not_mem_nil⟩

/-- Every set without a minimal network is contained in one of the 7 maximal ones, up to exchanging `A` and `B`. -/
theorem cover7 : ∀ s < 8192, hasMin s = false → ∃ t ∈ maximal7, sub s t = true ∨ sub (swMask s) t = true := by
  have h : ∀ a < 128, ∀ b < 64, hasMin (64 * a + b) = false →
      (maximal7.any fun t => sub (64 * a + b) t || sub (swMask (64 * a + b)) t) = true := by decide +kernel
  intro s hs hm
  have e : 64 * (s / 64) + s % 64 = s := Nat.div_add_mod s 64
  have := h (s / 64) (by omega) (s % 64) (by omega)
  rw [e] at this
  simpa using this hm

/-! ### Exchanging `A` and `B` -/

lemma testBit_swMask : ∀ s < 8192, ∀ i < 13, (swMask s).testBit (swTab.getD i 0) = s.testBit i := by
  have h : ∀ a < 128, ∀ b < 64, ((List.range 13).all fun i =>
      (swMask (64 * a + b)).testBit (swTab.getD i 0) == (64 * a + b).testBit i) = true := by decide +kernel
  intro s hs i hi
  have e : 64 * (s / 64) + s % 64 = s := Nat.div_add_mod s 64
  have := h (s / 64) (by omega) (s % 64) (by omega)
  rw [e, List.all_eq_true] at this
  exact eq_of_beq (this i (List.mem_range.2 hi))

lemma swMask_invol : ∀ s < 8192, swMask s < 8192 ∧ swMask (swMask s) = s := by
  have h : ∀ a < 128, ∀ b < 64, swMask (64 * a + b) < 8192 ∧ swMask (swMask (64 * a + b)) = 64 * a + b := by decide +kernel
  intro s hs
  have e : 64 * (s / 64) + s % 64 = s := Nat.div_add_mod s 64
  have := h (s / 64) (by omega) (s % 64) (by omega)
  rwa [e] at this

/-- The reaction with `A` and `B` exchanged. -/
def swE (e : List ℕ × List ℕ) : List ℕ × List ℕ := (sw e.1, sw e.2)

lemma swE_pairs : ∀ p ∈ pairs.zipIdx, p.2 < 13 ∧ ∃ q ∈ pairs.zipIdx, q.2 = swTab.getD p.2 0 ∧
    (swE p.1 = q.1 ∧ swE (p.1.2, p.1.1) = (q.1.2, q.1.1) ∨ swE p.1 = (q.1.2, q.1.1) ∧ swE (p.1.2, p.1.1) = q.1) := by
  decide +kernel

lemma swE_mem {s : ℕ} (hs : s < 8192) {e : List ℕ × List ℕ} (he : e ∈ netOf s) : swE e ∈ netOf (swMask s) := by
  obtain ⟨p, hp, hb, h'⟩ := mem_netOf.1 he
  obtain ⟨h13, q, hq, hi, h⟩ := swE_pairs p hp
  refine mem_netOf.2 ⟨q, hq, by rw [hi, testBit_swMask s hs _ h13]; exact hb, ?_⟩
  rcases h' with rfl | rfl <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr h1
  · exact Or.inr h2
  · exact Or.inl h2

lemma cx_full : ∀ e ∈ netOf 8191, TwoTanks.sw (cx e.1) = cx (swE e).1 ∧ TwoTanks.sw (cx e.2) = cx (swE e).2 ∧ swE (swE e) = e := by
  decide +kernel

lemma sub_full : ∀ s < 8192, sub s 8191 = true := by
  intro s hs
  have : s &&& 8191 = s := by
    have := Nat.and_two_pow_sub_one_eq_mod s 13
    rw [show 2 ^ 13 - 1 = 8191 from rfl] at this
    rw [this]; exact Nat.mod_eq_of_lt hs
  show Nat.beq (s &&& 8191) s = true; rw [this]; exact Nat.beq_refl s

lemma cx_sw {s : ℕ} (hs : s < 8192) {e : List ℕ × List ℕ} (he : e ∈ netOf s) :
    TwoTanks.sw (cx e.1) = cx (swE e).1 ∧ TwoTanks.sw (cx e.2) = cx (swE e).2 ∧ swE (swE e) = e :=
  cx_full e (netOf_mono (sub_full s hs) he)

/-! ### Uniqueness, all sizes -/

/-- **F2, all sizes.** A set of reversible reactions that contains none of the 13 minimal networks has at most one positive
steady state, for all rate constants `≥ 0`, inflows `> 0` and outflows `> 0`. -/
theorem unique_of_not_hasMin (s : ℕ) (hs : s < 8192) (hm : hasMin s = false) (k : List ℕ × List ℕ → ℝ)
    (u d x y : Fin 2 → ℝ) (hk : ∀ e ∈ netOf s, 0 ≤ k e) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) (hfx : ∀ i, fieldR (netOf s) k u d x i = 0) (hfy : ∀ i, fieldR (netOf s) k u d y i = 0) : x = y := by
  simp only [fieldR_eq] at hfx hfy
  obtain ⟨t, ht, h⟩ := cover7 s hs hm
  obtain ⟨R, hW, hR⟩ := families t ht
  rcases h with h | h
  · exact unique_of_weights hW (fun ρ => hR _ (netOf_mono h (List.getElem_mem ρ.2)))
      (fun ρ => hk _ (List.getElem_mem ρ.2)) hu hd hx hy hfx hfy
  · refine unique_of_weights_sw hW (fun ρ => ?_) (fun ρ => hk _ (List.getElem_mem ρ.2)) hu hd hx hy hfx hfy
    have he : (netOf s)[ρ] ∈ netOf s := List.getElem_mem ρ.2
    obtain ⟨h1, h2, -⟩ := cx_sw hs he
    rw [h1, h2]
    exact hR _ (netOf_mono h (swE_mem hs he))

/-! ### From the rational witnesses to `ℝ`, and the symmetry -/

lemma nodup_netOf (s : ℕ) : (netOf s).Nodup := by
  have h : (netOf 8191).Nodup := by decide +kernel
  refine h.sublist ?_
  have e : (pairs.zipIdx.filter fun p => Nat.testBit 8191 p.2) = pairs.zipIdx := by decide +kernel
  rw [netOf, netOf, e]
  exact List.filter_sublist.flatMap _

lemma perm_sw {s : ℕ} (hs : s < 8192) : ((netOf s).map swE).Perm (netOf (swMask s)) := by
  obtain ⟨hs', hi⟩ := swMask_invol s hs
  refine (List.perm_ext_iff_of_nodup ?_ (nodup_netOf _)).2 fun e => ⟨fun h => ?_, fun h => ?_⟩
  · refine List.Nodup.map_on (fun a ha b hb hab => ?_) (nodup_netOf _)
    rw [← (cx_sw hs ha).2.2, hab, (cx_sw hs hb).2.2]
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
    exact swE_mem hs ha
  · have := swE_mem hs' h
    rw [hi] at this
    exact List.mem_map.2 ⟨swE e, this, (cx_sw hs' h).2.2⟩

lemma fieldR_sw {s : ℕ} (hs : s < 8192) (k : List ℕ × List ℕ → ℝ) (u d x : Fin 2 → ℝ) (h : ∀ i, fieldR (netOf s) k u d x i = 0) :
    ∀ i, fieldR (netOf (swMask s)) (fun e => k (swE e)) (TwoTanks.sw u) (TwoTanks.sw d) (TwoTanks.sw x) i = 0 := by
  have key : ∀ i j : Fin 2, (∀ v : Cx, TwoTanks.sw v i = v j) →
      ((netOf (swMask s)).map fun e => k (swE e) * F.mono (TwoTanks.sw x) (cx e.1) * ((cx e.2 i : ℝ) - cx e.1 i)).sum =
      ((netOf s).map fun e => k e * F.mono x (cx e.1) * ((cx e.2 j : ℝ) - cx e.1 j)).sum := by
    intro i j hij
    rw [← ((perm_sw hs).map _).sum_eq, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    obtain ⟨h1, h2, h3⟩ := cx_sw hs he
    have hm : F.mono (TwoTanks.sw x) (cx (swE e).1) = F.mono x (cx e.1) := by
      rw [← h1, mono_two, mono_two]; exact mul_comm _ _
    simp only [Function.comp, h3, hm]
    rw [← h1, ← h2, hij, hij]
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [fieldR, key 0 1 fun _ => rfl]; exact h 1
  · rw [fieldR, key 1 0 fun _ => rfl]; exact h 0

/-- Exchanging `A` and `B` keeps multistationarity. -/
theorem multistationaryR_sw {s : ℕ} (hs : s < 8192) (h : MultistationaryR (netOf s)) : MultistationaryR (netOf (swMask s)) := by
  obtain ⟨k, u, d, x, y, hk, hu, hd, hx, hy, hne, hfx, hfy⟩ := h
  obtain ⟨hs', hi⟩ := swMask_invol s hs
  refine ⟨fun e => k (swE e), TwoTanks.sw u, TwoTanks.sw d, TwoTanks.sw x, TwoTanks.sw y, fun e he => hk _ ?_,
    Fin.forall_fin_two.2 ⟨hu 1, hu 0⟩, Fin.forall_fin_two.2 ⟨hd 1, hd 0⟩, Fin.forall_fin_two.2 ⟨hx 1, hx 0⟩,
    Fin.forall_fin_two.2 ⟨hy 1, hy 0⟩, fun h => hne ?_, fieldR_sw hs k u d x hfx, fieldR_sw hs k u d y hfy⟩
  · have := swE_mem hs' he
    rwa [hi] at this
  · funext i; fin_cases i
    · exact congrFun h 1
    · exact congrFun h 0

/-- A rational vector as a real one. -/
def rv (v : List ℚ) : Fin 2 → ℝ := ![((v.getD 0 0 : ℚ) : ℝ), ((v.getD 1 0 : ℚ) : ℝ)]

lemma mono_cast (x0 x1 : ℚ) (a : List ℕ) : ((mono [x0, x1] a : ℚ) : ℝ) = F.mono (rv [x0, x1]) (cx a) := by
  rw [mono_two]
  rcases a with _ | ⟨a0, _ | ⟨a1, t⟩⟩ <;> simp [mono, rv, cx]

/-- Rate constant of `e` in the list `k` that goes with `rx`. -/
def kOf : List (List ℕ × List ℕ) → List ℚ → List ℕ × List ℕ → ℚ
  | e :: rx, q :: k, e' => if e' = e then q else kOf rx k e'
  | _, _, _ => 1

lemma kOf_pos : ∀ (rx : List (List ℕ × List ℕ)) (k : List ℚ), (∀ q ∈ k, 0 < q) → ∀ e, 0 < kOf rx k e
  | [], _, _, _ => by simp [kOf]
  | _ :: _, [], _, _ => by simp [kOf]
  | e :: rx, q :: k, h, e' => by
    unfold kOf; split
    · exact h q List.mem_cons_self
    · exact kOf_pos rx k (fun q hq => h q (List.mem_cons_of_mem _ hq)) e'

lemma rate_cast (x0 x1 : ℚ) (i : Fin 2) : ∀ (rx : List (List ℕ × List ℕ)) (k : List ℚ), rx.Nodup → k.length = rx.length →
    ((rate [x0, x1] i (rx.zip k) : ℚ) : ℝ) =
      (rx.map fun e => ((kOf rx k e : ℚ) : ℝ) * F.mono (rv [x0, x1]) (cx e.1) * ((cx e.2 i : ℝ) - cx e.1 i)).sum
  | [], _, _, _ => by simp [rate]
  | _ :: _, [], _, h => by simp at h
  | (a, b) :: rx, q :: k, hn, h => by
    have ih := rate_cast x0 x1 i rx k (List.nodup_cons.1 hn).2 (by simpa using h)
    have hc : ∀ c : List ℕ, (cx c i : ℝ) = ((c.getD i 0 : ℕ) : ℝ) := by intro c; fin_cases i <;> rfl
    rw [List.zip_cons_cons, rate, List.map_cons, List.sum_cons, Rat.cast_add, ih, Rat.cast_mul, Rat.cast_mul, mono_cast]
    congr 1
    · simp [kOf, hc]
    · refine congrArg List.sum (List.map_congr_left fun e he => ?_)
      have : e ≠ (a, b) := fun h => (List.nodup_cons.1 hn).1 (h ▸ he)
      simp [kOf, this]

/-- The rational notion used by the witnesses of F1 implies the real one. -/
theorem Multistationary.toReal {rx : List (List ℕ × List ℕ)} (hn : rx.Nodup) (h : Multistationary 2 rx) : MultistationaryR rx := by
  obtain ⟨k, u, d, x, y, ⟨lk, hk⟩, ⟨lu, hu⟩, ⟨ld, hd⟩, ⟨lx, hx⟩, ⟨ly, hy⟩, hne, hfx, hfy⟩ := h
  obtain ⟨u0, u1, rfl⟩ := List.length_eq_two.1 lu
  obtain ⟨d0, d1, rfl⟩ := List.length_eq_two.1 ld
  obtain ⟨x0, x1, rfl⟩ := List.length_eq_two.1 lx
  obtain ⟨y0, y1, rfl⟩ := List.length_eq_two.1 ly
  have P : ∀ {a b : ℚ}, (∀ t ∈ [a, b], 0 < t) → ∀ i, 0 < rv [a, b] i := fun h =>
    Fin.forall_fin_two.2 ⟨Rat.cast_pos.2 (h _ (by simp)), Rat.cast_pos.2 (h _ (by simp))⟩
  have Z : ∀ {a b : ℚ}, rhs 2 rx k [u0, u1] [d0, d1] [a, b] = List.replicate 2 0 →
      ∀ i, fieldR rx (fun e => ((kOf rx k e : ℚ) : ℝ)) (rv [u0, u1]) (rv [d0, d1]) (rv [a, b]) i = 0 := by
    intro a b h
    have h' : u0 - d0 * a + rate [a, b] 0 (rx.zip k) = 0 ∧ u1 - d1 * b + rate [a, b] 1 (rx.zip k) = 0 := by
      simpa [rhs, List.range_succ] using h
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have := rate_cast a b 0 rx k hn lk
      rw [fieldR, ← this]; have h2 := congrArg (Rat.cast : ℚ → ℝ) h'.1; push_cast at h2; exact h2
    · have := rate_cast a b 1 rx k hn lk
      rw [fieldR, ← this]; have h2 := congrArg (Rat.cast : ℚ → ℝ) h'.2; push_cast at h2; exact h2
  refine ⟨_, _, _, rv [x0, x1], rv [y0, y1], fun e _ => Rat.cast_pos.2 (kOf_pos rx k hk e), P hu, P hd, P hx, P hy,
    fun h => hne ?_, Z hfx, Z hfy⟩
  have h0 : x0 = y0 := Rat.cast_injective (α := ℝ) (congrFun h 0)
  have h1 : x1 = y1 := Rat.cast_injective (α := ℝ) (congrFun h 1)
  rw [h0, h1]

/-- **Classification of the reversible networks, all sizes.** Each of the 8192 sets of reversible reactions is
multistationary if and only if it contains one of the 13 minimal networks, up to exchanging `A` and `B`. -/
theorem classification (s : ℕ) (hs : s < 8192) : MultistationaryR (netOf s) ↔ hasMin s = true := by
  constructor
  · rintro ⟨k, u, d, x, y, hk, hu, hd, hx, hy, hne, hfx, hfy⟩
    by_contra hm
    exact hne (unique_of_not_hasMin s hs (by simpa using hm) k u d x y (fun e he => (hk e he).le) hu hd hx hy hfx hfy)
  · intro hm
    have h := (multistationary_of_hasMin s hs hm).toMultistationary
    obtain ⟨hs', hi⟩ := swMask_invol s hs
    rw [rep] at h
    split at h
    · exact Multistationary.toReal (nodup_netOf _) h
    · have := multistationaryR_sw hs' (Multistationary.toReal (nodup_netOf _) h)
      rwa [hi] at this

/-- Sets without a minimal network, up to exchanging `A` and `B`, that use both species, with `r` reactions. -/
def uniq (r : ℕ) : List ℕ := (nets r).filter fun s => !hasMin s

/-- Of the 370 networks with four reversible reactions, 76 have at most one positive steady state. -/
theorem count_uniq4 : (uniq 4).length = 76 := by decide +kernel

/-- The same count for the other sizes: with 8 or more reactions there is none. -/
theorem count_uniq : (uniq 1).length = 6 ∧ (uniq 2).length = 33 ∧ (uniq 3).length = 70 ∧ (uniq 5).length = 46 ∧
    (uniq 6).length = 14 ∧ (uniq 7).length = 2 ∧ (uniq 8).length = 0 ∧ (uniq 9).length = 0 ∧ (uniq 10).length = 0 ∧
    (uniq 11).length = 0 ∧ (uniq 12).length = 0 ∧ (uniq 13).length = 0 := by decide +kernel

end CSTR.Coverage
