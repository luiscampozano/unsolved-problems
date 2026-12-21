import CSTR.Nondeg

/-!
# Multistationary networks: two species, 2 reversible reactions

Each theorem gives explicit positive rate constants and two different positive steady states,
both nondegenerate, checked by the Lean kernel (scripts/f1_lean.py, catalog/f1_witnesses.json).
-/

namespace CSTR.W2_1

/-- Network 2.12: 0 ⇄ A + B ; A ⇄ 2A. -/
theorem net_2_12 : NondegMultistationary 2 [([0, 0], [1, 1]), ([1, 1], [0, 0]), ([1, 0], [2, 0]), ([2, 0], [1, 0])] :=
  ⟨[(5/4 : ℚ), (27/8 : ℚ), (15439/1120 : ℚ), (2241/2240 : ℚ)], [(1 : ℚ), (46 : ℚ)], [(1 : ℚ), (9/2 : ℚ)],
   [(10/3 : ℚ), (3 : ℚ)], [(8 : ℚ), (3/2 : ℚ)], by decide +kernel⟩

/-- Network 2.23: A ⇄ 2A ; A ⇄ 2B. -/
theorem net_2_23 : NondegMultistationary 2 [([1, 0], [2, 0]), ([2, 0], [1, 0]), ([1, 0], [0, 2]), ([0, 2], [1, 0])] :=
  ⟨[(25/2 : ℚ), (3 : ℚ), (51/2 : ℚ), (1 : ℚ)], [(1 : ℚ), (1 : ℚ)], [(1 : ℚ), (5 : ℚ)],
   [(1/3 : ℚ), (2 : ℚ)], [(1 : ℚ), (4 : ℚ)], by decide +kernel⟩

/-- Network 2.30: A ⇄ A + B ; A ⇄ 2B. -/
theorem net_2_30 : NondegMultistationary 2 [([1, 0], [1, 1]), ([1, 1], [1, 0]), ([1, 0], [0, 2]), ([0, 2], [1, 0])] :=
  ⟨[(12 : ℚ), (1 : ℚ), (16/11 : ℚ), (400/11 : ℚ)], [(1 : ℚ), (1 : ℚ)], [(1 : ℚ), (64 : ℚ)],
   [(1 : ℚ), (1/5 : ℚ)], [(4/3 : ℚ), (1/4 : ℚ)], by decide +kernel⟩

/-- Network 2.33: A ⇄ A + B ; 2A ⇄ A + B. -/
theorem net_2_33 : NondegMultistationary 2 [([1, 0], [1, 1]), ([1, 1], [1, 0]), ([2, 0], [1, 1]), ([1, 1], [2, 0])] :=
  ⟨[(167/3 : ℚ), (20/3 : ℚ), (64/63 : ℚ), (268/7 : ℚ)], [(1 : ℚ), (1 : ℚ)], [(47 : ℚ), (2 : ℚ)],
   [(3/2 : ℚ), (5/4 : ℚ)], [(3/5 : ℚ), (6/5 : ℚ)], by decide +kernel⟩

/-- Network 2.37: A ⇄ 2B ; 2A ⇄ A + B. -/
theorem net_2_37 : NondegMultistationary 2 [([1, 0], [0, 2]), ([0, 2], [1, 0]), ([2, 0], [1, 1]), ([1, 1], [2, 0])] :=
  ⟨[(233/44 : ℚ), (15/11 : ℚ), (25/28 : ℚ), (611/28 : ℚ)], [(1 : ℚ), (1 : ℚ)], [(9/2 : ℚ), (13/2 : ℚ)],
   [(2/5 : ℚ), (1/3 : ℚ)], [(2 : ℚ), (1/2 : ℚ)], by decide +kernel⟩

/-- Network 2.34: A ⇄ A + B ; 2A ⇄ 2B. -/
theorem net_2_34 : NondegMultistationary 2 [([1, 0], [1, 1]), ([1, 1], [1, 0]), ([2, 0], [0, 2]), ([0, 2], [2, 0])] :=
  ⟨[(861/22 : ℚ), (10/11 : ℚ), (95/96 : ℚ), (119/24 : ℚ)], [(1 : ℚ), (1 : ℚ)], [(32 : ℚ), (4 : ℚ)],
   [(4 : ℚ), (4 : ℚ)], [(1/2 : ℚ), (5/4 : ℚ)], by decide +kernel⟩

/-- Network 2.38: A ⇄ 2B ; 2A ⇄ 2B. -/
theorem net_2_38 : NondegMultistationary 2 [([1, 0], [0, 2]), ([0, 2], [1, 0]), ([2, 0], [0, 2]), ([0, 2], [2, 0])] :=
  ⟨[(17 : ℚ), (9/8 : ℚ), (7/2 : ℚ), (279/128 : ℚ)], [(1 : ℚ), (1 : ℚ)], [(1 : ℚ), (6 : ℚ)],
   [(1/2 : ℚ), (4/3 : ℚ)], [(5/2 : ℚ), (4 : ℚ)], by decide +kernel⟩

/-- Network 2.35: A ⇄ A + B ; A + B ⇄ 2B. -/
theorem net_2_35 : NondegMultistationary 2 [([1, 0], [1, 1]), ([1, 1], [1, 0]), ([1, 1], [0, 2]), ([0, 2], [1, 1])] :=
  ⟨[(24 : ℚ), (1 : ℚ), (1 : ℚ), (2 : ℚ)], [(1 : ℚ), (1 : ℚ)], [(11 : ℚ), (5 : ℚ)],
   [(1 : ℚ), (5/2 : ℚ)], [(1/4 : ℚ), (1 : ℚ)], by decide +kernel⟩

/-- Network 2.39: A ⇄ 2B ; A + B ⇄ 2B. -/
theorem net_2_39 : NondegMultistationary 2 [([1, 0], [0, 2]), ([0, 2], [1, 0]), ([1, 1], [0, 2]), ([0, 2], [1, 1])] :=
  ⟨[(102/7 : ℚ), (15/14 : ℚ), (183/2 : ℚ), (789/4 : ℚ)], [(1 : ℚ), (1 : ℚ)], [(1 : ℚ), (26 : ℚ)],
   [(4 : ℚ), (2 : ℚ)], [(1/2 : ℚ), (1/3 : ℚ)], by decide +kernel⟩

end CSTR.W2_1
