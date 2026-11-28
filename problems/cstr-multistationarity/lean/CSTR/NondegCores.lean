import CSTR.Nondeg

/-!
# Minimal multistationary cores of the four new two-species networks

Each core is an irreversible three-reaction network; no sub-network with one or two directed
reactions is multistationary (scripts/minimal_subcfstr.py).
-/

namespace CSTR.Cores.Nondeg

open CSTR

/-- A → 2A ; A → B ; A + B → 2A (with all inflows and outflows). Nondegenerate: det J = 5 and -5. -/
theorem core_92 : NondegMultistationary 2 [([1, 0], [2, 0]), ([1, 0], [0, 1]), ([1, 1], [2, 0])] :=
  ⟨[(15/7 : ℚ), (13/2 : ℚ), (5/2 : ℚ)], [(5/7 : ℚ), (1 : ℚ)], [(1 : ℚ), (2 : ℚ)],
   [(1/4 : ℚ), (1 : ℚ)], [(2 : ℚ), (2 : ℚ)], by decide +kernel⟩

/-- A → 2A ; A → B ; 2B → 2A (with all inflows and outflows). Nondegenerate: det J = 143521/240 and -143521/240. -/
theorem core_93 : NondegMultistationary 2 [([1, 0], [2, 0]), ([1, 0], [0, 1]), ([0, 2], [2, 0])] :=
  ⟨[(1639/15 : ℚ), (2345/16 : ℚ), (505/512 : ℚ)], [(101/15 : ℚ), (1 : ℚ)], [(1 : ℚ), (29 : ℚ)],
   [(1/4 : ℚ), (6/5 : ℚ)], [(1 : ℚ), (4 : ℚ)], by decide +kernel⟩

/-- A → 2A ; A → B ; 2B → A + B (with all inflows and outflows). Nondegenerate: det J = 472115/366 and -472115/366. -/
theorem core_94 : NondegMultistationary 2 [([1, 0], [2, 0]), ([1, 0], [0, 1]), ([0, 2], [1, 1])] :=
  ⟨[(1651/6 : ℚ), (19355/61 : ℚ), (123/122 : ℚ)], [(41/6 : ℚ), (1 : ℚ)], [(1 : ℚ), (47 : ℚ)],
   [(1/5 : ℚ), (4/3 : ℚ)], [(1 : ℚ), (6 : ℚ)], by decide +kernel⟩

/-- A → 2A ; A + B → A ; A + B → B (with all inflows and outflows). Nondegenerate: det J = -15/8 and 15/8. -/
theorem core_109 : NondegMultistationary 2 [([1, 0], [2, 0]), ([1, 1], [1, 0]), ([1, 1], [0, 1])] :=
  ⟨[(13/8 : ℚ), (5/4 : ℚ), (15/16 : ℚ)], [(5 : ℚ), (12 : ℚ)], [(1 : ℚ), (1 : ℚ)],
   [(4 : ℚ), (2 : ℚ)], [(8/5 : ℚ), (4 : ℚ)], by decide +kernel⟩

end CSTR.Cores.Nondeg
