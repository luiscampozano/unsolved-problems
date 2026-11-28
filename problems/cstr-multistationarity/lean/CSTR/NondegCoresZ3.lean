import CSTR.Nondeg

/-!
# Minimal cores (atoms) of the three networks found multistationary by Z3 (724, 772, 845)

Z3 decides that deleting any reaction or species destroys multistationarity (`catalog/z3_atoms.json`).
-/

namespace CSTR.CoresZ3.Nondeg

open CSTR

/-- Core of network 724: A → A + B ; B → A ; A → 2C ; 2C → A (with all inflows and outflows). det J = 37/36 and -37/36. -/
theorem core_724 : NondegMultistationary 3 [([1, 0, 0], [1, 1, 0]), ([0, 1, 0], [1, 0, 0]), ([1, 0, 0], [0, 0, 2]), ([0, 0, 2], [1, 0, 0])] :=
  ⟨[(1 : ℚ), (17/16 : ℚ), (17/8 : ℚ), (1 : ℚ)], [(3/32 : ℚ), (1/9 : ℚ), (1/16 : ℚ)], [(1/32 : ℚ), (7/144 : ℚ), (37/16 : ℚ)],
   [(1 : ℚ), (1 : ℚ), (1 : ℚ)], [(3/8 : ℚ), (7/16 : ℚ), (1/2 : ℚ)], by decide +kernel⟩

/-- Core of network 772: A → A + B ; C → A ; 2B → 2C (with all inflows and outflows). det J = 5/768 and -5/768. -/
theorem core_772 : NondegMultistationary 3 [([1, 0, 0], [1, 1, 0]), ([0, 0, 1], [1, 0, 0]), ([0, 2, 0], [0, 0, 2])] :=
  ⟨[(1 : ℚ), (1/8 : ℚ), (1/16 : ℚ)], [(1/72 : ℚ), (1/16 : ℚ), (1/40 : ℚ)], [(5/36 : ℚ), (15/16 : ℚ), (1/40 : ℚ)],
   [(1 : ℚ), (1 : ℚ), (1 : ℚ)], [(7/16 : ℚ), (1/2 : ℚ), (3/8 : ℚ)], by decide +kernel⟩

/-- Core of network 845: A → A + B ; 2C → A ; B → C (with all inflows and outflows). det J = 35/768 and -35/768. -/
theorem core_845 : NondegMultistationary 3 [([1, 0, 0], [1, 1, 0]), ([0, 0, 2], [1, 0, 0]), ([0, 1, 0], [0, 0, 1])] :=
  ⟨[(1 : ℚ), (1/8 : ℚ), (17/16 : ℚ)], [(1/40 : ℚ), (1/9 : ℚ), (1/128 : ℚ)], [(3/20 : ℚ), (7/144 : ℚ), (105/128 : ℚ)],
   [(1 : ℚ), (1 : ℚ), (1 : ℚ)], [(3/8 : ℚ), (7/16 : ℚ), (1/2 : ℚ)], by decide +kernel⟩

end CSTR.CoresZ3.Nondeg
