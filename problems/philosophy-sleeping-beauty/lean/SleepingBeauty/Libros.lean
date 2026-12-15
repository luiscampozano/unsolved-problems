import Mathlib

/-! Dutch books mínimos hallados por el motor (Z3) y comprobados de forma exacta por Lean.
Cada teorema dice: cada apuesta tiene valor ≥ 0 para el agente, y la suma pierde ≥ 1 en todos los mundos. -/

namespace SleepingBeauty.Libros

/-- Dutch book contra tercio+EDT-celda. Variante: mundo 0: chance 1/2, despertares [['a']]; mundo 1: chance 1/2, despertares [['a'], ['a']]. -/
theorem libro_tercio_EDT_celda :
    0 ≤ (1/2 : ℚ) * (3 : ℚ) + (1/2 : ℚ) * (-3 : ℚ) ∧
    0 ≤ (1/3 : ℚ) * (-4 : ℚ) + (4/3 : ℚ) * (1 : ℚ) ∧
    (1 : ℚ) * (3 : ℚ) + (1 : ℚ) * (-4 : ℚ) ≤ -1 ∧
    (1 : ℚ) * (-3 : ℚ) + (2 : ℚ) * (1 : ℚ) ≤ -1 := by
  norm_num

/-- Dutch book contra tercio+EDT-sim. Variante: mundo 0: chance 1/2, despertares [['a']]; mundo 1: chance 1/2, despertares [['a'], ['a']]. -/
theorem libro_tercio_EDT_sim :
    0 ≤ (1/2 : ℚ) * (3 : ℚ) + (1/2 : ℚ) * (-3 : ℚ) ∧
    0 ≤ (1/3 : ℚ) * (-4 : ℚ) + (4/3 : ℚ) * (1 : ℚ) ∧
    (1 : ℚ) * (3 : ℚ) + (1 : ℚ) * (-4 : ℚ) ≤ -1 ∧
    (1 : ℚ) * (-3 : ℚ) + (2 : ℚ) * (1 : ℚ) ≤ -1 := by
  norm_num

/-- Dutch book contra lewis+CDT. Variante: mundo 0: chance 1/2, despertares [['a']]; mundo 1: chance 1/2, despertares [['a'], ['a']]. -/
theorem libro_lewis_CDT :
    0 ≤ (1/2 : ℚ) * (-3 : ℚ) + (1/2 : ℚ) * (3 : ℚ) ∧
    0 ≤ (1/2 : ℚ) * (2 : ℚ) + (1/2 : ℚ) * (-2 : ℚ) ∧
    (1 : ℚ) * (-3 : ℚ) + (1 : ℚ) * (2 : ℚ) ≤ -1 ∧
    (1 : ℚ) * (3 : ℚ) + (2 : ℚ) * (-2 : ℚ) ≤ -1 := by
  norm_num

/-- Dutch book contra lewis+EDT-celda. Variante: mundo 0: chance 1/2, despertares [['a']]; mundo 1: chance 1/2, despertares [['a'], ['b']]. -/
theorem libro_lewis_EDT_celda :
    0 ≤ (1/2 : ℚ) * (-3 : ℚ) + (1/2 : ℚ) * (3 : ℚ) ∧
    0 ≤ (2/3 : ℚ) * (2 : ℚ) + (1/3 : ℚ) * (-4 : ℚ) ∧
    0 ≤ (0 : ℚ) * (0 : ℚ) + (1 : ℚ) * (0 : ℚ) ∧
    (1 : ℚ) * (-3 : ℚ) + (1 : ℚ) * (2 : ℚ) + (0 : ℚ) * (0 : ℚ) ≤ -1 ∧
    (1 : ℚ) * (3 : ℚ) + (1 : ℚ) * (-4 : ℚ) + (1 : ℚ) * (0 : ℚ) ≤ -1 := by
  norm_num

/-- Dutch book contra lewis+EDT-sim. Variante: mundo 0: chance 1/2, despertares [['a']]; mundo 1: chance 1/2, despertares [['a'], ['b']]. -/
theorem libro_lewis_EDT_sim :
    0 ≤ (1/2 : ℚ) * (-3 : ℚ) + (1/2 : ℚ) * (3 : ℚ) ∧
    0 ≤ (2/3 : ℚ) * (2 : ℚ) + (1/3 : ℚ) * (-4 : ℚ) ∧
    0 ≤ (0 : ℚ) * (0 : ℚ) + (1 : ℚ) * (0 : ℚ) ∧
    (1 : ℚ) * (-3 : ℚ) + (1 : ℚ) * (2 : ℚ) + (0 : ℚ) * (0 : ℚ) ≤ -1 ∧
    (1 : ℚ) * (3 : ℚ) + (1 : ℚ) * (-4 : ℚ) + (1 : ℚ) * (0 : ℚ) ≤ -1 := by
  norm_num

/-- Dutch book contra mitad+CDT. Variante: mundo 0: chance 1/2, despertares [['a']]; mundo 1: chance 1/2, despertares [['a'], ['a']]. -/
theorem libro_mitad_CDT :
    0 ≤ (1/2 : ℚ) * (-3 : ℚ) + (1/2 : ℚ) * (3 : ℚ) ∧
    0 ≤ (1/2 : ℚ) * (2 : ℚ) + (1/2 : ℚ) * (-2 : ℚ) ∧
    (1 : ℚ) * (-3 : ℚ) + (1 : ℚ) * (2 : ℚ) ≤ -1 ∧
    (1 : ℚ) * (3 : ℚ) + (2 : ℚ) * (-2 : ℚ) ≤ -1 := by
  norm_num

/-- Dutch book contra mitad+EDT-sim. Variante: mundo 0: chance 1/4, despertares [['a', 'm']]; mundo 1: chance 1/4, despertares [['b', 'm']]; mundo 2: chance 1/4, despertares [['a', 'm'], ['b']]; mundo 3: chance 1/4, despertares [['b', 'm'], ['a']]. -/
theorem libro_mitad_EDT_sim :
    0 ≤ (1/4 : ℚ) * (0 : ℚ) + (1/4 : ℚ) * (0 : ℚ) + (1/4 : ℚ) * (0 : ℚ) + (1/4 : ℚ) * (0 : ℚ) ∧
    0 ≤ (1/3 : ℚ) * (-4 : ℚ) + (0 : ℚ) * (0 : ℚ) + (0 : ℚ) * (0 : ℚ) + (0 : ℚ) * (-4 : ℚ) + (1/3 : ℚ) * (0 : ℚ) + (1/3 : ℚ) * (2 : ℚ) + (1/3 : ℚ) * (2 : ℚ) + (1/3 : ℚ) * (0 : ℚ) ∧
    0 ≤ (1/2 : ℚ) * (3 : ℚ) + (0 : ℚ) * (0 : ℚ) + (0 : ℚ) * (0 : ℚ) + (0 : ℚ) * (3 : ℚ) + (1/2 : ℚ) * (-3 : ℚ) + (0 : ℚ) * (0 : ℚ) + (0 : ℚ) * (0 : ℚ) + (0 : ℚ) * (-3 : ℚ) ∧
    0 ≤ (0 : ℚ) * (0 : ℚ) + (0 : ℚ) * (-4 : ℚ) + (1/3 : ℚ) * (-4 : ℚ) + (0 : ℚ) * (0 : ℚ) + (1/3 : ℚ) * (2 : ℚ) + (1/3 : ℚ) * (0 : ℚ) + (1/3 : ℚ) * (0 : ℚ) + (1/3 : ℚ) * (2 : ℚ) ∧
    0 ≤ (0 : ℚ) * (0 : ℚ) + (0 : ℚ) * (3 : ℚ) + (1/2 : ℚ) * (3 : ℚ) + (0 : ℚ) * (0 : ℚ) + (0 : ℚ) * (0 : ℚ) + (0 : ℚ) * (-3 : ℚ) + (1/2 : ℚ) * (-3 : ℚ) + (0 : ℚ) * (0 : ℚ) ∧
    (1 : ℚ) * (0 : ℚ) + (1 : ℚ) * (-4 : ℚ) + (1 : ℚ) * (3 : ℚ) + (0 : ℚ) * (0 : ℚ) + (0 : ℚ) * (0 : ℚ) ≤ -1 ∧
    (1 : ℚ) * (0 : ℚ) + (0 : ℚ) * (0 : ℚ) + (0 : ℚ) * (0 : ℚ) + (1 : ℚ) * (-4 : ℚ) + (1 : ℚ) * (3 : ℚ) ≤ -1 ∧
    (1 : ℚ) * (0 : ℚ) + (1 : ℚ) * (0 : ℚ) + (1 : ℚ) * (-3 : ℚ) + (1 : ℚ) * (2 : ℚ) + (0 : ℚ) * (0 : ℚ) ≤ -1 ∧
    (1 : ℚ) * (0 : ℚ) + (1 : ℚ) * (2 : ℚ) + (0 : ℚ) * (0 : ℚ) + (1 : ℚ) * (0 : ℚ) + (1 : ℚ) * (-3 : ℚ) ≤ -1 := by
  norm_num

end SleepingBeauty.Libros
