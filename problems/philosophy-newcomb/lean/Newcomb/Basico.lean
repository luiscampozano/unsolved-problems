/-
F0 — Comprobación de herramientas (no es parte del resultado).
Tabla 2×2 de Newcomb: tu elección y ∈ {AB, B} y la predicción g ∈ {AB, B}
(Wolpert y Benford, preprint arXiv 0904.2540v3, §2, p. 4; apéndice, p. 20).
Aquí solo se verifica que el entorno compila y que la aritmética racional funciona.
-/
import Mathlib.Tactic

namespace Newcomb

inductive Opcion | AB | B
  deriving DecidableEq, Repr

/-- Comprobación trivial: con los pagos de Nozick y un predictor de exactitud α,
la utilidad esperada condicional de una caja (10⁶·α) supera a la de dos cajas
(1000·α + 1001000·(1−α)) cuando α = 3/4. -/
theorem prueba_entorno : (1000000 : ℚ) * (3/4) > 1000 * (3/4) + 1001000 * (1 - 3/4) := by
  norm_num

end Newcomb
