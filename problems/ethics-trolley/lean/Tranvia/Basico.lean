/-
F0 — Comprobación de herramientas (no es parte del resultado).
-/
import Mathlib.Tactic

namespace Tranvia

/-- Comprobación trivial: si actuar deja 1 muerto y no actuar deja 5, actuar deja menos muertes. -/
theorem prueba_entorno : (1 : ℕ) < 5 := by decide

end Tranvia
