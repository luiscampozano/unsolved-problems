/-
F0 — Comprobación de herramientas (no es parte del resultado).
Espacio de "mundos centrados" de la Bella Durmiente (Elga 2000, Analysis 60(2):143–147, p. 144):
H1 = cara-lunes, T1 = sello-lunes, T2 = sello-martes.
Aquí solo se verifica que el entorno compila y que la aritmética racional funciona.
-/
import Mathlib.Tactic

namespace SleepingBeauty

inductive Despertar | H1 | T1 | T2
  deriving DecidableEq, Repr

/-- Comprobación trivial: si P(H1)=P(T1)=P(T2) y suman 1, cada una vale 1/3. -/
theorem prueba_entorno (h t1 t2 : ℚ) (hs : h + t1 + t2 = 1) (e1 : h = t1) (e2 : t1 = t2) :
    h = 1 / 3 := by
  subst e1; subst e2; linarith

end SleepingBeauty
