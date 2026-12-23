/-! El alumno es CUALQUIER regla `f`: `f t = true` si la vispera del dia `t`, sin examen aun, espera el examen manana. -/
namespace Ronda2.Juego
/-- El examen del dia `d` lo sorprende si esa vispera no lo esperaba. -/
def sorprende {N : Nat} (f : Fin N → Bool) (d : Fin N) : Prop := f d = false
/-- Nunca lo sorprenden si y solo si espera el examen TODAS las noches. -/
theorem insorprendible_iff {N : Nat} (f : Fin N → Bool) :
    (∀ d, ¬ sorprende f d) ↔ ∀ t, f t = true := by
  constructor
  · intro h t; cases ht : f t with
    | true => rfl
    | false => exact absurd ht (h t)
  · intro h d hd; have := h d; unfold sorprende at hd; rw [hd] at this; cases this
/-- Si alguna noche no lo espera, el profesor puede cumplir su palabra ese dia. -/
theorem se_puede_cumplir {N : Nat} (f : Fin N → Bool) (h : ∃ t, f t = false) : ∃ d, sorprende f d := h
/-- Quien concluye "no habra examen" y deja de esperarlo es sorprendido cualquier dia. -/
theorem esceptico_siempre {N : Nat} (f : Fin N → Bool) (h : ∀ t, f t = false) : ∀ d, sorprende f d := h
/-- Ningun dia fijado de antemano sorprende a todas las reglas. -/
theorem ningun_dia_seguro {N : Nat} (d : Fin N) : ∃ f : Fin N → Bool, ¬ sorprende f d :=
  ⟨fun _ => true, by simp [sorprende]⟩
end Ronda2.Juego
