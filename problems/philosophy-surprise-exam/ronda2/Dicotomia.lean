import SurpriseExam
open SurpriseExam.Nucleo SurpriseExam.Familia3
namespace Ronda2

/-- El alumno solo sabe lo que ha observado (`R_K`). Si en UN caso el examen del ultimo dia es sorpresa,
entonces TODO examen, cualquier dia y en cualquier mundo del modelo, es sorpresa. -/
theorem ultimo_dia_sorpresa_implica_gratis {W : Type} {N : Nat} (hN : 0 < N) (M : ModeloPlaus W N)
    (w : W) (hw : M.E ⟨N - 1, by omega⟩ w) (huw : ∀ i j : Fin N, M.E i w → M.E j w → i = j)
    (hS : M.aModeloK.S w) :
    ∀ u : W, (∀ i j : Fin N, M.E i u → M.E j u → i = j) → M.aModeloK.S u := by
  have hnK := hS ⟨N - 1, by omega⟩ hw
  have hex : ∃ v, M.R_K ⟨N - 1, by omega⟩ w v ∧ ¬ M.E ⟨N - 1, by omega⟩ v := by
    apply Classical.byContradiction
    intro h
    apply hnK
    intro v hv
    exact Classical.byContradiction fun hne => h ⟨v, hv, hne⟩
  obtain ⟨v, hv, hne⟩ := hex
  have hvn : ∀ j : Fin N, ¬ M.E j v := by
    intro j hj
    by_cases h : j.val < N - 1
    · have := huw j _ ((hv j h).2 hj) hw
      rw [this] at h; simp at h
    · have : j = ⟨N - 1, by omega⟩ := Fin.ext (by have := j.isLt; simp; omega)
      exact hne (this ▸ hj)
  intro u hu
  exact SurpriseExam.DiagnosticoF9b.DiagF9b_F3MIX_S_K_trivial M v hvn u hu

/-- Reciproco en contrapositiva: si la sorpresa puede fallar por razonamiento en algun mundo con un solo examen,
ningun examen el ultimo dia es sorpresa. -/
theorem si_puede_fallar_el_ultimo_no_sorprende {W : Type} {N : Nat} (hN : 0 < N) (M : ModeloPlaus W N)
    (u : W) (hu : ∀ i j : Fin N, M.E i u → M.E j u → i = j) (hf : ¬ M.aModeloK.S u)
    (w : W) (hw : M.E ⟨N - 1, by omega⟩ w) (huw : ∀ i j : Fin N, M.E i w → M.E j w → i = j) :
    ¬ M.aModeloK.S w :=
  fun hS => hf (ultimo_dia_sorpresa_implica_gratis hN M w hw huw hS u hu)
end Ronda2
#print axioms Ronda2.ultimo_dia_sorpresa_implica_gratis
#print axioms Ronda2.si_puede_fallar_el_ultimo_no_sorprende
#check @F3KB_colapso_RM_doxastico
