import SurpriseExam
/-! Auditoría Claude (2026-12-22): ¿es trivial la sorpresa `S_K` de F3-MIX?
`R_K` solo distingue mundos por los días ya observados. Si existe un mundo sin examen, la
sorpresa respecto de `K` vale en todo mundo con examen único, sin importar el anuncio ni la
creencia. Por eso `Anuncio_K` se reduce a `E_exacto`. -/
open SurpriseExam.Nucleo SurpriseExam.Familia3

theorem S_K_trivial {W : Type} {N : Nat} (M : ModeloPlaus W N)
    (wn : W) (hwn : ∀ j : Fin N, ¬ M.E j wn)
    (w : W) (hu : ∀ i j : Fin N, M.E i w → M.E j w → i = j) :
    M.aModeloK.S w := by
  intro d hd hK
  apply hwn d
  apply hK wn
  intro j hj
  constructor
  · intro hjw
    have := hu j d hjw hd
    have := congrArg Fin.val this
    omega
  · intro hjn; exact absurd hjn (hwn j)

/-- Consecuencia: en `m_F3KB_dos_niveles N`, `Anuncio_K w ↔ E_exacto w` para todo `w`. -/
theorem anuncioK_es_E_exacto (N : Nat) (w : Fin (N + 1)) :
    (m_F3KB_dos_niveles N).aModeloK.Anuncio w ↔ (m_F3KB_dos_niveles N).aModeloK.E_exacto w := by
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, S_K_trivial _ ⟨N, Nat.lt_succ_self N⟩ ?_ w h.2⟩
    intro j hj
    have hj' : N = j.val := hj
    have := j.isLt
    omega
