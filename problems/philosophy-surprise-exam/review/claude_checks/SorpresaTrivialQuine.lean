import SurpriseExam
open SurpriseExam.Nucleo SurpriseExam.Familia2 SurpriseExam.Familia3
theorem F2Q_S_trivial (N : Nat) (w : Fin (N+1)) : (m_F2Q N).S w := by
  intro d hd hK
  have hd' : w.val = d.val := hd
  have hl := d.isLt
  have h := hK ⟨N, Nat.lt_succ_self N⟩ (Or.inr ⟨by omega, by change d.val ≤ N; omega⟩)
  have h' : N = d.val := h
  omega
/-- otro modelo sin K_0 E que si reduce: mundos 0,1 = dia; 2 = sin examen; {0,2} | {1} -/
def mQ2 : Modelo (Fin 3) 2 where
  E d w := w.val = d.val
  R t w v := (t.val = 0 ∧ (w.val = 1 ↔ v.val = 1)) ∨ (t.val ≠ 0 ∧ w.val = v.val)
theorem mQ2_reduce :
    mQ2.E_exacto 0 ∧ mQ2.S 0 ∧ ¬ mQ2.K_Anuncio (by decide) 0 ∧ mQ2.R 0 0 0 ∧ ¬ mQ2.R 0 0 1
    ∧ mQ2.T_global ∧ mQ2.KK_global ∧ mQ2.Obs_global ∧ mQ2.Ret_global := by
  repeat unfold Modelo.K_Anuncio
  unfold Modelo.Anuncio Modelo.T_global Modelo.KK_global Modelo.Obs_global Modelo.Ret_global
  unfold Modelo.E_exacto Modelo.S
  unfold Modelo.K
  unfold mQ2
  dsimp only
  refine ⟨⟨⟨0, rfl⟩, by decide⟩, by decide, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro h
  obtain ⟨⟨⟨d, hd⟩, _⟩, _⟩ := h 2 (Or.inl ⟨rfl, by decide⟩)
  have := d.isLt
  have h2 : (2:Nat) = d.val := hd
  omega
#print axioms F2Q_S_trivial
#print axioms mQ2_reduce
