import SurpriseExam
/-!
# Ronda 2, J3: puente entre las 16 variantes y la regla de alarma

Reglas de traducción: J1.5 y J3.0 del diario. `actitud t w`: en la víspera `t`, en el mundo `w`, vale `X_t(E_t)`.
`limpio t w`: en `w` no hubo examen antes de `t`. `absurda t w`: la actitud es contradictoria en esa víspera.
-/
namespace Ronda2.Puente
open SurpriseExam.Nucleo SurpriseExam.Familia1 SurpriseExam.Familia2 SurpriseExam.Familia3
open SurpriseExam.FidelidadF6b SurpriseExam.F6KR

structure Traduccion (W : Type) (N : Nat) where
  limpio  : Fin N → W → Prop
  actitud : Fin N → W → Prop
  absurda : Fin N → W → Prop

/-- La actitud da la regla `f`: toda víspera se alcanza y la respuesta es la misma en todos los mundos con esa historia. -/
def Traduccion.Da {W : Type} {N : Nat} (T : Traduccion W N) (f : Fin N → Prop) : Prop :=
  (∀ t, ∃ w, T.limpio t w) ∧ ∀ t w, T.limpio t w → (T.actitud t w ↔ f t)
/-- La actitud no es contradictoria en la víspera `t`. -/
def Traduccion.Sana {W : Type} {N : Nat} (T : Traduccion W N) (t : Fin N) : Prop :=
  ∀ w, T.limpio t w → ¬ T.absurda t w
/-- La actitud es contradictoria en la víspera `t`. -/
def Traduccion.Degenerada {W : Type} {N : Nat} (T : Traduccion W N) (t : Fin N) : Prop :=
  ∀ w, T.limpio t w → T.absurda t w

def nunca (N : Nat) : Fin N → Prop := fun _ => False
def siempre (N : Nat) : Fin N → Prop := fun _ => True
def soloUltima (N : Nat) : Fin N → Prop := fun t => t.val = N - 1
def dosUltimas (N : Nat) : Fin N → Prop := fun t => N - 2 ≤ t.val

/-- Traducción de todo `Modelo` con vísperas: `X_t(E_t) = K_t(E_t)`. -/
def deModelo {W : Type} {N : Nat} (M : Modelo W N) : Traduccion W N where
  limpio t w := ∀ j : Fin N, j.val < t.val → ¬ M.E j w
  actitud t w := M.K t (M.E t) w
  absurda t w := M.K t (fun _ => False) w

/-! ## Modelos con vísperas -/

/-- F2-Q (`m_F2Q`): nunca alarma. -/
theorem F2Q_nunca (N : Nat) :
    (deModelo (m_F2Q N)).Da (nunca N) ∧ ∀ t, (deModelo (m_F2Q N)).Sana t := by
  have lim : ∀ (t : Fin N) (w : Fin (N+1)), (deModelo (m_F2Q N)).limpio t w → t.val ≤ w.val := by
    intro t w h
    by_cases hlt : w.val < t.val
    · exact absurd rfl (h ⟨w.val, by omega⟩ hlt)
    · omega
  have ve : ∀ (t : Fin N) (w : Fin (N+1)), t.val ≤ w.val → (m_F2Q N).R t w ⟨N, by omega⟩ :=
    fun t w h => Or.inr ⟨h, by have := t.isLt; simp⟩
  refine ⟨⟨fun t => ⟨⟨N, by omega⟩, fun j _ h => ?_⟩, fun t w h => ⟨fun hK => ?_, False.elim⟩⟩, fun t w h hK => ?_⟩
  · have : N = j.val := h; have := j.isLt; omega
  · have : N = t.val := hK _ (ve t w (lim t w h)); have := t.isLt; omega
  · exact hK _ (ve t w (lim t w h))

/-- F2-B y F3-WS (`m_semana`, `N ≥ 2`): nunca alarma. -/
theorem semana_nunca (N : Nat) (hN : 2 ≤ N) :
    (deModelo (m_semana N)).Da (nunca N) ∧ ∀ t, (deModelo (m_semana N)).Sana t := by
  have lim : ∀ (t : Fin N) (w : Fin (N+1)), (deModelo (m_semana N)).limpio t w → t.val ≤ w.val := by
    intro t w h
    by_cases hlt : w.val < t.val
    · exact absurd rfl (h ⟨w.val, by omega⟩ hlt)
    · omega
  -- en toda víspera se ve un mundo cuyo examen no es `t`
  have ve : ∀ (t : Fin N) (w : Fin (N+1)), t.val ≤ w.val → ∃ v, (m_semana N).R t w v ∧ v.val ≠ t.val := by
    intro t w h
    have := t.isLt
    by_cases h0 : t.val = 0
    · exact ⟨⟨1, by omega⟩, by simp [m_semana, h0]; omega, by simp; omega⟩
    · refine ⟨⟨N, by omega⟩, ?_, by simp; omega⟩
      simp only [m_semana, h0, if_false]; exact Or.inr ⟨h, by simp⟩
  refine ⟨⟨fun t => ⟨⟨N, by omega⟩, fun j _ h => ?_⟩, fun t w h => ⟨fun hK => ?_, False.elim⟩⟩, fun t w h hK => ?_⟩
  · have : N = j.val := h; have := j.isLt; omega
  · obtain ⟨v, hv, hne⟩ := ve t w (lim t w h); exact hne (hK v hv)
  · obtain ⟨v, hv, _⟩ := ve t w (lim t w h); exact hK v hv

/-- F3-BS (`m_BS_lineal`): alarma todas las noches, sin contradicción. -/
theorem F3BS_siempre (N : Nat) :
    (deModelo (m_BS_lineal N).aModeloB).Da (siempre N) ∧ ∀ t, (deModelo (m_BS_lineal N).aModeloB).Sana t := by
  have ref : ∀ t : Fin N, ∀ w : Fin N, (deModelo (m_BS_lineal N).aModeloB).limpio t w → (m_BS_lineal N).R_K t w t := by
    intro t w h j hj
    refine ⟨fun e => absurd e (h j hj), fun e => ?_⟩
    have : t.val = j.val := e; omega
  have ge : ∀ t w v : Fin N, (deModelo (m_BS_lineal N).aModeloB).limpio t w → (m_BS_lineal N).R_K t w v → t.val ≤ v.val := by
    intro t w v h hR
    by_cases hlt : v.val < t.val
    · exact absurd ((hR v hlt).mpr rfl) (h v hlt)
    · omega
  refine ⟨⟨fun t => ⟨t, fun j hj e => ?_⟩, fun t w h => ⟨fun _ => trivial, fun _ v hv => ?_⟩⟩, fun t w h hK => ?_⟩
  · have : t.val = j.val := e; omega
  · have h1 := ge t w v h hv.1
    have h2 : v.val ≤ t.val := hv.2 t (ref t w h)
    show v.val = t.val; omega
  · exact hK t ⟨ref t w h, fun u hu => ge t w u h hu⟩

/-- F3-MIX, medir con saber: nunca alarma. -/
theorem F3MIX_medir_nunca (N : Nat) :
    (deModelo (m_F3KB_dos_niveles N).aModeloK).Da (nunca N) ∧
    ∀ t, (deModelo (m_F3KB_dos_niveles N).aModeloK).Sana t := by
  have ve : ∀ (t : Fin N) (w : Fin (N+1)), (deModelo (m_F3KB_dos_niveles N).aModeloK).limpio t w →
      (m_F3KB_dos_niveles N).R_K t w ⟨N, by omega⟩ := by
    intro t w h j hj
    refine ⟨fun e => absurd e (h j hj), fun e => ?_⟩
    have : N = j.val := e; have := j.isLt; omega
  refine ⟨⟨fun t => ⟨⟨N, by omega⟩, fun j _ h => ?_⟩, fun t w h => ⟨fun hK => ?_, False.elim⟩⟩, fun t w h hK => ?_⟩
  · have : N = j.val := h; have := j.isLt; omega
  · have : N = t.val := hK _ (ve t w h); have := t.isLt; omega
  · exact hK _ (ve t w h)

/-- F3-MIX, aceptar con creencia: alarma solo la última noche. -/
theorem F3MIX_aceptar_ultima (N : Nat) :
    (deModelo (m_F3KB_dos_niveles N).aModeloB).Da (soloUltima N) ∧
    ∀ t, (deModelo (m_F3KB_dos_niveles N).aModeloB).Sana t := by
  have rk : ∀ v : Fin (N+1), v.val < N → (m_F3KB_dos_niveles N).rank v = 0 := by
    intro v hv; simp [m_F3KB_dos_niveles, hv]
  have ve : ∀ (t : Fin N) (w v : Fin (N+1)), (deModelo (m_F3KB_dos_niveles N).aModeloB).limpio t w →
      t.val ≤ v.val → v.val < N → (m_F3KB_dos_niveles N).R_B t w v := by
    intro t w v h h1 h2
    refine ⟨fun j hj => ⟨fun e => absurd e (h j hj), fun e => ?_⟩, fun u _ => by rw [rk v h2]; omega⟩
    have : v.val = j.val := e; omega
  have inv : ∀ (t : Fin N) (w v : Fin (N+1)), (deModelo (m_F3KB_dos_niveles N).aModeloB).limpio t w →
      (m_F3KB_dos_niveles N).R_B t w v → t.val ≤ v.val ∧ v.val < N := by
    intro t w v h hv
    have ht := t.isLt
    constructor
    · by_cases hlt : v.val < t.val
      · exact absurd ((hv.1 ⟨v.val, by omega⟩ hlt).mpr rfl) (h ⟨v.val, by omega⟩ hlt)
      · omega
    · have hle := hv.2 ⟨t.val, by omega⟩ (ve t w ⟨t.val, by omega⟩ h (Nat.le_refl _) ht).1
      rw [rk ⟨t.val, by omega⟩ ht] at hle
      by_cases hlt : v.val < N
      · exact hlt
      · simp [m_F3KB_dos_niveles, hlt] at hle
  refine ⟨⟨fun t => ⟨⟨N, by omega⟩, fun j _ h => ?_⟩, fun t w h => ⟨fun hK => ?_, fun e v hv => ?_⟩⟩, fun t w h hK => ?_⟩
  · have : N = j.val := h; have := j.isLt; omega
  · have ht := t.isLt
    have : N - 1 = t.val := hK ⟨N - 1, by omega⟩ (ve t w _ h (by simp; omega) (by simp; omega))
    exact this.symm
  · have e' : t.val = N - 1 := e
    have := inv t w v h hv
    show v.val = t.val; omega
  · exact hK ⟨t.val, by have := t.isLt; omega⟩ (ve t w _ h (Nat.le_refl _) t.isLt)

open SurpriseExam.Familia5KK in
/-- F5-KK (`m_margen`): alarma solo la última noche. -/
theorem F5KK_ultima (N : Nat) :
    (deModelo (m_margen N)).Da (soloUltima N) ∧ ∀ t, (deModelo (m_margen N)).Sana t := by
  have lim : ∀ (t w : Fin N), (deModelo (m_margen N)).limpio t w → t.val ≤ w.val := by
    intro t w h
    by_cases hlt : w.val < t.val
    · exact absurd rfl (h w hlt)
    · omega
  have ref : ∀ (t w : Fin N), t.val ≤ w.val → (m_margen N).R t w w :=
    fun t w h => Or.inr ⟨h, h, by omega, by omega⟩
  refine ⟨⟨fun t => ⟨t, fun j hj e => ?_⟩, fun t w h => ⟨fun hK => ?_, fun e v hv => ?_⟩⟩, fun t w h hK => ?_⟩
  · have : t = j := e; subst this; omega
  · have hw := lim t w h
    have e1 : w = t := hK w (ref t w hw)
    show t.val = N - 1
    by_cases hlt : t.val + 1 < N
    · have : (⟨t.val + 1, hlt⟩ : Fin N) = t :=
        hK ⟨t.val + 1, hlt⟩ (Or.inr ⟨hw, by simp, by rw [e1]; simp; omega, by rw [e1]; simp⟩)
      have := congrArg Fin.val this; simp at this
    · have := t.isLt; omega
  · have e' : t.val = N - 1 := e
    have hw := lim t w h
    have := v.isLt
    rcases hv with ⟨h1, _⟩ | ⟨_, h2, _⟩
    · omega
    · exact Fin.ext (by omega)
  · exact hK w (ref t w (lim t w h))

open SurpriseExam.Familia4PAL in
/-- F4-PAL, medir (antes de actualizar): alarma solo la última noche. -/
theorem F4PAL_medir_ultima (N : Nat) :
    (deModelo (m_PAL (X_inicial N))).Da (soloUltima N) ∧ ∀ t, (deModelo (m_PAL (X_inicial N))).Sana t := by
  have lim : ∀ (t w : Fin N), (deModelo (m_PAL (X_inicial N))).limpio t w → t.val ≤ w.val := by
    intro t w h
    by_cases hlt : w.val < t.val
    · exact absurd rfl (h w hlt)
    · omega
  refine ⟨⟨fun t => ⟨t, fun j hj e => ?_⟩, fun t w h => ⟨fun hK => ?_, fun e v hv => ?_⟩⟩, fun t w h hK => ?_⟩
  · have : j = t := e; subst this; omega
  · have ht := t.isLt
    have : t = ⟨N - 1, by omega⟩ := hK ⟨N - 1, by omega⟩ ⟨trivial, Or.inr ⟨lim t w h, by simp; omega⟩⟩
    exact congrArg Fin.val this
  · have e' : t.val = N - 1 := e
    have hw := lim t w h
    have := v.isLt
    rcases hv.2 with ⟨h1, _⟩ | ⟨_, h2⟩
    · omega
    · exact Fin.ext (by omega)
  · exact hK w ⟨trivial, Or.inr ⟨lim t w h, lim t w h⟩⟩

open SurpriseExam.Familia4PAL in
/-- F4-PAL, aceptar (después de actualizar, `N ≥ 2`): alarma las dos últimas noches; la última es contradictoria. -/
theorem F4PAL_aceptar (N : Nat) (hN : 2 ≤ N) :
    let T := deModelo (m_PAL (paso_PAL (X_inicial N)))
    T.Da (dosUltimas N) ∧ (∀ t, t.val < N - 1 → T.Sana t) ∧ T.Degenerada ⟨N - 1, by omega⟩ := by
  intro T
  have lim : ∀ (t w : Fin N), T.limpio t w → t.val ≤ w.val := by
    intro t w h
    by_cases hlt : w.val < t.val
    · exact absurd rfl (h w hlt)
    · omega
  have viv : ∀ v : Fin N, paso_PAL (X_inicial N) v ↔ v.val < N - 1 := by
    intro v
    constructor
    · intro ⟨_, hs⟩
      obtain ⟨u, _, hu⟩ := (F4PAL_equivalencia_reduccion (X_inicial N) v).2.mp hs
      have := u.isLt; omega
    · intro h
      exact ⟨trivial, (F4PAL_equivalencia_reduccion (X_inicial N) v).2.mpr ⟨⟨N - 1, by omega⟩, trivial, by simpa using h⟩⟩
  refine ⟨⟨fun t => ⟨t, fun j hj e => ?_⟩, fun t w h => ⟨fun hK => ?_, fun e v hv => ?_⟩⟩, fun t ht w h hK => ?_, fun w h v hv => ?_⟩
  · have : j = t := e; subst this; omega
  · show N - 2 ≤ t.val
    by_cases hlt : t.val < N - 2
    · have : t = ⟨N - 2, by omega⟩ :=
        hK ⟨N - 2, by omega⟩ ⟨(viv _).mpr (by simp; omega), Or.inr ⟨lim t w h, by simp; omega⟩⟩
      have := congrArg Fin.val this; simp at this; omega
    · omega
  · have e' : N - 2 ≤ t.val := e
    have hw := lim t w h
    have h1 := (viv v).mp hv.1
    rcases hv.2 with ⟨h2, _⟩ | ⟨_, h2⟩
    · omega
    · exact Fin.ext (by omega)
  · exact hK t ⟨(viv t).mpr ht, Or.inr ⟨lim t w h, Nat.le_refl _⟩⟩
  · have hw := lim _ w h
    have h1 := (viv v).mp hv.1
    simp at hw
    rcases hv.2 with ⟨h2, _⟩ | ⟨_, h2⟩ <;> simp at h2 <;> omega

/-! ## J4: lo que la regla no ve -/
/-- **Acción y saber no coinciden.** En F3-MIX, la última noche el alumno avisa (cree) y sin embargo no sabe:
el examen no lo sorprende de acción y sí lo sorprende en el sentido de saber (Levy). -/
theorem avisa_sin_saber (N : Nat) (hN : 0 < N) (w : Fin (N + 1))
    (hw : (deModelo (m_F3KB_dos_niveles N).aModeloB).limpio ⟨N - 1, by omega⟩ w) :
    (m_F3KB_dos_niveles N).aModeloB.K ⟨N - 1, by omega⟩ ((m_F3KB_dos_niveles N).E ⟨N - 1, by omega⟩) w ∧
    ¬ (m_F3KB_dos_niveles N).aModeloK.K ⟨N - 1, by omega⟩ ((m_F3KB_dos_niveles N).E ⟨N - 1, by omega⟩) w :=
  ⟨((F3MIX_aceptar_ultima N).1.2 _ w hw).mpr rfl, fun h => ((F3MIX_medir_nunca N).1.2 _ w hw).mp h⟩
/-- En cambio, si la alarma sigue a la creencia, toda sorpresa de acción es también sorpresa de saber. -/
theorem accion_implica_saber {W : Type} {N : Nat} (M : ModeloPlaus W N) (t : Fin N) (w : W)
    (h : ¬ M.aModeloB.K t (M.E t) w) : ¬ M.aModeloK.K t (M.E t) w :=
  fun hK => h (fun v hv => hK v hv.1)
/-- **La regla no dice si el alumno aceptó el anuncio.** Los dos modelos dan "nunca avisa"; en uno el alumno
sabe el anuncio al empezar y en el otro no. -/
theorem misma_regla_distinta_aceptacion (N : Nat) (hN : 2 ≤ N) (d : Fin N) :
    (deModelo (m_semana N)).Da (nunca N) ∧ (deModelo (m_F2Q N)).Da (nunca N) ∧
    (m_semana N).K_Anuncio (by omega) ⟨d.val, by omega⟩ ∧ ¬ (m_F2Q N).K_Anuncio (by omega) ⟨d.val, by omega⟩ :=
  ⟨(semana_nunca N hN).1, (F2Q_nunca N).1, ((F2BC_semana_modelo N hN).2.2.2.2.2.2.2.1 d).2.2,
   ((F2Q_modelo_S5 N (by omega)).2.2.2.2.2.2.1 d).2.2⟩
end Ronda2.Puente

#print axioms Ronda2.Puente.F2Q_nunca
#print axioms Ronda2.Puente.semana_nunca
#print axioms Ronda2.Puente.F3BS_siempre
#print axioms Ronda2.Puente.F3MIX_medir_nunca
#print axioms Ronda2.Puente.F3MIX_aceptar_ultima
#print axioms Ronda2.Puente.F5KK_ultima
#print axioms Ronda2.Puente.F4PAL_medir_ultima
#print axioms Ronda2.Puente.F4PAL_aceptar
#print axioms Ronda2.Puente.avisa_sin_saber
#print axioms Ronda2.Puente.accion_implica_saber
#print axioms Ronda2.Puente.misma_regla_distinta_aceptacion
