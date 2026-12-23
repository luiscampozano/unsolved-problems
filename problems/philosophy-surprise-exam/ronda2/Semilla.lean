import SurpriseExam
open SurpriseExam.Nucleo
namespace Ronda2

/-- TRILEMA. `Cr` = actitud con que se recibe el anuncio; `Sa` = actitud con que se mide la sorpresa.
En la vispera del ultimo dia no pueden darse a la vez: (1) el alumno sigue confiando en que habra examen,
(2) un examen el ultimo dia seria sorpresa, (3) la sorpresa se mide con la misma vara, o una mas debil. -/
theorem trilema {W : Type} {N : Nat} (hN : 0 < N) (E : Fin N → W → Prop)
    (Cr Sa : (W → Prop) → W → Prop) (w : W)
    (cierre : ∀ P Q R : W → Prop, (∀ v, P v → Q v → R v) → Cr P w → Cr Q w → Cr R w)
    (observa : Cr (fun v => ∀ j : Fin N, j.val < N - 1 → ¬ E j v) w)
    (confia : Cr (fun v => ∃ d, E d v) w)
    (sorpresa : ¬ Sa (E ⟨N - 1, by omega⟩) w)
    (misma : Cr (E ⟨N - 1, by omega⟩) w → Sa (E ⟨N - 1, by omega⟩) w) : False := by
  apply sorpresa; apply misma
  refine cierre _ _ _ ?_ observa confia
  intro v h1 ⟨d, hd⟩
  by_cases h : d.val < N - 1
  · exact absurd hd (h1 d h)
  · have : d = ⟨N - 1, by omega⟩ := Fin.ext (by have := d.isLt; simp; omega)
    exact this ▸ hd

/-- Mundos: dia del examen y si hubo filtracion en la vispera; `none` = sin examen. -/
abbrev Mu (N : Nat) := Option (Fin N × Bool)
/-- Lo que el alumno sabe en la vispera del dia `t`. -/
def info {N : Nat} (t : Fin N) : Mu N → Mu N
  | none => none
  | some (d, l) => if d.val < t.val ∨ (d = t ∧ l = true) then some (d, l) else none
def mFil (N : Nat) : Modelo (Mu N) N where
  E d w := ∃ l, w = some (d, l)
  R t w v := info t w = info t v
def rango {N : Nat} : Mu N → Nat
  | some (_, false) => 0
  | _ => 1
def RB {N : Nat} (t : Fin N) (w v : Mu N) : Prop :=
  (mFil N).R t w v ∧ ∀ u, (mFil N).R t w u → rango v ≤ rango u

theorem S5_Obs_Ret (N : Nat) : (mFil N).T_global ∧ (mFil N).KK_global ∧ (mFil N).Obs_global ∧ (mFil N).Ret_global := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ h1 h2 => h1.trans h2, ?_, ?_⟩
  · intro t w hw v hR j hj ⟨l, hv⟩
    subst hv
    have h : info t w = some (j, l) := by
      have : info t w = info t (some (j, l)) := hR
      rw [this]; simp [info, hj]
    cases w with
    | none => simp [info] at h
    | some p =>
      obtain ⟨d, l'⟩ := p
      simp only [info] at h
      split at h
      · injection h with h; injection h with h1 h2; subst h1
        exact hw d hj ⟨l', rfl⟩
      · cases h
  · intro r t hrt w v hR
    have hR' : info t w = info t v := hR
    show info r w = info r v
    have key : ∀ x : Mu N, info r x = (match info t x with | none => none | some p => info r (some p)) := by
      intro x
      cases x with
      | none => rfl
      | some p =>
        obtain ⟨d, l⟩ := p
        by_cases h : d.val < t.val ∨ (d = t ∧ l = true)
        · simp [info, h]
        · have h' : ¬ (d.val < r.val ∨ (d = r ∧ l = true)) := by
            rintro (h1 | ⟨h1, _⟩)
            · exact h (Or.inl (by omega))
            · subst h1; exact h (Or.inl hrt)
          simp [info, h, h']
    rw [key w, key v, hR']

theorem E_exacto_dia (N : Nat) (d : Fin N) (l : Bool) : (mFil N).E_exacto (some (d, l)) := by
  refine ⟨⟨d, l, rfl⟩, ?_⟩
  rintro a b ⟨_, ha⟩ ⟨_, hb⟩
  injection ha with ha; injection hb with hb
  injection ha with h1 _; injection hb with h2 _
  exact h1.symm.trans h2

/-- Sin filtracion hay sorpresa, tambien el ultimo dia. -/
theorem S_sin_filtracion (N : Nat) (d : Fin N) : (mFil N).S (some (d, false)) := by
  rintro e ⟨l, he⟩ hK
  injection he with he; injection he with h1 h2; subst h1
  obtain ⟨_, h⟩ := hK none (by show info _ _ = info _ _; simp [info])
  cases h

/-- Con filtracion la sorpresa FALLA: no es trivial. -/
theorem S_falla_con_filtracion (N : Nat) (d : Fin N) : ¬ (mFil N).S (some (d, true)) := by
  intro h
  apply h d ⟨true, rfl⟩
  intro v hv
  have hv' : info d (some (d, true)) = info d v := hv
  cases v with
  | none => simp [info] at hv'
  | some p =>
    obtain ⟨e, l⟩ := p
    simp only [info] at hv'
    simp at hv'
    exact ⟨l, by rw [← hv'.2.1]⟩

/-- Un mundo de examen sin filtracion siempre es de los mas plausibles que quedan (dias <= d). -/
theorem RB_carac (N : Nat) (d t : Fin N) (ht : t.val ≤ d.val) (v : Mu N)
    (h : RB t (some (d, false)) v) : ∃ e : Fin N, v = some (e, false) ∧ t.val ≤ e.val := by
  have h0 := h.2 (some (d, false)) rfl
  have hR : info t (some (d, false)) = info t v := h.1
  have hn : info t (some (d, false)) = (none : Mu N) := by simp [info]; omega
  cases v with
  | none => simp [rango] at h0
  | some p =>
    obtain ⟨e, l⟩ := p
    cases l with
    | true => simp [rango] at h0
    | false =>
      refine ⟨e, rfl, ?_⟩
      rw [hn] at hR
      simp only [info] at hR
      split at hR
      · cases hR
      · rename_i hh; omega

/-- El alumno cree el anuncio completo (examen unico Y sorpresa) en TODA vispera hasta el examen. -/
theorem cree_anuncio (N : Nat) (d t : Fin N) (ht : t.val ≤ d.val) (v : Mu N)
    (h : RB t (some (d, false)) v) : (mFil N).Anuncio v := by
  obtain ⟨e, rfl, _⟩ := RB_carac N d t ht v h
  exact ⟨E_exacto_dia N e false, S_sin_filtracion N e⟩
/-- y la creencia es consistente: el mundo real esta entre los que cree posibles. -/
theorem creencia_veraz (N : Nat) (d t : Fin N) : RB t (some (d, false)) (some (d, false)) :=
  ⟨rfl, fun u _ => by simp [rango]⟩
/-- El anuncio informa: descarta el mundo sin examen y las filtraciones futuras. -/
theorem informa (N : Nat) (hN : 0 < N) (d : Fin N) :
    (mFil N).R ⟨0, hN⟩ (some (d, false)) none ∧ ¬ RB ⟨0, hN⟩ (some (d, false)) none ∧
    ∀ e : Fin N, 0 < e.val → (mFil N).R ⟨0, hN⟩ (some (d, false)) (some (e, true)) ∧ ¬ RB ⟨0, hN⟩ (some (d, false)) (some (e, true)) := by
  refine ⟨by show info _ _ = info _ _; simp [info], ?_, ?_⟩
  · intro h; have := h.2 (some (d, false)) rfl; simp [rango] at this
  · intro e he
    refine ⟨?_, ?_⟩
    · show info _ _ = info _ _
      have : e ≠ ⟨0, hN⟩ := fun h => by rw [h] at he; simp at he
      simp [info, this]
    · intro h; have := h.2 (some (d, false)) rfl; simp [rango] at this
/-- PRECIO: en la vispera del ultimo dia ya cree que el examen es manana. -/
theorem precio (N : Nat) (hN : 0 < N) (v : Mu N)
    (h : RB ⟨N - 1, by omega⟩ (some (⟨N - 1, by omega⟩, false)) v) : (mFil N).E ⟨N - 1, by omega⟩ v := by
  obtain ⟨e, rfl, he⟩ := RB_carac N _ _ (Nat.le_refl _) v h
  exact ⟨false, by congr; apply Fin.ext; have := e.isLt; simp at he ⊢; omega⟩
end Ronda2
#print axioms Ronda2.trilema
#print axioms Ronda2.S5_Obs_Ret
#print axioms Ronda2.cree_anuncio
#print axioms Ronda2.S_falla_con_filtracion
#print axioms Ronda2.informa
#print axioms Ronda2.precio
