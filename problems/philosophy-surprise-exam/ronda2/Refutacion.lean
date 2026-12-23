import SurpriseExam
open SurpriseExam.Nucleo SurpriseExam.Familia3
/-!
# Ronda 2, R2.4 — Intentos de refutar el teorema unificado y de colarse por la letra de NT

Cada teorema marca un límite: una hipótesis escondida, un caso vacío o una salida por definición.
La falta de orden total está en `Hipotesis.lean` (`HP1_parcial`).
-/
namespace Ronda2.Ref

/-! ## 1. Hipótesis escondida: siempre hay un mundo más plausible (`rank` en `Nat`) -/

/-- Con rangos enteros sin mínimo, el colapso falla: el alumno "cree" cualquier cosa, también lo falso. -/
theorem colapso_falla_sin_minimo (N : Nat) (hN : 0 < N) :
    let E : Fin N → Nat → Prop := fun d _ => d.val = 0
    let rank : Nat → Int := fun w => -(w : Int)
    let RB : Fin N → Nat → Nat → Prop := fun t w v => (∀ j : Fin N, j.val < t.val → (E j w ↔ E j v)) ∧
      ∀ u, (∀ j : Fin N, j.val < t.val → (E j w ↔ E j u)) → rank v ≤ rank u
    ∀ (P : Nat → Prop) (w0 : Nat), ∀ v, RB ⟨0, hN⟩ w0 v → P v := by
  intro E rank RB P w0 v hv
  have := hv.2 (v + 1) (fun _ _ => Iff.rfl)
  simp only [rank] at this
  omega

/-! ## 2. Caso vacío: "el último día no sorprende" se paga gratis si nunca se llega a él -/

theorem ultimo_vacuo (N : Nat) (hN : 2 ≤ N) :
    let M : ModeloPlaus Unit N := { E := fun d _ => d.val = 0, rank := fun _ => 0 }
    (∀ w, (∀ j : Fin N, j.val < N - 1 → ¬ M.E j w) → M.aModeloK.K ⟨N - 1, by omega⟩ (M.E ⟨N - 1, by omega⟩) w) ∧
    ¬ ∃ w, ∀ j : Fin N, j.val < N - 1 → ¬ M.E j w := by
  intro M
  have h : ∀ w, ¬ ∀ j : Fin N, j.val < N - 1 → ¬ M.E j w :=
    fun w hw => hw ⟨0, by omega⟩ (by simp; omega) rfl
  exact ⟨fun w hw => absurd hw (h w), fun ⟨w, hw⟩ => h w hw⟩

/-! ## 3. Letra de NT-Sorpresa: un segundo examen la cumple con `Sa` = saber (solo `N ≥ 3`) -/

/-- El mundo 1 tiene dos exámenes (días 1 y 2); el resto, uno; `N` no tiene ninguno. -/
def mDoble (N : Nat) : ModeloPlaus (Fin (N + 1)) N where
  E d w := w.val = d.val ∨ (w.val = 1 ∧ d.val = 2)
  rank w := if w.val = 0 then 0 else 1

/-- Con `N ≥ 3`, `Sa` = saber de observación y `Cr` = creencia: P2, P3, no P1, y las NT a la letra.
La sorpresa solo falla en el segundo examen de un mundo donde el anuncio ya es falso. -/
theorem doble_examen (N : Nat) (hN : 3 ≤ N) :
    let M := mDoble N
    let u : Fin N := ⟨N - 1, by omega⟩
    let limpio := fun w => ∀ j : Fin N, j.val < N - 1 → ¬ M.E j w
    (∀ w, limpio w → ¬ M.aModeloK.K u (M.E u) w) ∧
    (∀ w, limpio w → M.aModeloB.K u (M.E u) w → M.aModeloK.K u (M.E u) w) ∧
    (¬ ∀ w, limpio w → M.aModeloB.K u (fun v => ∃ d, M.E d v) w) ∧
    (∃ w d, M.E d w ∧ M.aModeloK.K d (M.E d) w) ∧
    (∃ w0, M.aModeloB.K ⟨0, by omega⟩ M.aModeloK.Anuncio w0) ∧
    (∃ a, M.E ⟨0, by omega⟩ a ∧ M.aModeloK.Anuncio a) ∧
    ¬ ∀ w, ∀ i j : Fin N, M.E i w → M.E j w → i = j := by
  intro M u limpio
  let none : Fin (N + 1) := ⟨N, by omega⟩
  have hn : ∀ j : Fin N, ¬ M.E j none := by
    intro j h; have := j.isLt
    rcases h with h | ⟨h, _⟩ <;> simp [none] at h <;> omega
  -- `none` es de lo más plausible en la víspera del último día
  have hB : ∀ w, limpio w → M.R_B u w none := by
    intro w hw
    refine ⟨fun j hj => ⟨fun h => absurd h (hw j hj), fun h => absurd h (hn j)⟩, ?_⟩
    intro x hx
    have hx0 : x.val ≠ 0 := fun h0 =>
      hw ⟨0, by omega⟩ (by simp; omega) ((hx ⟨0, by omega⟩ (by simp [u]; omega)).2 (Or.inl h0))
    show (if N = 0 then 0 else 1) ≤ (if x.val = 0 then 0 else 1)
    rw [if_neg hx0]; split <;> omega
  have hA0 : M.aModeloK.Anuncio ⟨0, by omega⟩ := by
    refine ⟨⟨⟨⟨0, by omega⟩, Or.inl rfl⟩, ?_⟩, ?_⟩
    · rintro i j (hi | ⟨hi, _⟩) (hj | ⟨hj, _⟩)
      · exact Fin.ext (Eq.trans (Eq.symm hi) hj)
      all_goals simp at *
    · rintro d (hd | ⟨hd, _⟩) hK
      · have hd' : 0 = d.val := hd
        exact hn d (hK none (fun j hj => by omega))
      · simp at hd
  refine ⟨fun w hw h => hn u (h none (hB w hw).1), fun w hw h => absurd (h none (hB w hw)) (hn u),
    ?_, ⟨⟨1, by omega⟩, ⟨2, by omega⟩, Or.inr ⟨rfl, rfl⟩, ?_⟩, ⟨⟨0, by omega⟩, ?_⟩,
    ⟨⟨0, by omega⟩, Or.inl rfl, hA0⟩, ?_⟩
  · intro h
    obtain ⟨d, hd⟩ := h none (fun j _ => hn j) none (hB none (fun j _ => hn j))
    exact hn d hd
  · intro v hv
    have := (hv ⟨1, by omega⟩ (by simp)).1 (Or.inl rfl)
    rcases this with h | ⟨h, _⟩
    · exact Or.inr ⟨h, rfl⟩
    · exact Or.inr ⟨h, rfl⟩
  · intro v hv
    have hr := hv.2 ⟨0, by omega⟩ (fun _ hj => absurd hj (Nat.not_lt_zero _))
    have : v = ⟨0, by omega⟩ := by
      apply Classical.byContradiction; intro hne
      have : v.val ≠ 0 := fun h => hne (Fin.ext h)
      change (if v.val = 0 then 0 else 1) ≤ (if (0 : Nat) = 0 then 0 else 1) at hr
      rw [if_neg this] at hr; simp at hr
    rw [this]; exact hA0
  · intro h
    have := congrArg Fin.val (h ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩))
    simp at this

/-! ## 4. Letra de NT-Obs: "lo que aceptó en `t = 0`" puede variar de un mundo a otro -/

/-- Mundos: día y tipo de alumno. El tipo `false` aceptó sin motivo "el examen es el día 0". -/
def Rtipo (N : Nat) (t : Fin N) (w v : Fin (N + 1) × Bool) : Prop :=
  v.2 = w.2 ∧ ((w.1.val < t.val ∧ v.1 = w.1) ∨ (t.val ≤ w.1.val ∧ t.val ≤ v.1.val ∧
    (w.2 = true → t.val < N - 1 → v.1.val < N) ∧ (w.2 = false → t.val = 0 → v.1.val = 0)))

/-- Con dos tipos de alumno hay testigo de H-P1 para todo `N ≥ 2` y una sola vara. La sorpresa
nunca falla para el alumno que oye el anuncio; solo falla para el otro. -/
theorem dos_alumnos (N : Nat) (hN : 2 ≤ N) :
    let E : Fin N → Fin (N + 1) × Bool → Prop := fun d w => w.1.val = d.val
    let J : Fin N → (Fin (N + 1) × Bool → Prop) → Fin (N + 1) × Bool → Prop :=
      fun t P w => ∀ v, Rtipo N t w v → P v
    let S := fun w => ∀ d, E d w → ¬ J d (E d) w
    let u : Fin N := ⟨N - 1, by omega⟩
    let limpio := fun w => ∀ j : Fin N, j.val < N - 1 → ¬ E j w
    (∀ w, limpio w → ¬ J u (E u) w) ∧ (¬ ∀ w, limpio w → J u (fun v => ∃ d, E d v) w) ∧
    (∀ t P w v, w.2 = v.2 → (∀ j : Fin N, j.val < t.val → (E j w ↔ E j v)) → J t P w → J t P v) ∧
    (∃ w d, E d w ∧ J d (E d) w) ∧
    (∃ w0, w0.2 = true ∧ E ⟨0, by omega⟩ w0 ∧ S w0 ∧ J ⟨0, by omega⟩ (fun v => (∃ d, E d v) ∧ S v) w0) ∧
    (∀ w, w.2 = true → S w) := by
  intro E J S u limpio
  have hu : ∀ w, limpio w → Rtipo N u w (⟨N, by omega⟩, w.2) := by
    intro w hw
    refine ⟨rfl, Or.inr ⟨?_, by simp [u], by intro _ h; simp [u] at h, by intro _ h; simp [u] at h; omega⟩⟩
    apply Classical.byContradiction; intro h
    exact hw ⟨w.1.val, by simp [u] at h; omega⟩ (by simp [u] at h ⊢; omega) rfl
  have hl : limpio (⟨N, by omega⟩, true) := by
    intro j _ he; have h' : N = j.val := he; have := j.isLt; omega
  have hS : ∀ w, w.2 = true → S w := by
    intro w hw d hd hJ
    have hd' : w.1.val = d.val := hd
    have hdl := d.isLt
    by_cases h : d.val < N - 1
    · have : N - 1 = d.val := hJ (⟨N - 1, by omega⟩, true) ⟨hw.symm, Or.inr ⟨by omega, by simp; omega,
        by intro _ _; simp; omega, by intro h; simp [hw] at h⟩⟩
      omega
    · have : N = d.val := hJ (⟨N, by omega⟩, true) ⟨hw.symm, Or.inr ⟨by omega, by simp,
        by intro _ h2; exact absurd h2 h, by intro h; simp [hw] at h⟩⟩
      omega
  refine ⟨fun w hw h => ?_, fun h => ?_, ?_, ⟨(⟨0, by omega⟩, false), ⟨0, by omega⟩, rfl, ?_⟩,
    ⟨(⟨0, by omega⟩, true), rfl, rfl, hS _ rfl, ?_⟩, hS⟩
  · have : N = N - 1 := h _ (hu w hw)
    omega
  · obtain ⟨d, hd⟩ := h _ hl _ (hu _ hl)
    have h' : N = d.val := hd
    have := d.isLt; omega
  · intro t P w v hwv hh hp x hx
    apply hp
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨hx1.trans hwv.symm, ?_⟩
    rw [hwv]
    by_cases hw : w.1.val < t.val
    · have hvw : v.1 = w.1 := Fin.ext ((hh ⟨w.1.val, by omega⟩ hw).1 rfl)
      rw [← hvw]; exact hx2
    · have hv : t.val ≤ v.1.val := by
        apply Classical.byContradiction; intro hv
        have : w.1.val = v.1.val := (hh ⟨v.1.val, by omega⟩ (by simp; omega)).2 rfl
        omega
      rcases hx2 with ⟨h, _⟩ | ⟨_, h⟩
      · omega
      · exact Or.inr ⟨by omega, h⟩
  · rintro v ⟨_, ⟨h, _⟩ | ⟨_, _, _, h⟩⟩
    · simp at h
    · exact h rfl rfl
  · rintro v ⟨hv, ⟨h, _⟩ | ⟨_, _, h, _⟩⟩
    · simp at h
    · exact ⟨⟨⟨v.1.val, h rfl (by simp; omega)⟩, rfl⟩, hS v hv⟩

/-! ## 5. El teorema solo cubre dos varas: otra actitud de aceptación escapa (`N ≥ 3`) -/

/-- El día 0 es lo más plausible. -/
def mCero (N : Nat) : ModeloPlaus (Fin (N + 1)) N where
  E d w := w.val = d.val
  rank w := if w.val = 0 then 0 else 1
/-- Acepta que habrá examen, y al inicio que no será el día 0, aunque lo ve como lo más plausible. -/
def Rcr (N : Nat) (t : Fin N) (w v : Fin (N + 1)) : Prop :=
  (mCero N).R_K t w v ∧ v.val < N ∧ (t.val = 0 → v.val ≠ 0)

/-- Sorpresa medida con creencia, aceptación con `Rcr`: P1, P2, no P3, sorpresa no gratis,
y el anuncio aceptado y cumplible. Escapa de los tres precios del marco estándar. -/
theorem otra_aceptacion_escapa (N : Nat) (hN : 3 ≤ N) :
    let M := mCero N
    let Cr := fun (t : Fin N) (P : Fin (N + 1) → Prop) w => ∀ v, Rcr N t w v → P v
    let u : Fin N := ⟨N - 1, by omega⟩
    let limpio := fun w => ∀ j : Fin N, j.val < N - 1 → ¬ M.E j w
    (∀ w, limpio w → Cr u (fun v => ∃ d, M.E d v) w) ∧
    (∀ w, limpio w → ¬ M.aModeloB.K u (M.E u) w) ∧
    (∀ w, limpio w → Cr u (M.E u) w) ∧ (∃ w, limpio w) ∧
    ¬ M.aModeloB.S ⟨0, by omega⟩ ∧
    (∀ w0, Cr ⟨0, by omega⟩ M.aModeloB.Anuncio w0) ∧
    M.aModeloB.Anuncio ⟨1, by omega⟩ := by
  intro M Cr u limpio
  have hR : ∀ (t : Fin N) (w v : Fin (N + 1)), 0 < t.val → t.val ≤ w.val → t.val ≤ v.val →
      M.R_B t w v := by
    intro t w v h0 hw hv
    refine ⟨fun j hj => ?_, ?_⟩
    · show w.val = j.val ↔ v.val = j.val; omega
    · intro x hx
      have hx0 : x.val ≠ 0 := by
        intro h
        have : w.val = 0 := (hx ⟨0, by omega⟩ h0).2 h
        omega
      show (if v.val = 0 then 0 else 1) ≤ (if x.val = 0 then 0 else 1)
      rw [if_neg hx0]; split <;> omega
  have hlim : ∀ w, limpio w → N - 1 ≤ w.val := by
    intro w hw
    apply Classical.byContradiction; intro h
    exact hw ⟨w.val, by omega⟩ (by simp; omega) rfl
  have hA : ∀ v : Fin (N + 1), v.val < N → v.val ≠ 0 → M.aModeloB.Anuncio v := by
    intro v hv h0
    refine ⟨⟨⟨⟨v.val, hv⟩, rfl⟩, fun i j hi hj => Fin.ext (Eq.trans (Eq.symm hi) hj)⟩, ?_⟩
    intro d hd hK
    have hd' : v.val = d.val := hd
    have : N = d.val := hK ⟨N, by omega⟩ (hR d v _ (by omega) (by omega) (by simp))
    omega
  refine ⟨fun _ _ v hv => ⟨⟨v.val, hv.2.1⟩, rfl⟩, ?_, ?_, ⟨⟨N, by omega⟩, ?_⟩, ?_,
    fun _ v hv => hA v hv.2.1 (hv.2.2 rfl), hA _ (by simp; omega) (by simp)⟩
  · intro w hw h
    have := hlim w hw
    have : N = N - 1 := h ⟨N, by omega⟩ (hR u w _ (by simp [u]; omega) (by simpa [u] using this) (by simp [u]))
    omega
  · intro w hw v hv
    show v.val = N - 1
    apply Classical.byContradiction; intro hne
    have h1 := hv.2.1
    exact hw ⟨v.val, h1⟩ (by simp; omega) ((hv.1 ⟨v.val, h1⟩ (by simp [u]; omega)).2 rfl)
  · intro j _ h; have h' : N = j.val := h; have := j.isLt; omega
  · intro h
    apply h ⟨0, by omega⟩ rfl
    intro v hv
    have hr := hv.2 ⟨0, by omega⟩ (fun _ hj => absurd hj (Nat.not_lt_zero _))
    show v.val = 0
    apply Classical.byContradiction; intro hn
    change (if v.val = 0 then 0 else 1) ≤ (if (0 : Nat) = 0 then 0 else 1) at hr
    rw [if_neg hn] at hr; simp at hr

end Ronda2.Ref
#print axioms Ronda2.Ref.colapso_falla_sin_minimo
#print axioms Ronda2.Ref.ultimo_vacuo
#print axioms Ronda2.Ref.doble_examen
#print axioms Ronda2.Ref.dos_alumnos
#print axioms Ronda2.Ref.otra_aceptacion_escapa
