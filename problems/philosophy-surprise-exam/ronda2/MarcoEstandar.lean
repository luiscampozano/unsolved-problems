import SurpriseExam
open SurpriseExam.Nucleo SurpriseExam.Familia3
/-!
# Ronda 2, R2.2 — Un solo teorema para el marco estándar

Marco estándar = `ModeloPlaus W N`: el saber es lo observado (`R_K`) y la creencia es lo más
plausible (`R_B`). Aceptar y medir la sorpresa pueden usar cualquiera de las dos varas.
Las dos piezas ya están publicadas en lo esencial (ver el diario, R2.1).
-/
namespace Ronda2.Marco

inductive Vara | saber | creencia

/-- Actitud del alumno en la víspera de `t`, según la vara. -/
def act {W : Type} {N : Nat} (M : ModeloPlaus W N) : Vara → Fin N → (W → Prop) → W → Prop
  | .saber => M.aModeloK.K
  | .creencia => M.aModeloB.K

def ultimo {N : Nat} (hN : 0 < N) : Fin N := ⟨N - 1, by omega⟩
/-- En `w` no hubo examen antes de `t`. -/
def Limpio {W : Type} {N : Nat} (M : ModeloPlaus W N) (t : Fin N) (w : W) : Prop :=
  ∀ j : Fin N, j.val < t.val → ¬ M.E j w

/-- Sorpresa del PRIMER examen (más débil que `S`: no habla de un segundo examen). -/
def S1 {W : Type} {N : Nat} (M : ModeloPlaus W N) (m : Vara) (w : W) : Prop :=
  ∀ d : Fin N, M.E d w → Limpio M d w → ¬ act M m d (M.E d) w
/-- Anuncio débil: habrá examen y el primero será sorpresa. No exige que sea único. -/
def Anuncio1 {W : Type} {N : Nat} (M : ModeloPlaus W N) (m : Vara) (w : W) : Prop :=
  (∃ d, M.E d w) ∧ S1 M m w

/-- Precio 1: el alumno no acepta el anuncio en ningún mundo. -/
def NoCreible {W : Type} {N : Nat} (M : ModeloPlaus W N) (hN : 0 < N) (a m : Vara) : Prop :=
  ∀ w0, ¬ act M a ⟨0, hN⟩ (Anuncio1 M m) w0
/-- Precio 2: en toda víspera del último día sin examen previo, ya lo espera. -/
def UltimoNoSorprende {W : Type} {N : Nat} (M : ModeloPlaus W N) (hN : 0 < N) (m : Vara) : Prop :=
  ∀ w, Limpio M (ultimo hN) w → act M m (ultimo hN) (M.E (ultimo hN)) w
/-- Precio 3: la sorpresa no puede fallar en ningún mundo. -/
def Gratis {W : Type} {N : Nat} (M : ModeloPlaus W N) (m : Vara) : Prop := ∀ u, S1 M m u

/-! ## Pieza de saber -/

/-- Con saber, el último día puede sorprender si y solo si hay un mundo sin examen. -/
theorem ultimo_sorprende_iff {W : Type} {N : Nat} (hN : 0 < N) (M : ModeloPlaus W N) :
    ¬ UltimoNoSorprende M hN .saber ↔ ∃ v, ∀ j, ¬ M.E j v := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hno
    apply h
    intro w hw v hv
    apply Classical.byContradiction
    intro hne
    apply hno
    refine ⟨v, fun j hj => ?_⟩
    by_cases hlt : j.val < (ultimo hN).val
    · exact hw j hlt ((hv j hlt).2 hj)
    · have : j = ultimo hN := Fin.ext (by have := j.isLt; simp [ultimo] at hlt ⊢; omega)
      exact hne (this ▸ hj)
  · intro ⟨v, hv⟩ h
    exact hv _ (h v (fun j _ => hv j) v (fun _ _ => Iff.rfl))

theorem gratis_de_mundo_vacio {W : Type} {N : Nat} (M : ModeloPlaus W N) (v : W)
    (hv : ∀ j, ¬ M.E j v) : Gratis M .saber := by
  intro u d _ hl hK
  exact hv d (hK v (fun j hj => ⟨fun h => absurd h (hl j hj), fun h => absurd h (hv j)⟩))

/-! ## Pieza de creencia: el colapso, sin pedir examen único -/

theorem creencia_no_creible {W : Type} {N : Nat} (hN : 0 < N) (M : ModeloPlaus W N) :
    NoCreible M hN .creencia .creencia := by
  intro w0 hA
  have key : ∀ (k : Nat) (v : W), M.R_B ⟨0, hN⟩ w0 v →
      ∀ d : Fin N, N - k ≤ d.val → M.E d v → Limpio M d v → False := by
    intro k
    induction k with
    | zero => intro v _ d hd _ _; have := d.isLt; omega
    | succ k ih =>
      intro v hv d hd hed hl
      apply (hA v hv).2 d hed hl
      intro u hu
      apply Classical.byContradiction
      intro hne
      have hlu : Limpio M d u := fun j hj hej => hl j hj ((hu.1 j hj).2 hej)
      have h0u : M.R_B ⟨0, hN⟩ w0 u :=
        ⟨fun _ hj => absurd hj (Nat.not_lt_zero _),
         fun x hx => Nat.le_trans (hu.2 v (fun _ _ => Iff.rfl)) (hv.2 x hx)⟩
      -- el primer examen de `u` cae después de `d`
      obtain ⟨e0, he0⟩ := (hA u h0u).1
      have primero : ∀ n : Nat, ∀ e : Fin N, e.val ≤ n → M.E e u →
          ∃ e' : Fin N, M.E e' u ∧ Limpio M e' u := by
        intro n
        induction n with
        | zero => intro e hen he; exact ⟨e, he, fun j hj => by omega⟩
        | succ n ihn =>
          intro e hen he
          by_cases h : ∃ j : Fin N, j.val < e.val ∧ M.E j u
          · obtain ⟨j, hj, hej⟩ := h; exact ihn j (by omega) hej
          · exact ⟨e, he, fun j hj hej => h ⟨j, hj, hej⟩⟩
      obtain ⟨e, he, hle⟩ := primero e0.val e0 (Nat.le_refl _) he0
      have h1 : ¬ e.val < d.val := fun h => hlu e h he
      have h2 : e.val ≠ d.val := fun h => hne ((Fin.ext h : e = d) ▸ he)
      exact ih u h0u e (by omega) he hle
  obtain ⟨v, hv⟩ := F3KB_D_global_auto M ⟨0, hN⟩ w0
  obtain ⟨e0, he0⟩ := (hA v hv).1
  have primero : ∀ n : Nat, ∀ e : Fin N, e.val ≤ n → M.E e v →
      ∃ e' : Fin N, M.E e' v ∧ Limpio M e' v := by
    intro n
    induction n with
    | zero => intro e hen he; exact ⟨e, he, fun j hj => by omega⟩
    | succ n ihn =>
      intro e hen he
      by_cases h : ∃ j : Fin N, j.val < e.val ∧ M.E j v
      · obtain ⟨j, hj, hej⟩ := h; exact ihn j (by omega) hej
      · exact ⟨e, he, fun j hj hej => h ⟨j, hj, hej⟩⟩
  obtain ⟨e, he, hle⟩ := primero e0.val e0 (Nat.le_refl _) he0
  exact key N v hv e (by omega) he hle

/-! ## El teorema unificado -/

/-- **Marco estándar, todo `N ≥ 1`, cualquier combinación de varas:** el anuncio no es creíble,
o el último día no sorprende, o la sorpresa es gratis. -/
theorem marco_estandar {W : Type} {N : Nat} (hN : 0 < N) (M : ModeloPlaus W N) (a m : Vara) :
    NoCreible M hN a m ∨ UltimoNoSorprende M hN m ∨ Gratis M m := by
  cases m with
  | saber =>
    by_cases h : UltimoNoSorprende M hN .saber
    · exact Or.inr (Or.inl h)
    · obtain ⟨v, hv⟩ := (ultimo_sorprende_iff hN M).1 h
      exact Or.inr (Or.inr (gratis_de_mundo_vacio M v hv))
  | creencia =>
    left
    cases a with
    | creencia => exact creencia_no_creible hN M
    | saber => intro w0 h; exact creencia_no_creible hN M w0 (fun v hv => h v hv.1)

/-- El anuncio completo del núcleo (examen único y sorpresa) implica el débil. -/
theorem anuncio_implica_debil {W : Type} {N : Nat} (M : ModeloPlaus W N) (w : W) :
    (M.aModeloK.Anuncio w → Anuncio1 M .saber w) ∧
    (M.aModeloB.Anuncio w → Anuncio1 M .creencia w) :=
  ⟨fun h => ⟨h.1.1, fun d hd _ => h.2 d hd⟩, fun h => ⟨h.1.1, fun d hd _ => h.2 d hd⟩⟩

/-! ## Ningún precio sobra: tres modelos, para todo `N ≥ 2`, que pagan solo uno -/

/-- Sin mundo vacío; el último día es menos plausible. -/
def mUlt (N : Nat) : ModeloPlaus (Fin N) N where
  E d w := w.val = d.val
  rank w := if w.val < N - 1 then 0 else 1
/-- Con mundo vacío; el día 0 es el más plausible. -/
def mCero (N : Nat) : ModeloPlaus (Fin (N + 1)) N where
  E d w := w.val = d.val
  rank w := if w.val = 0 then 0 else 1

/-- Paga solo "el último día no sorprende". -/
theorem solo_ultimo (N : Nat) (hN : 2 ≤ N) :
    ¬ NoCreible (mUlt N) (by omega) .creencia .saber ∧
    UltimoNoSorprende (mUlt N) (by omega) .saber ∧ ¬ Gratis (mUlt N) .saber := by
  have hU : UltimoNoSorprende (mUlt N) (by omega) .saber := by
    intro w hw v hv
    show v.val = N - 1
    by_cases h : v.val < N - 1
    · exact absurd ((hv ⟨v.val, v.isLt⟩ h).2 rfl) (hw ⟨v.val, v.isLt⟩ h)
    · have := v.isLt; omega
  refine ⟨?_, hU, ?_⟩
  · intro h
    apply h ⟨0, by omega⟩
    intro v hv
    have hr := hv.2 ⟨0, by omega⟩ (fun _ hj => absurd hj (Nat.not_lt_zero _))
    have hvl : v.val < N - 1 := by
      apply Classical.byContradiction; intro hn
      have : 0 < N - 1 := by omega
      simp [mUlt, hn, this] at hr
    refine ⟨⟨⟨v.val, v.isLt⟩, rfl⟩, ?_⟩
    intro d hd _ hK
    have hd' : v.val = d.val := hd
    have := hK ⟨N - 1, by omega⟩ (by
      intro j hj
      show v.val = j.val ↔ N - 1 = j.val
      omega)
    have h' : N - 1 = d.val := this
    omega
  · intro h
    have hl : Limpio (mUlt N) (ultimo (by omega)) ⟨N - 1, by omega⟩ := by
      intro j hj he
      have : N - 1 = j.val := he
      simp [ultimo] at hj; omega
    exact h ⟨N - 1, by omega⟩ (ultimo (by omega)) rfl hl (hU _ hl)

/-- Paga solo "la sorpresa es gratis" (es F3-MIX). -/
theorem solo_gratis (N : Nat) (hN : 2 ≤ N) :
    ¬ NoCreible (mCero N) (by omega) .creencia .saber ∧
    ¬ UltimoNoSorprende (mCero N) (by omega) .saber ∧ Gratis (mCero N) .saber := by
  have hv : ∀ j : Fin N, ¬ (mCero N).E j ⟨N, by omega⟩ := by
    intro j h; have h' : N = j.val := h; have := j.isLt; omega
  have hG := gratis_de_mundo_vacio (mCero N) _ hv
  refine ⟨?_, (ultimo_sorprende_iff _ _).2 ⟨_, hv⟩, hG⟩
  intro h
  apply h ⟨0, by omega⟩
  intro v hv
  have hr := hv.2 ⟨0, by omega⟩ (fun _ hj => absurd hj (Nat.not_lt_zero _))
  have : v.val = 0 := by
    apply Classical.byContradiction; intro hn; simp [mCero] at hr; exact hn (by rw [hr]; rfl)
  exact ⟨⟨⟨0, by omega⟩, this⟩, hG v⟩

/-- Paga solo "el anuncio no es creíble" (sorpresa medida con creencia). -/
theorem solo_no_creible (N : Nat) (hN : 2 ≤ N) :
    NoCreible (mCero N) (by omega) .creencia .creencia ∧
    ¬ UltimoNoSorprende (mCero N) (by omega) .creencia ∧ ¬ Gratis (mCero N) .creencia := by
  refine ⟨creencia_no_creible _ _, ?_, ?_⟩
  · intro h
    have := h ⟨N, by omega⟩ (by
        intro j _ he; have h' : N = j.val := he; have := j.isLt; omega) ⟨N, by omega⟩
      ⟨fun _ _ => Iff.rfl, by
        intro u hu
        have hu0 : u.val ≠ 0 := by
          intro h0
          have := (hu ⟨0, by omega⟩ (by simp [ultimo]; omega)).2 h0
          have h' : N = 0 := this
          omega
        show (if N = 0 then 0 else 1) ≤ (if u.val = 0 then 0 else 1)
        rw [if_neg hu0]; split <;> omega⟩
    have h' : N = N - 1 := this
    omega
  · intro h
    apply h ⟨0, by omega⟩ ⟨0, by omega⟩ rfl (fun _ hj => absurd hj (Nat.not_lt_zero _))
    intro v hv
    have hr := hv.2 ⟨0, by omega⟩ (fun _ hj => absurd hj (Nat.not_lt_zero _))
    show v.val = 0
    apply Classical.byContradiction; intro hn; simp [mCero] at hr; exact hn (by rw [hr]; rfl)

/-! ## Qué hipótesis de `Dicotomia.lean` sobran y cuáles no -/

/-- La hipótesis "en `w` hay examen el último día" sobra: basta que no haya habido antes. -/
theorem dicotomia_sin_examen_en_w {W : Type} {N : Nat} (hN : 0 < N) (M : ModeloPlaus W N) (w : W)
    (hw : Limpio M (ultimo hN) w) (h : ¬ act M .saber (ultimo hN) (M.E (ultimo hN)) w) :
    ∀ u, (∀ i j : Fin N, M.E i u → M.E j u → i = j) → M.aModeloK.S u := by
  obtain ⟨v, hv⟩ := (ultimo_sorprende_iff hN M).1 (fun hU => h (hU w hw))
  exact fun u hu => SurpriseExam.DiagnosticoF9b.DiagF9b_F3MIX_S_K_trivial M v hv u hu

/-- Mundos: vacío, solo el último día, y dos exámenes (día 0 y último). -/
def mDos (N : Nat) : ModeloPlaus (Fin 3) N where
  E d w := (w.val = 1 ∧ d.val = N - 1) ∨ (w.val = 2 ∧ (d.val = 0 ∨ d.val = N - 1))
  rank _ := 0
/-- Pedir examen único en `u` NO sobra si se usa `S` (que también cuenta el segundo examen). -/
theorem unico_en_u_no_sobra (N : Nat) (hN : 2 ≤ N) :
    (mDos N).E ⟨N - 1, by omega⟩ 1 ∧ (∀ i j : Fin N, (mDos N).E i 1 → (mDos N).E j 1 → i = j) ∧
    (mDos N).aModeloK.S 1 ∧ ¬ (mDos N).aModeloK.S 2 := by
  refine ⟨Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro i j hi hj
    simp [mDos] at hi hj
    exact Fin.ext (by omega)
  · intro d hd hK
    simp [ModeloPlaus.aModeloK, mDos] at hd
    have := hK 0 (by intro j hj; simp [mDos]; omega)
    simp [ModeloPlaus.aModeloK, mDos] at this
  · intro h
    apply h ⟨N - 1, by omega⟩ (Or.inr ⟨rfl, Or.inr rfl⟩)
    intro v hv
    have h0 := (hv ⟨0, by omega⟩ (by simp; omega)).1 (Or.inr ⟨rfl, Or.inl rfl⟩)
    rcases h0 with ⟨_, h⟩ | ⟨h, _⟩
    · simp at h; omega
    · exact Or.inr ⟨h, Or.inr rfl⟩

/-- Mundos: examen el día 0, con o sin otro el último día. -/
def mPrevio (N : Nat) : ModeloPlaus Bool N where
  E d w := d.val = 0 ∨ (w = true ∧ d.val = N - 1)
  rank _ := 0
/-- Pedir que en `w` no haya habido examen antes NO sobra. -/
theorem limpio_no_sobra (N : Nat) (hN : 2 ≤ N) :
    (mPrevio N).E ⟨N - 1, by omega⟩ true ∧
    ¬ act (mPrevio N) .saber ⟨N - 1, by omega⟩ ((mPrevio N).E ⟨N - 1, by omega⟩) true ∧
    (∀ i j : Fin N, (mPrevio N).E i false → (mPrevio N).E j false → i = j) ∧
    ¬ (mPrevio N).aModeloK.S false := by
  refine ⟨Or.inr ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro h
    have := h false (by intro j hj; simp [mPrevio]; simp at hj; omega)
    simp [mPrevio] at this; omega
  · intro i j hi hj
    simp [mPrevio] at hi hj
    exact Fin.ext (by omega)
  · intro h
    exact h ⟨0, by omega⟩ (Or.inl rfl) (fun _ _ => Or.inl rfl)

/-- `N = 1`: el único día es el último; con el examen seguro no sorprende, con duda es gratis. -/
theorem caso_N1 {W : Type} (M : ModeloPlaus W 1) :
    (UltimoNoSorprende M (by omega) .saber ↔ ∀ v, M.E 0 v) ∧
    (Gratis M .saber ↔ ((∀ v, ¬ M.E 0 v) ∨ ∃ v, ¬ M.E 0 v)) := by
  have hl : ∀ w, Limpio M (0 : Fin 1) w := fun _ j hj => absurd hj (Nat.not_lt_zero _)
  have hR : ∀ w v, M.R_K (0 : Fin 1) w v := fun _ _ j hj => absurd hj (Nat.not_lt_zero _)
  constructor
  · exact ⟨fun h v => h v (hl v) v (hR v v), fun h _ _ v _ => h v⟩
  · constructor
    · intro h
      by_cases hx : ∃ v, M.E 0 v
      · obtain ⟨v, hv⟩ := hx
        right
        apply Classical.byContradiction
        intro hn
        exact h v 0 hv (hl v) (fun u _ => Classical.byContradiction fun hu => hn ⟨u, hu⟩)
      · exact Or.inl fun v hv => hx ⟨v, hv⟩
    · rintro (h | ⟨v, hv⟩)
      · intro u d hd; have : d = 0 := Fin.ext (by omega); subst this; exact absurd hd (h u)
      · intro u d _ _ hK; have : d = 0 := Fin.ext (by omega); subst this; exact hv (hK v (hR u v))

end Ronda2.Marco
#print axioms Ronda2.Marco.marco_estandar
#print axioms Ronda2.Marco.ultimo_sorprende_iff
#print axioms Ronda2.Marco.solo_ultimo
#print axioms Ronda2.Marco.solo_gratis
#print axioms Ronda2.Marco.solo_no_creible
#print axioms Ronda2.Marco.dicotomia_sin_examen_en_w
#print axioms Ronda2.Marco.unico_en_u_no_sobra
#print axioms Ronda2.Marco.limpio_no_sobra
#print axioms Ronda2.Marco.caso_N1
