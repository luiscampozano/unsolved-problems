import SurpriseExam
open SurpriseExam.Nucleo SurpriseExam.Familia3
/-!
# Ronda 2, R2.3 — H-P1 y H-P2 con las condiciones del pre-registro

`Sol` traduce la clase 𝒞 (R1.1), los precios P1–P3 y las condiciones NT (R1.3) sin relajarlas.
-/
namespace Ronda2.Hip

structure Sol (W : Type) (N : Nat) where
  E : Fin N → W → Prop
  Cr : Fin N → (W → Prop) → W → Prop
  Sa : Fin N → (W → Prop) → W → Prop

variable {W : Type} {N : Nat}

def Limpio (E : Fin N → W → Prop) (t : Fin N) (w : W) : Prop := ∀ j : Fin N, j.val < t.val → ¬ E j w
def Hist (E : Fin N → W → Prop) (t : Fin N) (w v : W) : Prop := ∀ j : Fin N, j.val < t.val → (E j w ↔ E j v)
def Unico (E : Fin N → W → Prop) (w : W) : Prop := ∀ i j : Fin N, E i w → E j w → i = j
def ult (hN : 0 < N) : Fin N := ⟨N - 1, by omega⟩

/-- (A1) cierre bajo dos premisas. -/
def Sol.A1 (M : Sol W N) : Prop := ∀ t w (P Q R : W → Prop), (∀ v, P v → Q v → R v) →
  M.Cr t P w → M.Cr t Q w → M.Cr t R w
/-- (A2) observación. -/
def Sol.A2 (M : Sol W N) : Prop := ∀ t w, Limpio M.E t w → M.Cr t (Limpio M.E t) w
def Sol.P1 (M : Sol W N) (hN : 0 < N) : Prop :=
  ∀ w, Limpio M.E (ult hN) w → M.Cr (ult hN) (fun v => ∃ d, M.E d v) w
def Sol.P2 (M : Sol W N) (hN : 0 < N) : Prop :=
  ∀ w, Limpio M.E (ult hN) w → ¬ M.Sa (ult hN) (M.E (ult hN)) w
def Sol.P3 (M : Sol W N) (hN : 0 < N) : Prop :=
  ∀ w, Limpio M.E (ult hN) w → M.Cr (ult hN) (M.E (ult hN)) w → M.Sa (ult hN) (M.E (ult hN)) w
def Sol.S (M : Sol W N) (w : W) : Prop := ∀ d, M.E d w → ¬ M.Sa d (M.E d) w
def Sol.Anuncio (M : Sol W N) (w : W) : Prop := ((∃ d, M.E d w) ∧ Unico M.E w) ∧ M.S w
/-- NT-Obs: las actitudes dependen solo de los días observados (lo aceptado en `t = 0` es fijo:
el modelo describe a UN alumno). -/
def SoloObs (E : Fin N → W → Prop) (A : Fin N → (W → Prop) → W → Prop) : Prop :=
  ∀ t P w v, Hist E t w v → A t P w → A t P v
def Sol.NTObs (M : Sol W N) : Prop := SoloObs M.E M.Cr ∧ SoloObs M.E M.Sa
def Sol.NTSorpresa (M : Sol W N) : Prop := ∃ w d, M.E d w ∧ M.Sa d (M.E d) w
/-- El anuncio es verdadero en algún mundo con examen antes del último día. -/
def Sol.Cumplible (M : Sol W N) : Prop := ∃ a d, d.val < N - 1 ∧ M.E d a ∧ M.Anuncio a
def Sol.NTAnuncio (M : Sol W N) (hN : 0 < N) : Prop :=
  (∃ w0, M.Cr ⟨0, hN⟩ M.Anuncio w0) ∧ M.Cumplible

def caja (R : Fin N → W → W → Prop) (t : Fin N) (P : W → Prop) (w : W) : Prop := ∀ v, R t w v → P v

theorem Hist.symm {E : Fin N → W → Prop} {t w v} (h : Hist E t w v) : Hist E t v w :=
  fun j hj => (h j hj).symm
theorem Hist.trans {E : Fin N → W → Prop} {t w v u} (h : Hist E t w v) (h' : Hist E t v u) :
    Hist E t w u := fun j hj => (h j hj).trans (h' j hj)

/-! ## N = 1: NT-Anuncio es imposible -/
theorem N1_sin_NTAnuncio (M : Sol W 1) : ¬ M.Cumplible := by rintro ⟨_, d, hd, _⟩; omega

/-! ## H-P1 (y también H-P3): imposible con dos días -/

/-- Con `N = 2`, si las actitudes dependen solo de lo observado y el último día puede sorprender (P2),
la sorpresa no puede fallar. Vale para CUALQUIER `Cr` y `Sa`, no solo saber o creencia.
Basta que el examen sea único o que `Sa` sea veraz. -/
theorem N2_P2_sin_NTSorpresa (M : Sol W 2) (hObs : SoloObs M.E M.Sa)
    (h : (∀ w, Unico M.E w) ∨ ∀ t P w, M.Sa t P w → P w)
    (hP2 : M.P2 (by omega)) (hC : M.Cumplible) : ¬ M.NTSorpresa := by
  rintro ⟨w, d, hd, hSa⟩
  obtain ⟨a, d0, hd0, hda, ha⟩ := hC
  have e0 : d0 = 0 := Fin.ext (by simp; omega)
  subst e0
  by_cases hd0 : d.val = 0
  · have : d = 0 := Fin.ext hd0
    subst this
    exact ha.2 0 hda (hObs 0 _ w a (fun j hj => absurd hj (Nat.not_lt_zero _)) hSa)
  · have e1 : d = ult (by omega) := Fin.ext (by have := d.isLt; simp [ult]; omega)
    subst e1
    by_cases hw0 : M.E 0 w
    · rcases h with h | h
      · have := congrArg Fin.val (h w _ _ hw0 hd); simp [ult] at this
      · have hh : Hist M.E (ult (by omega)) w a := by
          intro j hj
          have : j = 0 := Fin.ext (by simp [ult] at hj ⊢; omega)
          subst this; exact ⟨fun _ => hda, fun _ => hw0⟩
        have := congrArg Fin.val (ha.1.2 _ _ hda (h _ _ _ (hObs _ _ w a hh hSa)))
        simp [ult] at this
    · refine hP2 w ?_ hSa
      intro j hj
      have : j = 0 := Fin.ext (by simp [ult] at hj ⊢; omega)
      subst this; exact hw0

/-- Con `N = 2` y una sola vara en todas las vísperas, NT no se puede cumplir, se pague lo que se pague. -/
theorem N2_una_vara_imposible (M : Sol W 2) (hU : ∀ w, Unico M.E w) (hCS : M.Cr = M.Sa)
    (hA1 : M.A1) (hObs : SoloObs M.E M.Sa) : ¬ (M.NTSorpresa ∧ M.NTAnuncio (by omega)) := by
  rintro ⟨hS, ⟨w0, hB⟩, hC⟩
  by_cases hP2 : M.P2 (by omega)
  · exact N2_P2_sin_NTSorpresa M hObs (Or.inl hU) hP2 hC hS
  · obtain ⟨w, hw⟩ := Classical.not_forall.1 hP2
    obtain ⟨hl, hSa⟩ := Classical.not_imp.1 hw
    have hSa := Classical.not_not.1 hSa
    obtain ⟨a, d0, hd0, hda, ha⟩ := hC
    have e0 : d0 = 0 := Fin.ext (by simp; omega)
    subst e0
    have hv : ∀ v, M.Anuncio v → M.Anuncio v → M.E 0 v := by
      intro v h _
      obtain ⟨d, hd⟩ := h.1.1
      by_cases h0 : M.E 0 v
      · exact h0
      · exfalso
        have e1 : d = ult (by omega) := by
          apply Fin.ext; have := d.isLt
          have : d.val ≠ 0 := fun hz => h0 ((Fin.ext hz : d = 0) ▸ hd)
          simp [ult]; omega
        subst e1
        refine h.2 _ hd (hObs _ _ w v ?_ hSa)
        intro j hj
        have : j = 0 := Fin.ext (by simp [ult] at hj ⊢; omega)
        subst this
        exact ⟨fun x => absurd x (hl 0 hj), fun x => absurd x h0⟩
    have h0 := hA1 _ w0 _ _ _ hv hB hB
    rw [hCS] at h0
    exact ha.2 0 hda (hObs _ _ w0 a (fun j hj => absurd hj (Nat.not_lt_zero _)) h0)

/-! ## H-P2: testigo para todo N ≥ 2 -/

/-- `Cr` = creencia más plausible, `Sa` = saber de observación. -/
def mezcla (M : ModeloPlaus W N) : Sol W N := ⟨M.E, M.aModeloB.K, M.aModeloK.K⟩

theorem mezcla_clase (M : ModeloPlaus W N) : (mezcla M).A1 ∧ (mezcla M).A2 ∧ (mezcla M).NTObs := by
  refine ⟨fun t w P Q R h hp hq v hv => h v (hp v hv) (hq v hv), ?_, ?_, ?_⟩
  · intro t w hl v hv j hj he; exact hl j hj ((hv.1 j hj).2 he)
  · intro t P w v h hp u hu
    exact hp u ⟨Hist.trans h hu.1, fun x hx => hu.2 x (Hist.trans (Hist.symm h) hx)⟩
  · intro t P w v h hp u hu; exact hp u (Hist.trans h hu)

def mUlt (N : Nat) : ModeloPlaus (Fin N) N where
  E d w := w.val = d.val
  rank w := if w.val < N - 1 then 0 else 1

/-- **H-P2: sí.** Cumple P1, P3 y todas las NT, y falla P2. El alumno cree el anuncio en todo mundo. -/
theorem HP2_testigo (N : Nat) (hN : 2 ≤ N) :
    let M := mezcla (mUlt N)
    M.A1 ∧ M.A2 ∧ M.NTObs ∧ (∀ w, Unico M.E w) ∧ M.P1 (by omega) ∧ M.P3 (by omega) ∧
    ¬ M.P2 (by omega) ∧ M.NTSorpresa ∧ M.NTAnuncio (by omega) := by
  intro M
  have hU : ∀ w, Unico M.E w := fun w i j hi hj => Fin.ext (Eq.trans (Eq.symm hi) hj)
  have hK : ∀ w, Limpio M.E (ult (by omega)) w → M.Sa (ult (by omega)) (M.E (ult (by omega))) w := by
    intro w hw v hv
    show v.val = N - 1
    by_cases h : v.val < N - 1
    · exact absurd ((hv ⟨v.val, v.isLt⟩ h).2 rfl) (hw ⟨v.val, v.isLt⟩ h)
    · have := v.isLt; omega
  have hl : Limpio M.E (ult (by omega)) (⟨N - 1, by omega⟩ : Fin N) := by
    intro j hj he; have : N - 1 = j.val := he; simp [ult] at hj; omega
  have hA : ∀ v : Fin N, v.val < N - 1 → M.Anuncio v := by
    intro v hvl
    refine ⟨⟨⟨v, rfl⟩, hU v⟩, ?_⟩
    intro d hd hk
    have hd' : v.val = d.val := hd
    have h' : N - 1 = d.val := hk ⟨N - 1, by omega⟩ (by
      intro j hj; show v.val = j.val ↔ N - 1 = j.val; omega)
    omega
  obtain ⟨h1, h2, h3⟩ := mezcla_clase (mUlt N)
  refine ⟨h1, h2, h3, hU, fun w _ v _ => ⟨v, rfl⟩, fun w hw _ => hK w hw,
    fun h => h _ hl (hK _ hl), ⟨_, _, rfl, hK _ hl⟩, ⟨⟨0, by omega⟩, ?_⟩,
    ⟨0, by omega⟩, ⟨0, by omega⟩, by simp; omega, rfl, hA _ (by simp; omega)⟩
  intro v hv
  apply hA
  have hr := hv.2 ⟨0, by omega⟩ (fun _ hj => absurd hj (Nat.not_lt_zero _))
  apply Classical.byContradiction; intro hn
  have : 0 < N - 1 := by omega
  simp [mUlt, hn, this] at hr

/-! ## H-P1 fuera del marco: qué actitudes lo consiguen, y desde qué N -/

/-- Misma vara para aceptar y medir, dada por una relación. -/
def una (E : Fin N → W → Prop) (R : Fin N → W → W → Prop) : Sol W N := ⟨E, caja R, caja R⟩

def Ed (N : Nat) : Fin N → Fin (N + 1) → Prop := fun d w => w.val = d.val

theorem hist_Ed (t : Fin N) (w v : Fin (N + 1)) :
    Hist (Ed N) t w v ↔ (w.val < t.val ∧ v = w) ∨ (t.val ≤ w.val ∧ t.val ≤ v.val) := by
  constructor
  · intro h
    by_cases hw : w.val < t.val
    · exact Or.inl ⟨hw, Fin.ext ((h ⟨w.val, by omega⟩ hw).1 rfl)⟩
    · refine Or.inr ⟨by omega, ?_⟩
      apply Classical.byContradiction; intro hv
      have : w.val = v.val := (h ⟨v.val, by omega⟩ (by simp; omega)).2 rfl
      omega
  · rintro (⟨_, rfl⟩ | ⟨h1, h2⟩) j hj
    · exact Iff.rfl
    · show w.val = j.val ↔ v.val = j.val; omega

/-- Condiciones suficientes: `A t` es lo que cree en la víspera `t` si no hubo examen. -/
theorem testigo_P1_de (hN : 3 ≤ N) (R : Fin N → Fin (N + 1) → Fin (N + 1) → Prop) (A : Nat → Nat → Prop)
    (hR : ∀ t w v, R t w v ↔ (w.val < t.val ∧ v = w) ∨ (t.val ≤ w.val ∧ t.val ≤ v.val ∧ A t.val v.val))
    (h0 : ∀ v, v ≤ N → A 0 v → v < N ∧ ∃ u, v ≤ u ∧ u ≤ N ∧ u ≠ v ∧ A v u)
    (hlast : A (N - 1) N) (hz : A 0 0)
    (hs : ∃ d, d < N ∧ ∀ u, d ≤ u → u ≤ N → A d u → u = d) :
    let M := una (Ed N) R
    M.A1 ∧ M.A2 ∧ M.NTObs ∧ (∀ w, Unico M.E w) ∧ M.P2 (by omega) ∧ M.P3 (by omega) ∧
    ¬ M.P1 (by omega) ∧ M.NTSorpresa ∧ M.NTAnuncio (by omega) := by
  intro M
  have hU : ∀ w, Unico M.E w := fun w i j hi hj => Fin.ext (Eq.trans (Eq.symm hi) hj)
  have hA : ∀ v : Fin (N + 1), A 0 v.val → M.Anuncio v := by
    intro v hv
    obtain ⟨hvN, u, hu1, hu2, hu3, hu4⟩ := h0 v.val (by omega) hv
    refine ⟨⟨⟨⟨v.val, hvN⟩, rfl⟩, hU v⟩, ?_⟩
    intro d hd hk
    have hd' : v.val = d.val := hd
    have h' : u = d.val := hk ⟨u, by omega⟩ ((hR _ _ _).2 (Or.inr ⟨by omega, by simp; omega, by simpa [← hd'] using hu4⟩))
    omega
  have hobs : SoloObs M.E (caja R) := by
    intro t P w v h hp u hu
    apply hp
    rw [hR] at hu ⊢
    rcases (hist_Ed t w v).1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h2; exact hu
    · rcases hu with ⟨h3, _⟩ | ⟨_, h4, h5⟩
      · omega
      · exact Or.inr ⟨h1, h4, h5⟩
  have hRl : ∀ w, Limpio M.E (ult (by omega)) w → R (ult (by omega)) w ⟨N, by omega⟩ := by
    intro w hw
    refine (hR _ _ _).2 (Or.inr ⟨?_, by simp [ult], hlast⟩)
    apply Classical.byContradiction; intro hlt
    exact hw ⟨w.val, by simp [ult] at hlt; omega⟩ (by simp [ult] at hlt ⊢; omega) rfl
  have hP2 : M.P2 (by omega) := by
    intro w hw h
    have : N = N - 1 := h _ (hRl w hw)
    omega
  refine ⟨fun t w P Q S h hp hq v hv => h v (hp v hv) (hq v hv), ?_, ⟨hobs, hobs⟩, hU, hP2,
    fun w _ h => h, ?_, ?_, ⟨⟨0, by omega⟩, ?_⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, by simp; omega, rfl, hA _ hz⟩
  · intro t w hl v hv j hj he
    have he' : v.val = j.val := he
    rcases (hR _ _ _).1 hv with ⟨_, h⟩ | ⟨_, h, _⟩
    · subst h; exact hl j hj he
    · omega
  · intro h
    have hl : Limpio M.E (ult (by omega)) (⟨N, by omega⟩ : Fin (N + 1)) := by
      intro j _ he; have : N = j.val := he; have := j.isLt; omega
    obtain ⟨d, hd⟩ := h _ hl _ (hRl _ hl)
    have : N = d.val := hd
    have := d.isLt; omega
  · obtain ⟨d, hd, hs⟩ := hs
    refine ⟨⟨d, by omega⟩, ⟨d, hd⟩, rfl, ?_⟩
    intro v hv
    rcases (hR _ _ _).1 hv with ⟨h, _⟩ | ⟨_, h1, h2⟩
    · simp at h
    · exact hs v.val h1 (by omega) h2
  · intro v hv
    rcases (hR _ _ _).1 hv with ⟨h, _⟩ | ⟨_, _, h⟩
    · simp at h
    · exact hA v h

/-- Creencias que saltan sin razón: al pasar el día 0 cree en el día 1, que antes descartaba. -/
def Rsalto (N : Nat) (t : Fin N) (w v : Fin (N + 1)) : Prop :=
  (w.val < t.val ∧ v = w) ∨ (t.val ≤ w.val ∧ t.val ≤ v.val ∧
    ((t.val = 0 → v.val ≠ 1 ∧ v.val < N) ∧ (t.val = 1 → v.val = 1)))

/-- Para `N ≥ 3` hay testigo de H-P1 con una sola vara, pero revisa sus creencias sin razón. -/
theorem HP1_salto (N : Nat) (hN : 3 ≤ N) :
    let M := una (Ed N) (Rsalto N)
    M.A1 ∧ M.A2 ∧ M.NTObs ∧ (∀ w, Unico M.E w) ∧ M.P2 (by omega) ∧ M.P3 (by omega) ∧
    ¬ M.P1 (by omega) ∧ M.NTSorpresa ∧ M.NTAnuncio (by omega) := by
  refine testigo_P1_de hN _ (fun t v => (t = 0 → v ≠ 1 ∧ v < N) ∧ (t = 1 → v = 1))
    (fun _ _ _ => Iff.rfl) ?_ (by constructor <;> intro <;> omega) (by constructor <;> intro <;> omega)
    ⟨1, by omega, fun u _ _ h => h.2 rfl⟩
  intro v _ h
  have h' := h.1 rfl
  refine ⟨h'.2, ?_⟩
  by_cases hv : v = 0
  · subst hv; exact ⟨2, by omega, by omega, by omega, by constructor <;> intro <;> omega⟩
  · exact ⟨N, by omega, by omega, by omega, by constructor <;> intro <;> omega⟩

/-- Creencia por plausibilidad PARCIAL: mundos sin otro estrictamente más plausible. -/
def RP (E : Fin N → W → Prop) (lt : W → W → Prop) (t : Fin N) (w v : W) : Prop :=
  Hist E t w v ∧ ∀ u, Hist E t w u → ¬ lt u v

/-- `0` gana a los días `≥ 2`; `2` gana a los `≥ 3`; el día 1 no se compara con nadie. -/
def lt4 (N : Nat) (u v : Fin (N + 1)) : Prop := (u.val = 0 ∧ 2 ≤ v.val) ∨ (u.val = 2 ∧ 3 ≤ v.val)

/-- **H-P1 con plausibilidad parcial:** testigo para todo `N ≥ 4`, un solo alumno y una sola vara.
Es también un contraejemplo al teorema unificado si se quita que la plausibilidad sea total. -/
theorem HP1_parcial (N : Nat) (hN : 4 ≤ N) :
    ((∀ u, ¬ lt4 N u u) ∧ ∀ u v x, lt4 N u v → lt4 N v x → lt4 N u x) ∧
    let M := una (Ed N) (RP (Ed N) (lt4 N))
    M.A1 ∧ M.A2 ∧ M.NTObs ∧ (∀ w, Unico M.E w) ∧ M.P2 (by omega) ∧ M.P3 (by omega) ∧
    ¬ M.P1 (by omega) ∧ M.NTSorpresa ∧ M.NTAnuncio (by omega) := by
  refine ⟨⟨by intro u; simp only [lt4]; omega, by intro u v x; simp only [lt4]; omega⟩, ?_⟩
  refine testigo_P1_de (by omega) _
    (fun t v => (t = 0 → v < 2) ∧ (t = 1 → v < 3) ∧ (t = 2 → v = 2)) ?_ ?_
    (by refine ⟨?_, ?_, ?_⟩ <;> intro <;> omega) (by refine ⟨?_, ?_, ?_⟩ <;> intro <;> omega)
    ⟨2, by omega, fun u _ _ h => h.2.2 rfl⟩
  · intro t w v
    constructor
    · rintro ⟨h1, h2⟩
      rcases (hist_Ed t w v).1 h1 with h | ⟨h3, h4⟩
      · exact Or.inl h
      · refine Or.inr ⟨h3, h4, ?_, ?_, ?_⟩
        · intro ht
          have := h2 ⟨0, by omega⟩ ((hist_Ed _ _ _).2 (Or.inr ⟨h3, by simp; omega⟩))
          simp [lt4] at this; omega
        · intro ht
          have := h2 ⟨2, by omega⟩ ((hist_Ed _ _ _).2 (Or.inr ⟨h3, by simp; omega⟩))
          simp [lt4] at this; omega
        · intro ht
          have := h2 ⟨2, by omega⟩ ((hist_Ed _ _ _).2 (Or.inr ⟨h3, by simp; omega⟩))
          simp [lt4] at this; omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩)
      · refine ⟨(hist_Ed _ _ _).2 (Or.inl ⟨h1, h2⟩), ?_⟩
        intro u hu
        rcases (hist_Ed _ _ _).1 hu with ⟨_, h⟩ | ⟨h, _⟩
        · subst h; subst h2; simp only [lt4]; omega
        · omega
      · refine ⟨(hist_Ed _ _ _).2 (Or.inr ⟨h1, h2⟩), ?_⟩
        intro u hu
        rcases (hist_Ed _ _ _).1 hu with ⟨h, _⟩ | ⟨_, h⟩
        · omega
        · simp only [lt4]
          by_cases t0 : t.val = 0
          · have := h3 t0; omega
          · by_cases t1 : t.val = 1
            · have := h4 t1; omega
            · by_cases t2 : t.val = 2
              · have := h5 t2; omega
              · omega
  · intro v _ h
    have hv := h.1 rfl
    refine ⟨by omega, v + 1, by omega, by omega, by omega, ?_, ?_, ?_⟩ <;> intro <;> omega

/-- Con `N = 3`, la plausibilidad parcial tampoco basta (creencias no contradictorias). -/
theorem N3_parcial_imposible (E : Fin 3 → W → Prop) (lt : W → W → Prop) (hU : ∀ w, Unico E w)
    (hser : ∀ t w, ∃ v, RP E lt t w v) (hP2 : (una E (RP E lt)).P2 (by omega))
    (hB : (una E (RP E lt)).NTAnuncio (by omega)) : ¬ (una E (RP E lt)).NTSorpresa := by
  rintro ⟨w, d, hd, hSa⟩
  obtain ⟨⟨w0, hB⟩, _⟩ := hB
  have hist0 : ∀ x y, Hist E 0 x y := fun x y j hj => absurd hj (Nat.not_lt_zero _)
  have hlw : Limpio E d w := fun j hj he => by have := congrArg Fin.val (hU w _ _ he hd); omega
  obtain ⟨v, hv⟩ := hser 0 w0
  -- si toda creencia inicial es "examen el día 0", el anuncio falla en ella
  have cero : (∀ v, RP E lt 0 w0 v → E 0 v) → False := by
    intro h
    exact (hB v hv).2 0 (h v hv) (fun u hu => h u ⟨hist0 _ _, fun x _ => hu.2 x (hist0 _ _)⟩)
  by_cases h0 : d.val = 0
  · have : d = 0 := Fin.ext h0
    subst this
    exact cero fun u hu => hSa u ⟨hist0 _ _, fun x _ => hu.2 x (hist0 _ _)⟩
  · by_cases h1 : d.val = 1
    · have : d = 1 := Fin.ext h1
      subst this
      apply cero
      intro u hu
      apply Classical.byContradiction; intro hn
      have hh : ∀ x y, ¬ E 0 x → ¬ E 0 y → Hist E 1 x y := by
        intro x y hx hy j hj
        have : j = 0 := Fin.ext (by simp at hj ⊢; omega)
        subst this; exact ⟨fun h => absurd h hx, fun h => absurd h hy⟩
      have hw0 : ¬ E 0 w := hlw 0 (by decide)
      have hu1 : E 1 u := hSa u ⟨hh _ _ hw0 hn, fun x _ => hu.2 x (hist0 _ _)⟩
      refine (hB u hu).2 1 hu1 (fun x hx => hSa x ⟨Hist.trans (hh _ _ hw0 hn) hx.1, ?_⟩)
      exact fun y hy => hx.2 y (Hist.trans (hh _ _ hn hw0) hy)
    · have : d = ult (by omega) := Fin.ext (by have := d.isLt; simp [ult]; omega)
      subst this
      exact hP2 w hlw hSa

end Ronda2.Hip
#print axioms Ronda2.Hip.N1_sin_NTAnuncio
#print axioms Ronda2.Hip.N2_P2_sin_NTSorpresa
#print axioms Ronda2.Hip.N2_una_vara_imposible
#print axioms Ronda2.Hip.HP2_testigo
#print axioms Ronda2.Hip.HP1_salto
#print axioms Ronda2.Hip.HP1_parcial
#print axioms Ronda2.Hip.N3_parcial_imposible
