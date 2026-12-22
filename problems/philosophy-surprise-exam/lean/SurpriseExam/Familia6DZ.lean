/-!
# F4c — `F6-DZ`: Dietzfelbinger (2026), marco proposicional, S5 y lectura existencial (`H5`)

Formalización en Lean 4 (sin Mathlib, sin tácticas de decisión nativa y sin axiomas extra)
para todo `N ≥ 1` (días `0, …, N − 1` más la opción `none = N`).

## Texto que formaliza (ver `textos/citas.md`)

- Dietzfelbinger, M. (2026), *"Dismantling the Surprise Test 'Paradox'"*,
  `arXiv:2601.19418v2` `[math.LO]`, §§3.1–3.4 (Def. 3.5, Obs. 3.6, Lema 3.7, Obs. 3.8),
  §§4.1–4.3 (Prop. 4.0, Cor. 4.0, Teorema 4.1), §5 (lectura existencial) y §6 (versión
  modal `S5`: `□σ` frente a `◇σ` y `□◇σ`) `[DIRECTA]`.

## Relación con el pre-registro congelado (`§11`)

- Certifica **`H5`**: debilitar el anuncio de `□σ` a `◇σ` (o `□◇σ` en `S5`) conserva
  lógica clásica, cierre deductivo completo y autorreferencia sin contradicción, pero no
  elimina ninguna posibilidad de la clase de equivalencia (`C3`: **`FALLO DESCUBIERTO`**).
-/

namespace SurpriseExam.Familia6DZ

/-! ## 1. Marco proposicional sobre ejecuciones `R = {0, …, N − 1, none}` (§§3.1–3.4) -/

/-- Espacio de ejecuciones posibles `R = {0, …, N − 1, none}` (con `none = N`). -/
abbrev Run (N : Nat) := Fin (N + 1)

/-- Ejecución en la que no hay examen (`none`). -/
def none_run (N : Nat) : Run N := ⟨N, Nat.lt_succ_self N⟩

/-- Predicado `r ∈ D`: la ejecución `r` corresponde a un día de examen `< N`. -/
def isDay {N : Nat} (r : Run N) : Prop := r.val < N

/-- Sistema de axiomas proposicionales representado semánticamente (bajo `Ax_=1`). -/
abbrev AxSys (N : Nat) := (Run N → Prop) → Prop

/-- Satisfacción de todos los axiomas de `A` por la ejecución `r` (`r ⊨ A`). -/
def sat {N : Nat} (A : AxSys N) (r : Run N) : Prop :=
  ∀ φ : Run N → Prop, A φ → φ r

/-- Consecuencia proposicional (`A ⊢ φ`, por completitud proposicional §3.2). -/
def entails {N : Nat} (A : AxSys N) (φ : Run N → Prop) : Prop :=
  ∀ r : Run N, sat A r → φ r

/-- Conjunto de `A`-p-conocimiento (Def. 3.3): `A ⊢ ⟨c_T ∈ K⟩`. -/
def pKnowledgeSet {N : Nat} (A : AxSys N) (K : Run N → Prop) : Prop :=
  entails A K

/-- Mínimo conjunto de `A`-p-conocimiento `K_A` (intersección de todos los `K`). -/
def K_min {N : Nat} (A : AxSys N) (r : Run N) : Prop :=
  ∀ K : Run N → Prop, pKnowledgeSet A K → K r

/-- Caracterización exacta: `r ∈ K_A` si y solo si `r ⊨ A`. -/
theorem K_min_iff_sat {N : Nat} (A : AxSys N) (r : Run N) :
    K_min A r ↔ sat A r := by
  constructor
  · intro h
    exact h (sat A) (fun _ hx => hx)
  · intro hsat K hK
    exact hK r hsat

/-- `r` es el elemento máximo de `K` respecto al orden lineal sobre `Run N`. -/
def isMaxOf {N : Nat} (K : Run N → Prop) (r : Run N) : Prop :=
  K r ∧ ∀ s : Run N, K s → s.val ≤ r.val

/-- `d` es `A`-p-sorprendente (`d ∈ D^A_surpr`, Def. 3.5). -/
def surprising {N : Nat} (A : AxSys N) (d : Run N) : Prop :=
  isDay d ∧ K_min A d ∧ ¬ entails A (fun r => r.val ≤ d.val)

/-- Fórmula caracterizadora `σ^A` (Def. 3.6/3.7, §3.4). -/
def sigma_A {N : Nat} (A : AxSys N) (r : Run N) : Prop :=
  ∀ K : Run N → Prop, pKnowledgeSet A K → K r ∧ ¬ isMaxOf K r

/-- Utilidad clásica para extraer un testigo de una negación universal. -/
private theorem exists_not_of_not_forall {α : Type} {P : α → Prop} (h : ¬ ∀ x, P x) :
    ∃ x, ¬ P x := by
  apply Classical.byContradiction
  intro hne
  apply h
  intro x
  apply Classical.byContradiction
  intro hnx
  exact hne ⟨x, hnx⟩

/-- Auxiliar: todo subconjunto no vacío acotado por `N` posee un máximo. -/
private theorem existe_max_acotado (M : Nat) (P : Nat → Prop)
    (hex : ∃ k : Nat, k ≤ M ∧ P k) :
    ∃ m : Nat, m ≤ M ∧ P m ∧ ∀ k : Nat, P k → k ≤ M → k ≤ m := by
  induction M with
  | zero =>
    rcases hex with ⟨k, hk0, hPk⟩
    have h0 : k = 0 := by omega
    subst h0
    exact ⟨0, Nat.le_refl 0, hPk, fun j _ hj => by omega⟩
  | succ M ih =>
    by_cases htop : P (M + 1)
    · exact ⟨M + 1, Nat.le_refl _, htop, fun _ _ hj => hj⟩
    · have hex' : ∃ k : Nat, k ≤ M ∧ P k := by
        rcases hex with ⟨k, hk, hPk⟩
        by_cases heq : k = M + 1
        · subst heq; exact False.elim (htop hPk)
        · exact ⟨k, by omega, hPk⟩
      rcases ih hex' with ⟨m, hm, hPm, hmax⟩
      refine ⟨m, by omega, hPm, ?_⟩
      intro j hPj hj
      by_cases heq : j = M + 1
      · subst heq; exact False.elim (htop hPj)
      · exact hmax j hPj (by omega)

/--
Observación 3.6 (teorema de la deducción proposicional, §3.4):
`d ∈ D^A_surpr` equivale a `A ∪ {c_T ≥ d} ⊬ c_T = d`.
-/
theorem F6DZ_obs_deduccion {N : Nat} (A : AxSys N) (d : Run N) :
    surprising A d ↔
      isDay d ∧ K_min A d ∧ ¬ (∀ r : Run N, sat A r → d.val ≤ r.val → r = d) := by
  constructor
  · intro ⟨hD, hK, hne⟩
    refine ⟨hD, hK, ?_⟩
    intro hall
    apply hne
    intro r hr
    by_cases hle : r.val ≤ d.val
    · exact hle
    · have heq : r = d := hall r hr (by omega)
      subst heq
      exact Nat.le_refl _
  · intro ⟨hD, hK, hnot⟩
    refine ⟨hD, hK, ?_⟩
    intro hent
    apply hnot
    intro r hr hge
    have hle := hent r hr
    exact Fin.ext (by omega)

/--
Lema 3.7 (Dietzfelbinger 2026, §3.4, `∀ N ≥ 1`): equivalencia de las cuatro
caracterizaciones de un día sorprendente `d ∈ D`:
`(i) d ⊨ σ^A`, `(ii) ∀ K` de `A`-p-conocimiento, `d ∈ K` y `d ≠ max K`,
`(iii) d ∈ K_A` y `d ≠ max K_A`, `(iv) d ∈ D^A_surpr`.
-/
theorem F6DZ_lema_3_7 {N : Nat} (_hN : 0 < N) (A : AxSys N) (d : Run N) (hd : isDay d) :
    (sigma_A A d ↔ ∀ K : Run N → Prop, pKnowledgeSet A K → K d ∧ ¬ isMaxOf K d) ∧
    ((∀ K : Run N → Prop, pKnowledgeSet A K → K d ∧ ¬ isMaxOf K d) ↔
      K_min A d ∧ ¬ isMaxOf (K_min A) d) ∧
    ((K_min A d ∧ ¬ isMaxOf (K_min A) d) ↔ surprising A d) := by
  refine ⟨Iff.rfl, ?_, ?_⟩
  · constructor
    · intro h
      have hKA : pKnowledgeSet A (K_min A) := fun r hr => (K_min_iff_sat A r).mpr hr
      exact h (K_min A) hKA
    · intro ⟨hdK, hnotmax⟩ K hK
      refine ⟨hdK K hK, ?_⟩
      intro hmaxK
      apply hnotmax
      refine ⟨hdK, ?_⟩
      intro s hs
      exact hmaxK.2 s (hs K hK)
  · constructor
    · intro ⟨hdK, hnotmax⟩
      refine ⟨hd, hdK, ?_⟩
      intro hent
      apply hnotmax
      refine ⟨hdK, ?_⟩
      intro s hs
      exact hent s ((K_min_iff_sat A s).mp hs)
    · intro ⟨_, hdK, hnent⟩
      refine ⟨hdK, ?_⟩
      intro hmax
      apply hnent
      intro r hr
      exact hmax.2 r ((K_min_iff_sat A r).mpr hr)

/--
Observación 3.8 (Dietzfelbinger 2026, §3.4): si `A ⊢ ⟨c_T = r⟩`, no hay ningún
día sorprendente (`D^A_surpr = ∅`).
-/
theorem F6DZ_obs_singleton {N : Nat} (A : AxSys N) (r : Run N)
    (h : entails A (fun x => x = r)) :
    ∀ d : Run N, ¬ surprising A d := by
  intro d ⟨_, hdK, hnent⟩
  have hdeq : d = r := (K_min_iff_sat A d).mp hdK |> h d
  apply hnent
  intro x hx
  have hxeq : x = r := h x hx
  rw [hxeq, hdeq]
  exact Nat.le_refl _

/-! ## 2. Argumento de los estudiantes y Teorema 4.1 (§§4.2–4.3) -/

/--
Proposición 4.0 / Corolario 4.0 (Dietzfelbinger 2026, §4.2, `∀ N ≥ 1`):
si `A` exige `⟨c_T ∈ D⟩` y `σ^A` (de modo que se cumplen las condiciones `(4.3)`),
entonces `D^A_surpr = ∅` y `A` es inconsistente (`∀ r, ¬ sat A r`).
-/
theorem F6DZ_estudiantes_inconsistente {N : Nat} (_hN : 0 < N) (A : AxSys N)
    (_hD : entails A isDay) (hSig : entails A (sigma_A A)) :
    (∀ d : Run N, ¬ surprising A d) ∧ (∀ r : Run N, ¬ sat A r) := by
  have hnoSat : ∀ r : Run N, ¬ sat A r := by
    intro r0 hr0
    have hex : ∃ k : Nat, k ≤ N ∧ ∃ r : Run N, sat A r ∧ r.val = k :=
      ⟨r0.val, by have := r0.isLt; omega, r0, hr0, rfl⟩
    rcases existe_max_acotado N (fun k => ∃ r : Run N, sat A r ∧ r.val = k) hex with
      ⟨m, _, ⟨rmax, hrmax, hmval⟩, hmax⟩
    have hsig := hSig rmax hrmax
    have hKA : pKnowledgeSet A (K_min A) := fun r hr => (K_min_iff_sat A r).mpr hr
    have ⟨_, hnotmax⟩ := hsig (K_min A) hKA
    apply hnotmax
    refine ⟨(K_min_iff_sat A rmax).mpr hrmax, ?_⟩
    intro s hs
    have hsat_s := (K_min_iff_sat A s).mp hs
    rw [hmval]
    exact hmax s.val ⟨s, hsat_s, rfl⟩ (by have := s.isLt; omega)
  refine ⟨?_, hnoSat⟩
  intro d ⟨_, hdK, _⟩
  exact hnoSat d ((K_min_iff_sat A d).mp hdK)

/-- Sistema vacío `A_R = {Ax_=1}` (Teorema 4.1(a)–(c), §4.3). -/
def A_R (N : Nat) : AxSys N := fun _ => False

/-- Sistema truncado `A_d = {Ax_=1, c_T ≤ d}` (Teorema 4.1(d), §4.3). -/
def A_d {N : Nat} (d : Run N) : AxSys N := fun φ => φ = (fun r => r.val ≤ d.val)

/--
Teorema 4.1 (Dietzfelbinger 2026, §4.3, generalizado a todo `N ≥ 1`):
- **(a)** `A_R` es satisfecho por toda ejecución (`K_{A_R} = R`, consistente);
- **(b)** `D^{A_R}_surpr = D` (todo día es sorprendente);
- **(c)** `A_R ⊬ ⟨c_T ∈ D⟩`;
- **(d)** para todo día `d ∈ D` con `0 < d.val`, `A_d` cumple:
  `(i)` `r ⊨ A_d ↔ r ≤ d` (`K_{A_d} = {0, …, d}`, consistente),
  `(ii)` `x ∈ D^{A_d}_surpr ↔ x < d`,
  `(iii)` `A_d ⊬ ([A_d ⊢ c_T ≤ d] → c_T ≠ d)`.
-/
theorem F6DZ_teorema_4_1 (N : Nat) (_hN : 0 < N) :
    (∀ r : Run N, sat (A_R N) r ∧ K_min (A_R N) r) ∧
    (∀ d : Run N, surprising (A_R N) d ↔ isDay d) ∧
    ¬ entails (A_R N) isDay ∧
    (∀ d : Run N, 0 < d.val → isDay d →
      (∀ r : Run N, sat (A_d d) r ↔ r.val ≤ d.val) ∧
      (∀ x : Run N, surprising (A_d d) x ↔ x.val < d.val) ∧
      ¬ entails (A_d d) (fun r => entails (A_d d) (fun y => y.val ≤ d.val) → r ≠ d)) := by
  have hsatR : ∀ r : Run N, sat (A_R N) r := fun _ _ hf => False.elim hf
  refine ⟨fun r => ⟨hsatR r, (K_min_iff_sat (A_R N) r).mpr (hsatR r)⟩, ?_, ?_, ?_⟩
  · intro d
    constructor
    · exact fun h => h.1
    · intro hd
      refine ⟨hd, (K_min_iff_sat (A_R N) d).mpr (hsatR d), ?_⟩
      intro hent
      have hbad := hent (none_run N) (hsatR (none_run N))
      change N ≤ d.val at hbad
      unfold isDay at hd
      omega
  · intro hent
    have hbad := hent (none_run N) (hsatR (none_run N))
    unfold isDay none_run at hbad
    exact Nat.lt_irrefl N hbad
  · intro d _ hd
    have hsat_iff : ∀ r : Run N, sat (A_d d) r ↔ r.val ≤ d.val := by
      intro r
      constructor
      · intro h; exact h (fun x => x.val ≤ d.val) rfl
      · intro hle φ hφ; subst hφ; exact hle
    refine ⟨hsat_iff, ?_, ?_⟩
    · intro x
      constructor
      · intro ⟨_, hxK, hnent⟩
        have hxle : x.val ≤ d.val := (hsat_iff x).mp ((K_min_iff_sat (A_d d) x).mp hxK)
        by_cases hlt : x.val < d.val
        · exact hlt
        · have heq : x.val = d.val := by omega
          apply False.elim
          apply hnent
          intro r hr
          have := (hsat_iff r).mp hr
          omega
      · intro hlt
        refine ⟨by unfold isDay at hd ⊢; omega,
                (K_min_iff_sat (A_d d) x).mpr ((hsat_iff x).mpr (by omega)), ?_⟩
        intro hent
        have hbad := hent d ((hsat_iff d).mpr (Nat.le_refl _))
        omega
    · intro hent
      have hself : entails (A_d d) (fun y => y.val ≤ d.val) := fun y hy => (hsat_iff y).mp hy
      exact hent d ((hsat_iff d).mpr (Nat.le_refl _)) hself rfl

/-! ## 3. Versión modal `S5` (§6): `□σ` frente a `◇σ` y `□◇σ`, y certificación de `H5` -/

/-- Modelo `S5` de Kripke (relación de equivalencia) sobre ejecuciones `Run N` (§§6.3–6.5). -/
structure ModeloS5DZ (W : Type) (N : Nat) where
  R     : W → W → Prop
  refl  : ∀ w : W, R w w
  symm  : ∀ w v : W, R w v → R v w
  trans : ∀ w u v : W, R w u → R u v → R w v
  run   : W → Run N

def Box {W : Type} {N : Nat} (M : ModeloS5DZ W N) (P : W → Prop) (w : W) : Prop :=
  ∀ v : W, M.R w v → P v

def Dia {W : Type} {N : Nat} (M : ModeloS5DZ W N) (P : W → Prop) (w : W) : Prop :=
  ∃ v : W, M.R w v ∧ P v

/-- Fórmula `σ` en `S5` (§6.4–6.5): hay examen en `w` y no se sabe que ocurra `≤ run w`. -/
def sigma_S5 {W : Type} {N : Nat} (M : ModeloS5DZ W N) (w : W) : Prop :=
  isDay (M.run w) ∧ ¬ Box M (fun v => (M.run v).val ≤ (M.run w).val) w

/--
Imposibilidad de `□σ` en `S5` (Dietzfelbinger 2026, §6.6, `∀ N ≥ 1`):
en ningún modelo `S5` puede saberse `σ` (la lectura fuerte de los estudiantes es inconsistente).
-/
theorem F6DZ_S5_Box_sigma_inconsistente {W : Type} {N : Nat} (M : ModeloS5DZ W N)
    (_hN : 0 < N) (w0 : W) :
    ¬ Box M (sigma_S5 M) w0 := by
  intro hBox
  have hex : ∃ k : Nat, k ≤ N ∧ ∃ v : W, M.R w0 v ∧ (M.run v).val = k :=
    ⟨(M.run w0).val, by have := (M.run w0).isLt; omega, w0, M.refl w0, rfl⟩
  rcases existe_max_acotado N (fun k => ∃ v : W, M.R w0 v ∧ (M.run v).val = k) hex with
    ⟨m, _, ⟨vmax, hvmax, hmval⟩, hmax⟩
  have ⟨_, hnotBox⟩ := hBox vmax hvmax
  apply hnotBox
  intro u hvu
  have hw0u : M.R w0 u := M.trans w0 vmax u hvmax hvu
  rw [hmval]
  exact hmax (M.run u).val ⟨u, hw0u, rfl⟩ (by have := (M.run u).isLt; omega)

/-- En todo modelo `S5`, `◇P` equivale a `□◇P` (axioma 5 + T). -/
theorem F6DZ_S5_Dia_iff_BoxDia {W : Type} {N : Nat} (M : ModeloS5DZ W N)
    (P : W → Prop) (w : W) :
    Dia M P w ↔ Box M (Dia M P) w := by
  constructor
  · intro ⟨v, hwv, hPv⟩ u hwu
    exact ⟨v, M.trans u w v (M.symm w u hwu) hwv, hPv⟩
  · intro hBox
    exact hBox w (M.refl w)

/-- Modelo `S5` universal sobre `Run N` (`K_{A_R} = R`, sin descartar ninguna ejecución). -/
def m_S5_R (N : Nat) : ModeloS5DZ (Run N) N where
  R _ _ := True
  refl _ := trivial
  symm _ _ _ := trivial
  trans _ _ _ _ _ := trivial
  run r := r

/--
**Certificación de `H5` (Dietzfelbinger 2026, §§5–6, `∀ N ≥ 1`):**
la lectura existencial `◇σ` (equivalente a `□◇σ` en `S5`) es consistente en `m_S5_R N`
con `S5` clásico completo, todo día `d < N` satisface `σ`, y **no** se descarta ningún
mundo de `Run N` (ni siquiera `none`).
-/
theorem F6DZ_S5_existencial_H5 (N : Nat) (hN : 0 < N) :
    (∀ d : Fin N, sigma_S5 (m_S5_R N) ⟨d.val, by omega⟩) ∧
    (∀ w : Run N,
      Dia (m_S5_R N) (sigma_S5 (m_S5_R N)) w ∧
      Box (m_S5_R N) (Dia (m_S5_R N) (sigma_S5 (m_S5_R N))) w) := by
  have hsig_d : ∀ d : Fin N, sigma_S5 (m_S5_R N) ⟨d.val, by omega⟩ := by
    intro d
    refine ⟨d.isLt, ?_⟩
    intro hBox
    have hbad := hBox (none_run N) trivial
    change N ≤ d.val at hbad
    have := d.isLt
    omega
  refine ⟨hsig_d, ?_⟩
  intro w
  have hdia : Dia (m_S5_R N) (sigma_S5 (m_S5_R N)) w :=
    ⟨⟨0, by omega⟩, trivial, hsig_d ⟨0, hN⟩⟩
  exact ⟨hdia, (F6DZ_S5_Dia_iff_BoxDia (m_S5_R N) _ w).mp hdia⟩

/--
**Fallo de `C3` en la lectura existencial (`H5`, resultado general `∀ W, ∀ N`):**
en cualquier modelo `S5` donde `◇σ` valga en `w0`, **todo** mundo `u` accesible desde `w0`
satisface tanto `◇σ` como `□◇σ`; por tanto, actualizar con `◇σ` o `□◇σ` **no** elimina
ninguna posibilidad de la clase de equivalencia de `w0` (`K_después = K_antes`).
-/
theorem F6DZ_S5_C3_no_reduce {W : Type} {N : Nat} (M : ModeloS5DZ W N) (w0 : W)
    (hdia : Dia M (sigma_S5 M) w0) :
    ∀ u : W, M.R w0 u →
      Dia M (sigma_S5 M) u ∧ Box M (Dia M (sigma_S5 M)) u := by
  intro u hwu
  have hBoxDia := (F6DZ_S5_Dia_iff_BoxDia M (sigma_S5 M) w0).mp hdia
  have hdia_u := hBoxDia u hwu
  exact ⟨hdia_u, (F6DZ_S5_Dia_iff_BoxDia M (sigma_S5 M) u).mp hdia_u⟩

end SurpriseExam.Familia6DZ
