import SurpriseExam.Nucleo

/-!
# F4a — Familia 4 (parte dinámica): Anuncios públicos no autorreferenciales (`F4-PAL`)

Formalización en Lean 4 (sin Mathlib, sin tácticas de decisión nativa y sin axiomas extra),
enlazada con `SurpriseExam.Nucleo`.

## Textos que formaliza (ver `textos/citas.md`)

- **`F4-PAL` (Gerbrandy 2007 — actualización dinámica no autorreferencial en PAL):**
  - Baltag, A., Bezhanishvili, N. y Fernández-Duque, D. (2022), *"The Topology of Surprise"*,
    *Proc. KR 2022* 19(1):33–42 (§4, pp. 38–39, reconstrucción formal completa de Gerbrandy
    2007) `[DIRECTA]`.
  - Marcoci, A. (2010), *The Surprise Examination Paradox in Dynamic Epistemic Logic*,
    ILLC MoL-2010-18 (cap. 3, índice p. 37) `[DIRECTA]`.
  - Gerbrandy, J. (2007), *"The Surprise Examination in Dynamic Epistemic Logic"*,
    *Synthese* 155(1):21–33 (pp. 21–33) `[INDIRECTA — vía Baltag et al. KR 2022 §4]`.

## Nota de precisión sobre la reducción PAL (desviación registrada en §14 del diario)

Por el axioma de reducción `[φ]¬Kψ ↔ (φ → ¬K(φ → ψ))`, en `SURPRISE_PAL_reducida` se
conserva explícitamente el antecedente `no_antes i w` (`∧_{j<i} ¬p_j`), de modo que
`SURPRISE_PAL A w ↔ ∀ i, no_antes i w → ¬K_PAL A (fun v => v.val ≤ i.val) w`.
-/

namespace SurpriseExam.Familia4PAL

open SurpriseExam.Nucleo

/-- Universo inicial de `N` días: en el mundo `w : Fin N`, el examen ocurre el día `w`. -/
def X_inicial (N : Nat) : Fin N → Prop := fun _ => True

/-- Ningún examen ocurrió antes del día `i` (`∧_{j<i} ¬p_j`). -/
def no_antes {N : Nat} (i : Fin N) : Fin N → Prop :=
  fun v => ∀ j : Fin N, j.val < i.val → v ≠ j

/-- Operador de conocimiento en el submodelo público `A` (relación universal `S5`). -/
def K_PAL {N : Nat} (A : Fin N → Prop) (φ : Fin N → Prop) : Fin N → Prop :=
  fun _ => ∀ v : Fin N, A v → φ v

/-- Restricción de submodelo tras anunciar públicamente `φ` (`A | φ`). -/
def act {N : Nat} (A : Fin N → Prop) (φ : Fin N → Prop) : Fin N → Prop :=
  fun v => A v ∧ φ v

/-- Fórmula `SURPRISE` no autorreferencial de Gerbrandy (2007) en un submodelo `A`. -/
def SURPRISE_PAL {N : Nat} (A : Fin N → Prop) (w : Fin N) : Prop :=
  ∀ i : Fin N, no_antes i w → ¬ K_PAL (act A (no_antes i)) (fun v => v = i) w

/-- Forma reducida tras aplicar el axioma de reducción de PAL (conservando el antecedente). -/
def SURPRISE_PAL_reducida {N : Nat} (A : Fin N → Prop) (w : Fin N) : Prop :=
  ∀ i : Fin N, no_antes i w → ¬ K_PAL A (fun v => v.val ≤ i.val) w

/-- Una actualización pública `[SURPRISE]` sobre el submodelo `A`. -/
def paso_PAL {N : Nat} (A : Fin N → Prop) : Fin N → Prop :=
  act A (SURPRISE_PAL A)

/-- Iteración de `k` actualizaciones públicas `[SURPRISE]` consecutivas. -/
def iter_PAL {N : Nat} : Nat → (Fin N → Prop) → (Fin N → Prop)
  | 0, A => A
  | k + 1, A => paso_PAL (iter_PAL k A)

/-- Puente hacia el modelo multi-tiempo `Nucleo.Modelo` de F3b. -/
def m_PAL {N : Nat} (A : Fin N → Prop) : Modelo (Fin N) N where
  E d w := d = w
  R t w v := A v ∧ ((w.val < t.val ∧ v = w) ∨ (t.val ≤ w.val ∧ t.val ≤ v.val))

private theorem no_antes_iff {N : Nat} (i w : Fin N) :
    no_antes i w ↔ i.val ≤ w.val := by
  constructor
  · intro hna
    by_cases h : w.val < i.val
    · exfalso
      exact hna ⟨w.val, by omega⟩ h rfl
    · omega
  · intro hle j hj hweq
    subst hweq
    omega

/--
Equivalencia entre `SURPRISE_PAL`, su forma reducida `SURPRISE_PAL_reducida` y la
caracterización semántica "existe algún día estrictamente posterior aún posible en `A`".
-/
theorem F4PAL_equivalencia_reduccion {N : Nat} (A : Fin N → Prop) (w : Fin N) :
    (SURPRISE_PAL A w ↔ SURPRISE_PAL_reducida A w) ∧
    (SURPRISE_PAL A w ↔ ∃ v : Fin N, A v ∧ w.val < v.val) := by
  have h1 : SURPRISE_PAL A w ↔ ∃ v : Fin N, A v ∧ w.val < v.val := by
    constructor
    · intro hS
      have hnotK := hS w ((no_antes_iff w w).mpr (Nat.le_refl w.val))
      apply Classical.byContradiction
      intro hne
      apply hnotK
      intro v ⟨hAv, hnav⟩
      have hge : w.val ≤ v.val := (no_antes_iff w v).mp hnav
      by_cases hlt : w.val < v.val
      · exact False.elim (hne ⟨v, hAv, hlt⟩)
      · exact Fin.ext (by omega)
    · intro ⟨v, hAv, hlt⟩ i hnai hK
      have hiw : i.val ≤ w.val := (no_antes_iff i w).mp hnai
      have hnav : no_antes i v := (no_antes_iff i v).mpr (by omega)
      have hvi : v = i := hK v ⟨hAv, hnav⟩
      have := congrArg Fin.val hvi
      omega
  have h2 : SURPRISE_PAL_reducida A w ↔ ∃ v : Fin N, A v ∧ w.val < v.val := by
    constructor
    · intro hSr
      have hnotK := hSr w ((no_antes_iff w w).mpr (Nat.le_refl w.val))
      apply Classical.byContradiction
      intro hne
      apply hnotK
      intro v hAv
      by_cases hlt : w.val < v.val
      · exact False.elim (hne ⟨v, hAv, hlt⟩)
      · omega
    · intro ⟨v, hAv, hlt⟩ i hnai hK
      have hiw : i.val ≤ w.val := (no_antes_iff i w).mp hnai
      have hle : v.val ≤ i.val := hK v hAv
      omega
  exact ⟨h1.trans h2.symm, h1⟩

/-- Conexión directa entre `F4-PAL` y `SurpriseExam.Nucleo.Modelo` de F3b. -/
theorem F4PAL_puente_Nucleo {N : Nat} (A : Fin N → Prop) :
    (m_PAL A).Obs_global ∧ (m_PAL A).Ret_global ∧ (m_PAL A).KK_global ∧
    (∀ (t : Fin N) (w : Fin N), A w → (m_PAL A).R t w w) ∧
    (∀ w : Fin N, (m_PAL A).E_exacto w ∧ ((m_PAL A).S w ↔ SURPRISE_PAL A w)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t w hprev v hR j hj
    have htw : t.val ≤ w.val := by
      by_cases hwlt : w.val < t.val
      · exfalso
        exact hprev ⟨w.val, by omega⟩ hwlt rfl
      · omega
    have htv : t.val ≤ v.val := by
      rcases hR.2 with ⟨h1, _⟩ | ⟨_, h2⟩
      · omega
      · exact h2
    intro hveqj
    have hjv : j.val = v.val := congrArg Fin.val hveqj
    omega
  · intro r t hrt w v hR
    refine ⟨hR.1, ?_⟩
    rcases hR.2 with ⟨_, hvw⟩ | ⟨htw, htv⟩
    · by_cases hwr : w.val < r.val
      · left; exact ⟨hwr, hvw⟩
      · right; subst hvw; exact ⟨by omega, by omega⟩
    · right; exact ⟨by omega, by omega⟩
  · intro t w u v h1 h2
    refine ⟨h2.1, ?_⟩
    rcases h1.2 with ⟨_, huw⟩ | ⟨htw, htu⟩
    · subst huw; exact h2.2
    · rcases h2.2 with ⟨hult, _⟩ | ⟨_, htv⟩
      · omega
      · right; exact ⟨htw, htv⟩
  · intro t w hAw
    refine ⟨hAw, ?_⟩
    by_cases hwlt : w.val < t.val
    · left; exact ⟨hwlt, rfl⟩
    · right; exact ⟨by omega, by omega⟩
  · intro w
    refine ⟨⟨⟨w, rfl⟩, fun d₁ d₂ h1 h2 => h1.trans h2.symm⟩, ?_⟩
    rw [(F4PAL_equivalencia_reduccion A w).2]
    constructor
    · intro hS
      have hnotK := hS w rfl
      apply Classical.byContradiction
      intro hne
      apply hnotK
      intro v hR
      rcases hR.2 with ⟨hwlt, _⟩ | ⟨_, hle⟩
      · omega
      · by_cases hlt : w.val < v.val
        · exact False.elim (hne ⟨v, hR.1, hlt⟩)
        · exact Fin.ext (by omega)
    · intro ⟨v, hAv, hlt⟩ d hd hK
      subst hd
      have hRv : (m_PAL A).R d d v := ⟨hAv, Or.inr ⟨Nat.le_refl d.val, by omega⟩⟩
      have hdv : d = v := hK v hRv
      have := congrArg Fin.val hdv
      omega

/-- Una única actualización `[SURPRISE]` elimina exactamente el último día `N − 1`. -/
theorem F4PAL_una_actualizacion (N : Nat) (hN : 0 < N) (w : Fin N) :
    paso_PAL (X_inicial N) w ↔ w.val < N - 1 := by
  dsimp [paso_PAL, act]
  rw [(F4PAL_equivalencia_reduccion (X_inicial N) w).2]
  dsimp [X_inicial]
  constructor
  · intro ⟨_, v, _, hlt⟩
    have hvlt := v.isLt
    omega
  · intro hwlt
    exact ⟨trivial, ⟨N - 1, by omega⟩, trivial, by change w.val < N - 1; omega⟩

/-- Para todo `N ≥ 2`, una sola actualización `[SURPRISE]` es consistente (`C1/C2`) e informativa (`C3`). -/
theorem F4PAL_consistente_e_informativo_ge2 (N : Nat) (hN2 : 2 ≤ N) :
    (∃ w : Fin N, paso_PAL (X_inicial N) w) ∧
    (X_inicial N ⟨N - 1, by omega⟩ ∧ ¬ paso_PAL (X_inicial N) ⟨N - 1, by omega⟩) := by
  have hN : 0 < N := by omega
  refine ⟨⟨⟨0, hN⟩, (F4PAL_una_actualizacion N hN ⟨0, hN⟩).mpr (by change 0 < N - 1; omega)⟩,
          trivial, ?_⟩
  intro hbad
  have hlt := (F4PAL_una_actualizacion N hN ⟨N - 1, by omega⟩).mp hbad
  change N - 1 < N - 1 at hlt
  omega

/-- Tras `k` actualizaciones públicas consecutivas sobreviven exactamente los días `w < N − k`. -/
theorem F4PAL_iteracion_exacta (N : Nat) (k : Nat) (w : Fin N) :
    iter_PAL k (X_inicial N) w ↔ w.val + k < N := by
  induction k generalizing w with
  | zero =>
    dsimp [iter_PAL, X_inicial]
    have := w.isLt
    constructor
    · intro _; omega
    · intro _; trivial
  | succ k ih =>
    dsimp [iter_PAL, paso_PAL, act]
    rw [(F4PAL_equivalencia_reduccion (iter_PAL k (X_inicial N)) w).2]
    constructor
    · intro ⟨_, v, hv, hlt⟩
      have hvlt : v.val + k < N := (ih v).mp hv
      omega
    · intro hbound
      have hwk : w.val + k < N := by omega
      have hnext : w.val + 1 < N := by omega
      let v : Fin N := ⟨w.val + 1, hnext⟩
      exact ⟨(ih w).mpr hwk, v, (ih v).mpr (by change w.val + 1 + k < N; omega),
             by change w.val < w.val + 1; omega⟩

/-- Hipótesis `H3` (extinción): iterar `N` veces `[SURPRISE]` vacía el modelo por completo. -/
theorem F4PAL_extincion (N : Nat) (w : Fin N) : ¬ iter_PAL N (X_inicial N) w := by
  intro h
  have := (F4PAL_iteracion_exacta N N w).mp h
  omega

/--
Fallo de `Éxito` / `C5` post-anuncio (`∀ N ≥ 2`): el nuevo último día `N − 2` sobrevive al
anuncio `[SURPRISE]`, pero `SURPRISE` ya es falso en él tras la actualización.
-/
theorem F4PAL_fallo_exito_C5 (N : Nat) (hN2 : 2 ≤ N) :
    let A1 := paso_PAL (X_inicial N)
    let wpen : Fin N := ⟨N - 2, by omega⟩
    A1 wpen ∧ ¬ SURPRISE_PAL A1 wpen := by
  intro A1 wpen
  have hN : 0 < N := by omega
  refine ⟨(F4PAL_una_actualizacion N hN wpen).mpr (by change N - 2 < N - 1; omega), ?_⟩
  rw [(F4PAL_equivalencia_reduccion A1 wpen).2]
  intro ⟨v, hAv, hlt⟩
  have hvlt := (F4PAL_una_actualizacion N hN v).mp hAv
  change N - 2 < v.val at hlt
  omega

/-- En `N = 2`, tras anunciar `SURPRISE`, `SURPRISE` resulta falso en todo mundo sobreviviente. -/
theorem F4PAL_n2_mooreano :
    let A1 := paso_PAL (X_inicial 2)
    ∀ w : Fin 2, A1 w → ¬ SURPRISE_PAL A1 w := by
  intro A1 w hAw hS
  have hlt := (F4PAL_una_actualizacion 2 (by decide) w).mp hAw
  have ⟨v, hAv, hwv⟩ := (F4PAL_equivalencia_reduccion A1 w).2.mp hS
  have hvlt := (F4PAL_una_actualizacion 2 (by decide) v).mp hAv
  omega

/-- Coste en `N = 1` (`C6`): incluso una sola actualización `[SURPRISE]` vacía el modelo. -/
theorem F4PAL_fallo_n1_C6 (w : Fin 1) : ¬ paso_PAL (X_inicial 1) w := by
  intro h
  have := (F4PAL_una_actualizacion 1 (by decide) w).mp h
  omega

end SurpriseExam.Familia4PAL
