import SurpriseExam.Nucleo
import SurpriseExam.Contramodelos

/-!
# F4c — `F5-KK`: Margen de error y rechazo de `KK`

Formalización en Lean 4 (sin Mathlib, sin tácticas de decisión nativa y sin axiomas extra)
para todo `N ≥ 1`.

## Marca de fidelidad y fuentes (ver `textos/citas.md`)

- **`INDIRECTA — reconstrucción propia a partir de fuente secundaria`** (mismo criterio
  declarado en F2 §11.4): reconstrucción propia del principio de margen de error
  (`|w − v| ≤ 1`, marco reflexivo y simétrico **no transitivo**) a partir de:
  - Hemp, D. (s.f.), *"KK Principle"*, *Internet Encyclopedia of Philosophy* (IEP),
    reconstruyendo McLelland y Chihara (1975), *J. Philos. Logic* 4:71–89,
    Williamson (1992), *Mind* 101:226–232 y Williamson (2000), pp. 95–97, 135–146 `[DIRECTA como fuente secundaria]`.
  - Sorensen, R. (2022, rev.), *"Epistemic Paradoxes"*, SEP §2 `[DIRECTA como fuente secundaria]`.
  - Marcoci, A. (2010), MSc Thesis ILLC (pp. 12–13, 15) `[DIRECTA como fuente secundaria]`.

## Aviso sobre el coste en `N = 2`

`F5KK_N2_especifico_del_modelo` demuestra explícitamente que la imposibilidad de saber el
anuncio en `m_margen 2` es **propia de este modelo** de margen `|w − v| ≤ 1` (donde `0` y
`1` son indistinguibles y no hay mundo sin examen), **no** de toda solución que rechace `KK`
(como prueba `Contramodelos.cm_sin_KK 2`). En cambio, `N = 1` sí cae en todo modelo reflexivo
sin necesidad de `KK` (`F5KK_coste_N1_general`).
-/

namespace SurpriseExam.Familia5KK

open SurpriseExam.Nucleo
open SurpriseExam.Contramodelos

/--
Modelo de margen de error de tamaño `N` sobre `Fin N`:
- `E d w := w = d` (el examen ocurre exactamente el día `d`).
- `R t w v := (w < t ∧ v = w) ∨ (t ≤ w ∧ t ≤ v ∧ |w − v| ≤ 1)` (el pasado ya se distingue;
  el presente/futuro admite confusión a distancia `≤ 1`).
-/
def m_margen (N : Nat) : Modelo (Fin N) N where
  E d w := w = d
  R t w v :=
    (w.val < t.val ∧ v = w) ∨
    (t.val ≤ w.val ∧ t.val ≤ v.val ∧ w.val ≤ v.val + 1 ∧ v.val ≤ w.val + 1)

/-- Conocimiento inicial iterado `k` veces: `K_0^0 P = P`, `K_0^{k+1} P = K_0 (K_0^k P)`. -/
def K0_iter {W : Type} {N : Nat} (M : Modelo W N) (hN : 0 < N) :
    Nat → (W → Prop) → W → Prop
  | 0,     P => P
  | k + 1, P => M.K ⟨0, hN⟩ (K0_iter M hN k P)

/--
Propiedades estructurales de `m_margen N` (`∀ N ≥ 1`):
cumple `T_global`, `D_global`, simetría global (`B`), `Obs_global` y `Ret_global`,
y **refuta `KK_global`** siempre que `N ≥ 3`.
-/
theorem F5KK_propiedades_marco (N : Nat) (hN : 0 < N) :
    let M := m_margen N
    M.T_global ∧
    M.D_global ∧
    (∀ (t : Fin N) (w v : Fin N), M.R t w v → M.R t v w) ∧
    M.Obs_global ∧
    M.Ret_global ∧
    (3 ≤ N → ¬ M.KK_global) := by
  intro M
  have hT : M.T_global := by
    intro t w
    by_cases hlt : w.val < t.val
    · left; exact ⟨hlt, rfl⟩
    · right; omega
  have hD : M.D_global := fun t w => ⟨w, hT t w⟩
  have hSym : ∀ (t w v : Fin N), M.R t w v → M.R t v w := by
    intro t w v h
    rcases h with ⟨hlt, rfl⟩ | ⟨h1, h2, h3, h4⟩
    · left; exact ⟨hlt, rfl⟩
    · right; exact ⟨h2, h1, h4, h3⟩
  have hObs : M.Obs_global := by
    intro t w hprev v hR j hj hEv
    have htw : t.val ≤ w.val := by
      by_cases hlt : w.val < t.val
      · exact False.elim (hprev w hlt rfl)
      · omega
    rcases hR with ⟨hlt, _⟩ | ⟨_, htv, _, _⟩
    · omega
    · have : v.val = j.val := congrArg Fin.val hEv
      omega
  have hRet : M.Ret_global := by
    intro r t hrt w v hRt
    rcases hRt with ⟨hlt, rfl⟩ | ⟨h1, h2, h3, h4⟩
    · exact hT r v
    · right; omega
  refine ⟨hT, hD, hSym, hObs, hRet, ?_⟩
  intro hN3 hKK
  let w0 : Fin N := ⟨0, hN⟩
  let w1 : Fin N := ⟨1, by omega⟩
  let w2 : Fin N := ⟨2, by omega⟩
  have h01 : M.R w0 w0 w1 := by right; change 0 ≤ 0 ∧ 0 ≤ 1 ∧ 0 ≤ 2 ∧ 1 ≤ 1; omega
  have h12 : M.R w0 w1 w2 := by right; change 0 ≤ 1 ∧ 0 ≤ 2 ∧ 1 ≤ 3 ∧ 2 ≤ 2; omega
  have h02 : M.R w0 w0 w2 := hKK w0 w0 w1 w2 h01 h12
  rcases h02 with ⟨hlt, _⟩ | ⟨_, _, _, hle⟩
  · exact Nat.not_lt_zero _ hlt
  · change 2 ≤ 0 + 1 at hle
    omega

/-- Auxiliar: en `m_margen N`, `Anuncio w ↔ w.val < N − 1`. -/
private theorem m_margen_Anuncio_iff (N : Nat) (_hN : 0 < N) (w : Fin N) :
    (m_margen N).Anuncio w ↔ w.val < N - 1 := by
  let M := m_margen N
  constructor
  · intro ⟨_, hS⟩
    by_cases hlt : w.val < N - 1
    · exact hlt
    · exfalso
      have hwlast : w.val = N - 1 := by have := w.isLt; omega
      apply hS w rfl
      intro v hR
      rcases hR with ⟨hlt', _⟩ | ⟨h1, _, _, _⟩
      · exact False.elim (Nat.lt_irrefl _ hlt')
      · apply Fin.ext
        have := v.isLt
        omega
  · intro hlt
    refine ⟨⟨⟨w, rfl⟩, fun d₁ d₂ h1 h2 => h1.symm.trans h2⟩, ?_⟩
    intro d hd hK
    subst hd
    let v : Fin N := ⟨w.val + 1, by omega⟩
    have hR : M.R w w v := by
      right
      exact ⟨Nat.le_refl _, by change w.val ≤ w.val + 1; omega,
             by change w.val ≤ (w.val + 1) + 1; omega,
             by change w.val + 1 ≤ w.val + 1; omega⟩
    have hveq : v = w := hK v hR
    have : w.val + 1 = w.val := congrArg Fin.val hveq
    omega

/--
**Conteo exacto de conocimiento iterado en `m_margen N` (`∀ N ≥ 1`, `∀ k : Nat`, `∀ w : Fin N`):**
`K_0^k(Anuncio)` vale en `w` si y solo si `w + k < N − 1` (donde `k = 0` es `Anuncio` mismo).
-/
theorem F5KK_iteracion_exacta (N : Nat) (hN : 0 < N) (k : Nat) (w : Fin N) :
    K0_iter (m_margen N) hN k (m_margen N).Anuncio w ↔ w.val + k < N - 1 := by
  induction k generalizing w with
  | zero =>
    simpa [K0_iter] using m_margen_Anuncio_iff N hN w
  | succ k ih =>
    constructor
    · intro hK
      have hself : (m_margen N).R ⟨0, hN⟩ w w := by right; exact ⟨Nat.zero_le _, Nat.zero_le _, by omega, by omega⟩
      have hwk : w.val + k < N - 1 := (ih w).mp (hK w hself)
      let wnext : Fin N := ⟨w.val + 1, by omega⟩
      have hstep : (m_margen N).R ⟨0, hN⟩ w wnext := by
        right
        exact ⟨Nat.zero_le _, Nat.zero_le _,
               by change w.val ≤ (w.val + 1) + 1; omega,
               by change w.val + 1 ≤ w.val + 1; omega⟩
      have hnext : wnext.val + k < N - 1 := (ih wnext).mp (hK wnext hstep)
      change (w.val + 1) + k < N - 1 at hnext
      omega
    · intro hlt v hR
      apply (ih v).mpr
      rcases hR with ⟨hlt0, _⟩ | ⟨_, _, _, hle⟩
      · exact False.elim (Nat.not_lt_zero _ hlt0)
      · change v.val ≤ w.val + 1 at hle
        omega

/--
**Testigo positivo de `F5-KK` (`∀ N ≥ 3`):** en `w0 = 0` valen `E_exacto`, `S`,
`K_Anuncio` y toda iteración `K_0^k(Anuncio)` con `k < N − 1`, pero falla `K_0^{N−1}(Anuncio)`.
-/
theorem F5KK_modelo_N_ge_3 (N : Nat) (hN3 : 3 ≤ N) :
    let hN : 0 < N := by omega
    let M := m_margen N
    let w0 : Fin N := ⟨0, hN⟩
    M.E_exacto w0 ∧ M.S w0 ∧ M.K_Anuncio hN w0 ∧
    (∀ k : Nat, k < N - 1 → K0_iter M hN k M.Anuncio w0) ∧
    ¬ K0_iter M hN (N - 1) M.Anuncio w0 := by
  intro hN M w0
  have hAn : M.Anuncio w0 := (m_margen_Anuncio_iff N hN w0).mpr (by change 0 < N - 1; omega)
  have hKA : M.K_Anuncio hN w0 := (F5KK_iteracion_exacta N hN 1 w0).mpr (by change 0 + 1 < N - 1; omega)
  refine ⟨hAn.1, hAn.2, hKA, ?_, ?_⟩
  · intro k hk
    exact (F5KK_iteracion_exacta N hN k w0).mpr (by change 0 + k < N - 1; omega)
  · intro hbad
    have := (F5KK_iteracion_exacta N hN (N - 1) w0).mp hbad
    change 0 + (N - 1) < N - 1 at this
    omega

/--
**Coste general en `N = 1` (`C6`):** en **todo** modelo reflexivo de 1 día, `K_Anuncio`
es imposible sin necesidad de `KK` (corolario directo de `Nucleo.choque_n1_T`).
-/
theorem F5KK_coste_N1_general {W : Type} (M : Modelo W 1) (w0 : W)
    (hT : M.T_w0_t0 (by omega) w0) :
    ¬ M.K_Anuncio (by omega) w0 :=
  fun hKA => choque_n1_T M w0 hKA hT

/--
**Coste en `N = 2` propio de `m_margen 2` (no de toda solución sin `KK`):**
(a) en `m_margen 2`, ningún mundo sabe el anuncio (`¬ K_Anuncio`);
(b) en cambio, `Contramodelos.cm_sin_KK 2` exhibe un modelo que rechaza `KK` y sí
    satisface `T_global, D_global, Obs_global, Ret_global, E_exacto, S` y `K_Anuncio`.
-/
theorem F5KK_N2_especifico_del_modelo :
    (∀ w : Fin 2, ¬ (m_margen 2).K_Anuncio (by omega) w) ∧
    (∃ (W : Type) (M : Modelo W 2) (w0 : W),
      M.T_global ∧ M.D_global ∧ M.Obs_global ∧ M.Ret_global ∧
      M.E_exacto w0 ∧ M.S w0 ∧ M.K_Anuncio (by omega) w0 ∧ ¬ M.KK_global) := by
  constructor
  · intro w hKA
    have hlt := (F5KK_iteracion_exacta 2 (by omega) 1 w).mp hKA
    omega
  · have h := cm_sin_KK 2 (by omega)
    rcases h with ⟨hEx, hS, hKA, hT, hD, hObs, hRet, hnoKK0⟩
    refine ⟨_, m_sin_KK 2, 0, hT, hD, hObs, hRet, hEx, hS, hKA, ?_⟩
    intro hKKg
    exact hnoKK0 (hKKg ⟨0, by omega⟩ 0)

end SurpriseExam.Familia5KK
