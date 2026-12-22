import SurpriseExam.Nucleo
import SurpriseExam.Familia2
import SurpriseExam.Familia3
import SurpriseExam.Bateria

/-!
# F6b — Fidelidad textual: formalización de `F3-BS` (Baltag y Smets)

Formalización en Lean 4 (sin Mathlib, sin tácticas de decisión nativa y sin axiomas extra)
de la propuesta efectiva de Baltag y Smets, donde la sorpresa se mide con **creencia `B`**
(mundos maximales en un orden de plausibilidad, no conocimiento `K`):

- Baltag (2009), *Surprise! Or How to Avoid Unexpected Exams*, slides 47–48, 60–65 y 70
  (`https://rmi.tsu.ge/tolo5/Abstracts/Surprise.pdf`, `DIRECTA`).
- Marcoci (2010), cap. 3, §3.3–3.4, pp. 41–45 (`DIRECTA` vía Wayback Machine).
- Baltag y Smets (2025), *How to Avoid Unexpected Exams*, LORI 2025, LNCS 16010,
  pp. 34–50, DOI `10.1007/978-981-95-2481-5_3` (`INDIRECTA`, sin copia abierta).

Reutiliza `ModeloPlaus`, `F3KB_K_es_S5_Obs_Ret`, `F3KB_B_es_K45_Obs_RM`, `F3KB_D_global_auto`
y `F3KB_colapso_RM_doxastico` de `Familia3.lean`, `Modelo2A` de `Familia2.lean`, y
`AnuncioCond` / `K_AnuncioCond` de `Bateria.lean`.
-/

namespace SurpriseExam.FidelidadF6b

open SurpriseExam.Nucleo
open SurpriseExam.Familia2
open SurpriseExam.Familia3
open SurpriseExam.Bateria

/--
Modelo canónico de punto fijo lineal de Baltag (2009, slides 60–65) y Marcoci (2010, §3.3 p. 43):
`N` días (`Fin N`, sin mundo "sin examen") con orden de plausibilidad `0 ← 1 ← … ← N − 1`
(`rank w := w.val`, donde rango `0` es el más plausible).
-/
def m_BS_lineal (N : Nat) : ModeloPlaus (Fin N) N where
  E d w := w.val = d.val
  rank w := w.val

/--
Actualización radical `⇑φ` sobre un `ModeloPlaus` con cota superior `maxR`: los mundos donde
vale `φ` conservan su rango; los mundos donde `¬φ` pasan por detrás (rango `+ maxR + 1`).
-/
noncomputable def upgradeRadicalBS {W : Type} {N : Nat} (M : ModeloPlaus W N)
    (maxR : Nat) (φ : W → Prop) : ModeloPlaus W N where
  E := M.E
  rank w := @ite Nat (φ w) (Classical.propDecidable (φ w)) (M.rank w) (M.rank w + (maxR + 1))

/--
Teorema 1 de F6b (`∀ N ≥ 1`): el modelo lineal `m_BS_lineal N` (`0 ← 1 ← … ← N − 1`) verifica
la estructura central de Baltag y Smets (`F3-BS`):
1. `K` es `S5 + Obs + Ret`; `B` es `KD45 + Obs` (con `¬T_B` y `¬Ret_B` para `N ≥ 2`).
2. En todo día `w : Fin N` falla la sorpresa doxástica `S_B` (`K ¬S_B` en todo tiempo y mundo).
3. `m_BS_lineal N` es un punto fijo de la actualización radical `⇑(S_B)`.
4. Para `N ≥ 2`, `R_B 0` reduce estrictamente `R_K 0` (`R_B 0 w 0 ∧ R_K 0 w 1 ∧ ¬R_B 0 w 1`),
   aprendiendo `B_0 E_0 ∧ K ¬S_B` (Baltag 2009, slide 70; Marcoci 2010, p. 43).
-/
theorem F3BS_punto_fijo_lineal (N : Nat) (hN : 0 < N) :
    let M := m_BS_lineal N
    M.aModeloK.T_global ∧ M.aModeloK.D_global ∧ M.aModeloK.KK_global ∧
    M.aModeloK.Obs_global ∧ M.aModeloK.Ret_global ∧
    M.aModeloB.D_global ∧ M.aModeloB.KK_global ∧ M.aModeloB.Obs_global ∧
    (∀ w : Fin N, ¬ M.aModeloB.S w) ∧
    (∀ (t : Fin N) (w : Fin N), M.aModeloK.K t (fun v => ¬ M.aModeloB.S v) w) ∧
    (∀ (maxR : Nat) (t : Fin N) (w v : Fin N),
      (upgradeRadicalBS M maxR M.aModeloB.S).R_B t w v ↔ M.R_B t w v) ∧
    ((h2 : 2 ≤ N) →
      ¬ M.aModeloB.T_global ∧ ¬ M.aModeloB.Ret_global ∧
      ∀ w : Fin N,
        M.R_B ⟨0, hN⟩ w ⟨0, hN⟩ ∧
        M.R_K ⟨0, hN⟩ w ⟨1, by omega⟩ ∧
        ¬ M.R_B ⟨0, hN⟩ w ⟨1, by omega⟩) := by
  intro M
  have hK := F3KB_K_es_S5_Obs_Ret M
  have hD_B := F3KB_D_global_auto M
  have hB := F3KB_B_es_K45_Obs_RM M
  have hnotS : ∀ w : Fin N, ¬ M.aModeloB.S w := by
    intro w hS
    apply hS w rfl
    intro v hRB
    have hge : w.val ≤ v.val := by
      by_cases hlt : v.val < w.val
      · exfalso
        have hbad : w.val = v.val := (hRB.1 v hlt).mpr rfl
        omega
      · omega
    have hle : v.val ≤ w.val := hRB.2 w (fun _ _ => Iff.rfl)
    change v.val = w.val
    omega
  refine ⟨hK.1, hK.2.1, hK.2.2.2.1, hK.2.2.2.2.1, hK.2.2.2.2.2,
          hD_B, hB.1, hB.2.2.1, hnotS, fun _ _ v _ => hnotS v, ?_, ?_⟩
  · intro maxR t w v
    have hrank : ∀ x : Fin N, (upgradeRadicalBS M maxR M.aModeloB.S).rank x = x.val + (maxR + 1) := by
      intro x
      dsimp [upgradeRadicalBS, M, m_BS_lineal]
      exact if_neg (hnotS x)
    constructor
    · intro ⟨hRK, hmin⟩
      refine ⟨hRK, fun u hKu => ?_⟩
      have h := hmin u hKu
      rw [hrank v, hrank u] at h
      change v.val ≤ u.val
      omega
    · intro ⟨hRK, hmin⟩
      refine ⟨hRK, fun u hKu => ?_⟩
      rw [hrank v, hrank u]
      have h : v.val ≤ u.val := hmin u hKu
      omega
  · intro h2
    refine ⟨?_, ?_, ?_⟩
    · intro hT
      have hle : (1 : Nat) ≤ 0 :=
        (hT ⟨0, hN⟩ ⟨1, by omega⟩).2 ⟨0, hN⟩ (fun _ hj => False.elim (Nat.not_lt_zero _ hj))
      omega
    · intro hRet
      let r : Fin N := ⟨0, hN⟩
      let t : Fin N := ⟨1, by omega⟩
      let w1 : Fin N := ⟨1, by omega⟩
      have hRBt : M.R_B t w1 w1 := by
        refine ⟨fun _ _ => Iff.rfl, fun u hKu => ?_⟩
        by_cases hlt : u.val < 1
        · exfalso
          have hbad : (1 : Nat) = 0 := (hKu ⟨0, hN⟩ (by change 0 < 1; omega)).mpr (by change u.val = 0; omega)
          omega
        · change (1 : Nat) ≤ u.val
          omega
      have hRBr : M.R_B r w1 w1 := hRet r t (by change 0 < 1; omega) w1 w1 hRBt
      have hle : (1 : Nat) ≤ 0 := hRBr.2 ⟨0, hN⟩ (fun _ hj => False.elim (Nat.not_lt_zero _ hj))
      omega
    · intro w
      refine ⟨⟨fun _ hj => False.elim (Nat.not_lt_zero _ hj), fun u _ => Nat.zero_le u.val⟩,
              fun _ hj => False.elim (Nat.not_lt_zero _ hj), ?_⟩
      intro ⟨_, hmin⟩
      have hle : (1 : Nat) ≤ 0 := hmin ⟨0, hN⟩ (fun _ hj => False.elim (Nat.not_lt_zero _ hj))
      omega

/--
Teorema 2 de F6b (`C8`, estudiante designado sincrónico para `F3-BS`):
si el anuncio de Chow `(‡)` mide la sorpresa con creencias doxásticas `Ba, Bb` (`M.Ra = R_Ba`,
`M.Rb = R_Bb`), entonces bastan serialidad `D_a` y transitividad `4_a` (sin factividad `T` ni
`D_b`) para refutar `Ba(‡_B) ∧ Ba(Bb(‡_B))`.
-/
theorem F3BS_C8_colapso_doxastico {W : Type} (M : Modelo2A W) (w0 : W)
    (hDa : ∃ v : W, M.Ra w0 v)
    (h4a : ∀ u v : W, M.Ra w0 u → M.Ra u v → M.Ra w0 v)
    (hBa : M.Ka M.AnuncioChow w0)
    (hBaBb : M.Ka (M.Kb M.AnuncioChow) w0) : False := by
  have hBaP1 : M.Ka M.P1 w0 := by
    intro v hv
    have hAn := hBa v hv
    rcases hAn.1 with hp1 | hp2
    · exact hp1
    · exfalso
      apply hAn.2.2.1 hp2
      intro u hvu
      rcases (hBaBb v hv u hvu).1 with hp1u | hp2u
      · exact False.elim (hAn.2.2.2 hp2 u hvu hp1u)
      · exact hp2u
  rcases hDa with ⟨v, hv⟩
  exact (hBa v hv).2.1 (hBaP1 v hv) (fun x hvx => hBaP1 x (h4a v x hv hvx))

/--
Teorema 3 de F6b (`C9`, examen sorpresa condicional `E → S_cond_B` para `F3-BS`, `∀ N ≥ 1`):
en todo `ModeloPlaus W N`, creer el anuncio condicional `B_0(E → S_cond_B)` obliga a creer que
no habrá examen (`∀ v, R_B 0 w0 v → ¬ E_exacto v`); además, bajo la restricción estándar de a
lo sumo un examen por mundo (`hAtMost`), impide que `E_exacto` y `AnuncioCond` valgan a la vez
en `w0`.
-/
theorem F3BS_C9_condicional_colapso {W : Type} {N : Nat} (M : ModeloPlaus W N)
    (hN : 0 < N) (w0 : W)
    (hAtMost : ∀ (w : W) (i j : Fin N), M.E i w → M.E j w → i = j)
    (hKA : K_AnuncioCond M.aModeloB hN w0) :
    (∀ v : W, M.R_B ⟨0, hN⟩ w0 v → ¬ M.aModeloB.E_exacto v) ∧
    ¬ (M.aModeloB.E_exacto w0 ∧ AnuncioCond M.aModeloB w0) := by
  have hElim : ∀ (k : Nat) (v : W), M.R_B ⟨0, hN⟩ w0 v →
      ∀ d : Fin N, N - k ≤ d.val → M.aModeloB.E_exacto v → ¬ M.E d v := by
    intro k
    induction k with
    | zero =>
      intro _ _ d hd _ _
      have := d.isLt
      omega
    | succ k ih =>
      intro v hv d hd hEv hEdv
      have hnotK := hKA v hv hEv d hEdv
      have ⟨u, hRdu, hEu, hnotEu⟩ :
          ∃ u : W, M.R_B d v u ∧ M.aModeloB.E_exacto u ∧ ¬ M.E d u := by
        apply Classical.byContradiction
        intro hne
        apply hnotK
        intro u hr hEu
        apply Classical.byContradiction
        intro hnE
        exact hne ⟨u, hr, hEu, hnE⟩
      have hprev_v : ∀ j : Fin N, j.val < d.val → ¬ M.E j v := by
        intro j hj hej
        have heq := hEv.2 j d hej hEdv
        have := congrArg Fin.val heq
        omega
      have hprev_u : ∀ j : Fin N, j.val < d.val → ¬ M.E j u :=
        fun j hj hej => hprev_v j hj ((hRdu.1 j hj).mpr hej)
      have hrank_uv : M.rank u ≤ M.rank v := hRdu.2 v (fun _ _ => Iff.rfl)
      have hR0u : M.R_B ⟨0, hN⟩ w0 u := by
        refine ⟨fun _ hj => False.elim (Nat.not_lt_zero _ hj), fun x hKx => ?_⟩
        exact Nat.le_trans hrank_uv (hv.2 x hKx)
      have ⟨d', hd'⟩ := hEu.1
      by_cases hlt : d'.val < d.val
      · exact hprev_u d' hlt hd'
      · by_cases heq : d'.val = d.val
        · exact hnotEu (Fin.ext heq ▸ hd')
        · exact ih u hR0u d' (by omega) hEu hd'
  have hNoEx : ∀ v : W, M.R_B ⟨0, hN⟩ w0 v → ¬ M.aModeloB.E_exacto v := by
    intro v hv hEv
    have ⟨d, hd⟩ := hEv.1
    exact hElim N v hv d (by omega) hEv hd
  refine ⟨hNoEx, ?_⟩
  intro ⟨hEw0, hAn0⟩
  have ⟨v0, hv0⟩ := F3KB_D_global_auto M ⟨0, hN⟩ w0
  have hNone_v0 : ∀ j : Fin N, ¬ M.E j v0 := by
    intro j hEj
    exact hNoEx v0 hv0 ⟨⟨j, hEj⟩, hAtMost v0⟩
  have ⟨d, hEdw0⟩ := hEw0.1
  have hprev_w0 : ∀ j : Fin N, j.val < d.val → ¬ M.E j w0 := by
    intro j hj hej
    have heq := hEw0.2 j d hej hEdw0
    have := congrArg Fin.val heq
    omega
  have hRK_v0 : M.R_K d w0 v0 := by
    intro j hj
    exact ⟨fun hej => False.elim (hprev_w0 j hj hej), fun hej => False.elim (hNone_v0 j hej)⟩
  have hnotK0 := hAn0 hEw0 d hEdw0
  have ⟨u, hRdu, hEu, _⟩ :
      ∃ u : W, M.R_B d w0 u ∧ M.aModeloB.E_exacto u ∧ ¬ M.E d u := by
    apply Classical.byContradiction
    intro hne
    apply hnotK0
    intro u hr hEu
    apply Classical.byContradiction
    intro hnE
    exact hne ⟨u, hr, hEu, hnE⟩
  have hrank_uv0 : M.rank u ≤ M.rank v0 := hRdu.2 v0 hRK_v0
  have hR0u : M.R_B ⟨0, hN⟩ w0 u := by
    refine ⟨fun _ hj => False.elim (Nat.not_lt_zero _ hj), fun x hKx => ?_⟩
    exact Nat.le_trans hrank_uv0 (hv0.2 x hKx)
  exact hNoEx u hR0u hEu

end SurpriseExam.FidelidadF6b
