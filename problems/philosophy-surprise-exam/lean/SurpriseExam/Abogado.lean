import SurpriseExam.Nucleo
import SurpriseExam.Familia2
import SurpriseExam.Familia3
import SurpriseExam.Familia4PAL
import SurpriseExam.Familia1
import SurpriseExam.F6KR
import SurpriseExam.Familia6DZ
import SurpriseExam.Familia5KK
import SurpriseExam.Familia4TOP
import SurpriseExam.Familia7RAM
import SurpriseExam.Bateria

/-!
# F6 — `Abogado.lean`: versiones reforzadas (`+`) e imposibilidades (Abogado del diablo)

Formalización en Lean 4 (sin Mathlib, sin tácticas de decisión nativa y sin axiomas extra)
conforme a las definiciones congeladas previamente a los veredictos en
`resultados/definiciones_f6.md` (commit `784a06c5`).

## Nota de atribución e independencia (`2026-12-22`)

Las piezas **`F3-KB+`** (actitud mixta declarada desde el inicio) y **`F2-Q+`** (`K_0 E` sin
`K_0 S` en dos clases aisladas, junto con el intercambio `C3 ↔ C6` en `N = 1`) fueron
propuestas por la sesión coordinadora (**Claude**) y aprobadas por Luis. Su auditoría por
Claude no es independiente en esas piezas y debe declararse en el paper.
-/

namespace SurpriseExam.Abogado

open SurpriseExam.Nucleo
open SurpriseExam.Familia2
open SurpriseExam.Familia3
open SurpriseExam.Familia4PAL
open SurpriseExam.Familia1
open SurpriseExam.F6KR
open SurpriseExam.Familia6DZ
open SurpriseExam.Familia5KK
open SurpriseExam.Familia4TOP
open SurpriseExam.Familia7RAM
open SurpriseExam.Bateria

/-! ## Auxiliares privados (para no modificar archivos de fases anteriores) -/

private theorem max_in_list_on_chain_ab {Θ : BethModel}
    (hanti : ∀ x y, Θ.le x y → Θ.le y x → x = y)
    (C : Θ.Node → Bool) (xs : List Θ.Node) (a : Θ.Node)
    (ha : C a = true) :
    ∃ l, C l = true ∧ Θ.le a l ∧ ∀ w ∈ xs, C w = true → Θ.le l w → w = l := by
  induction xs generalizing a with
  | nil => exact ⟨a, ha, Θ.le_refl a, fun _ h => nomatch h⟩
  | cons z zs ih =>
    rcases ih a ha with ⟨l1, hl1, hal1, hmax1⟩
    by_cases hz : C z = true ∧ Θ.le l1 z
    · refine ⟨z, hz.1, Θ.le_trans hal1 hz.2, ?_⟩
      intro w hw hCw hzw
      rcases List.mem_cons.mp hw with rfl | hmem
      · rfl
      · have h1 : w = l1 := hmax1 w hmem hCw (Θ.le_trans hz.2 hzw)
        rw [h1] at hzw ⊢
        exact hanti l1 z hz.2 hzw
    · refine ⟨l1, hl1, hal1, ?_⟩
      intro w hw hCw hlw
      rcases List.mem_cons.mp hw with rfl | hmem
      · exact False.elim (hz ⟨hCw, hlw⟩)
      · exact hmax1 w hmem hCw hlw

private theorem maxChain_has_leaf_ab {Θ : BethModel} (hfin : esPosetFinito Θ)
    {α : Θ.Node} {C : Θ.Node → Bool} (hC : isMaxChainOn (fun _ => True) α C) :
    ∃ l, C l = true ∧ Θ.le α l ∧ esHoja Θ l := by
  rcases hfin with ⟨hanti, nodes, hmem⟩
  rcases max_in_list_on_chain_ab hanti C nodes α hC.1 with ⟨l, hCl, hαl, hmax⟩
  refine ⟨l, hCl, hαl, ?_⟩
  intro y hly
  have hCy : C y = true := hC.2.2 y trivial fun x hCx => by
    rcases hC.2.1.2 x l hCx hCl with hxl | hlx
    · exact Or.inl (Θ.le_trans hxl hly)
    · have hx_eq : x = l := hmax x (hmem x) hCx hlx
      subst hx_eq; exact Or.inl hly
  exact hmax y (hmem y) hCy hly

private theorem evalHM_eq_evalK_ab (φ : Formula) (v : Nat → Bool) :
    evalHM φ v ↔ evalK (fun _ _ _ => True) (fun n u => u n = true) φ v := by
  induction φ generalizing v with
  | bot => exact Iff.rfl
  | atom _ => exact Iff.rfl
  | imp a b iha ihb =>
    simp only [evalHM, evalK, iha, ihb]
  | box _ a iha =>
    simp only [evalHM, evalK]
    exact ⟨fun h v' _ => (iha v').mp (h v'), fun h v' => (iha v').mpr (h v' trivial)⟩

/-! ## 1. Paso 1 — `F3-KB+` (`[Claude]`, `INDIRECTA — reconstrucción propia`) -/

/--
**`F3-KB+` (`[Claude]`, `INDIRECTA — reconstrucción propia`, vía Marcoci 2010 pp. 13–15, 18):**
actitud mixta declarada desde el inicio: `K` (`S5`) para hechos y sorpresa `S_K`, y `B` (`KD45`)
para recibir el anuncio `B_0(E ∧ S_K)`.
Además documenta el **coste exploratorio fuera de la batería** (no añadido como prueba nueva):
en la víspera del último día `B_{N−1}` ya cree `E_{N−1}`, y si la sorpresa se midiera con `B`
en lugar de `K`, cualquier `ModeloPlaus` colapsa (`F3KB_colapso_RM_doxastico`).
-/
theorem Abogado_F3KBplus_exploratorio_cree_ultimo (N : Nat) (hN : 0 < N) :
    let M := m_F3KB_dos_niveles N
    (M.aModeloK.T_global ∧ M.aModeloK.D_global ∧ Sym_global M.aModeloK ∧
      M.aModeloK.KK_global ∧ M.aModeloK.Obs_global ∧ M.aModeloK.Ret_global) ∧
    (M.aModeloB.D_global ∧ M.aModeloB.KK_global ∧
      M.aModeloB.Obs_global ∧ M.aModeloB.Ret_global) ∧
    (∀ d : Fin N,
      let wd : Fin (N + 1) := ⟨d.val, by omega⟩
      let wnone : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
      M.aModeloK.E_exacto wd ∧ M.aModeloK.S wd ∧
      M.aModeloB.K ⟨0, hN⟩ M.aModeloK.Anuncio wd ∧
      M.R_B ⟨0, hN⟩ wd wd ∧ ¬ M.R_B ⟨0, hN⟩ wd wnone) ∧
    M.aModeloB.K ⟨N - 1, by omega⟩ (M.aModeloK.E ⟨N - 1, by omega⟩) ⟨N - 1, by omega⟩ ∧
    (∀ {W : Type} (M' : ModeloPlaus W N) (w0 : W), ¬ M'.aModeloB.K_Anuncio hN w0) := by
  intro M
  have hK := F3KB_K_es_S5_Obs_Ret M
  have hB := F3KB_B_es_K45_Obs_RM M
  have hmod := F3KB_modelo_dos_niveles N hN
  have hret := (Bateria_F3KB_C10a_retencion_y_derrota).1 N hN
  refine ⟨hK, ⟨hmod.1, hB.1, hB.2.2.1, hret.2.1⟩, ?_, hret.2.2, ?_⟩
  · intro d wd wnone
    have hd := hmod.2.1 d
    have hred := Bateria_F3KB_C3_reduce_doxastico N hN d
    exact ⟨hd.1, hd.2.1, hd.2.2.1, hred.1, hred.2.2⟩
  · intro W M' w0
    exact F3KB_colapso_RM_doxastico M' hN w0

/-! ## 2. Paso 2 — `F2-Q+` (`[Claude]`, `reconstrucción propia`) e intercambio `C3 ↔ C6` -/

/--
**Teorema general de intercambio en `N = 1` (`[Claude]`):**
en todo modelo `Modelo W 1` con factividad local `T_w0_t0`, saber que habrá examen
(`K_0 E_exacto`) implica saber que ocurrirá el día `0` (`K_0 E_0`) e impide la sorpresa (`¬S w0`).
-/
theorem Abogado_intercambio_N1_KE_impide_S {W : Type} (M : Modelo W 1) (w0 : W)
    (hT : M.T_w0_t0 (by decide) w0)
    (hKE : K_E M (by decide) w0) :
    M.K ⟨0, by decide⟩ (M.E ⟨0, by decide⟩) w0 ∧ ¬ M.S w0 := by
  refine ⟨?_, ?_⟩
  · intro v hv
    rcases (hKE v hv).1 with ⟨d, hd⟩
    have hd0 : d = ⟨0, by decide⟩ := Fin.ext (by have := d.isLt; omega)
    exact hd0 ▸ hd
  · exact F2Q_coste_KE_n1 M w0 (hKE w0 hT) hKE

/--
Testigo parametrizado **`m_F2Q_plus N`** (`[Claude]`, `reconstrucción propia` sobre
Quine 1953 p. 66 `[INDIRECTA]` y Williams 2007 §§II, VIII, X `[DIRECTA]`):
los días `< N` y el mundo `wnone = N` permanecen en dos clases de equivalencia aisladas
para todo `t : Fin N`, preservando `S5`, `Obs_global` y `Ret_global`.
-/
def m_F2Q_plus (N : Nat) : Modelo (Fin (N + 1)) N where
  E d w := w.val = d.val
  R t w v :=
    if t.val = 0 then
      (w.val < N ∧ v.val < N) ∨ (w.val = N ∧ v.val = N)
    else
      (w.val < t.val ∧ v = w) ∨
      (t.val ≤ w.val ∧ t.val ≤ v.val ∧ ((w.val < N ∧ v.val < N) ∨ (w.val = N ∧ v.val = N)))

/--
**`F2-Q+` (`∀ N ≥ 2`):** en `m_F2Q_plus N` se cumplen `S5 + Obs + Ret` globales, `K_0 E_exacto`,
reducción estricta `C3` excluyendo `wnone`, `¬K_0 S` (`C5`), y `E_exacto ∧ S ∧ AnuncioCond` en
todo día `d < N − 1` (`C1, C2, C9`); el último día pierde la sorpresa (`¬S (N − 1)`).
-/
theorem Abogado_F2Qplus_modelo_N_ge_2 (N : Nat) (hN2 : 2 ≤ N) :
    let hN : 0 < N := by omega
    let M := m_F2Q_plus N
    let wnone : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
    (M.T_global ∧ M.D_global ∧ Sym_global M ∧ M.KK_global ∧ M.Obs_global ∧ M.Ret_global) ∧
    (∀ d : Fin N,
      let wd : Fin (N + 1) := ⟨d.val, by omega⟩
      K_E M hN wd ∧ ¬ M.K ⟨0, hN⟩ M.S wd ∧
      M.R ⟨0, hN⟩ wd wd ∧ ¬ M.R ⟨0, hN⟩ wd wnone) ∧
    (∀ d : Fin N, d.val < N - 1 →
      let wd : Fin (N + 1) := ⟨d.val, by omega⟩
      M.E_exacto wd ∧ M.S wd ∧ AnuncioCond M wd) ∧
    ¬ M.S ⟨N - 1, by omega⟩ := by
  intro hN M wnone
  have hT : M.T_global := by
    intro t w
    dsimp [M, m_F2Q_plus]
    by_cases ht0 : t.val = 0
    · rw [if_pos ht0]
      have hw := w.isLt
      by_cases hlt : w.val < N
      · exact Or.inl ⟨hlt, hlt⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · rw [if_neg ht0]
      by_cases hwt : w.val < t.val
      · exact Or.inl ⟨hwt, rfl⟩
      · have hw := w.isLt
        by_cases hlt : w.val < N
        · exact Or.inr ⟨by omega, by omega, Or.inl ⟨hlt, hlt⟩⟩
        · exact Or.inr ⟨by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩
  have hD : M.D_global := fun t w => ⟨w, hT t w⟩
  have hSym : Sym_global M := by
    intro t w v hR
    dsimp [M, m_F2Q_plus] at hR ⊢
    by_cases ht0 : t.val = 0
    · rw [if_pos ht0] at hR ⊢
      rcases hR with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr ⟨h2, h1⟩
    · rw [if_neg ht0] at hR ⊢
      rcases hR with ⟨hwt, rfl⟩ | ⟨h1, h2, hcl⟩
      · exact Or.inl ⟨hwt, rfl⟩
      · refine Or.inr ⟨h2, h1, ?_⟩
        rcases hcl with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inl ⟨b, a⟩
        · exact Or.inr ⟨b, a⟩
  have hKK : M.KK_global := by
    intro t w u v h1 h2
    dsimp [M, m_F2Q_plus] at h1 h2 ⊢
    by_cases ht0 : t.val = 0
    · rw [if_pos ht0] at h1 h2 ⊢
      rcases h1 with ⟨hw, hu⟩ | ⟨hw, hu⟩ <;> rcases h2 with ⟨hu', hv⟩ | ⟨hu', hv⟩
      · exact Or.inl ⟨hw, hv⟩
      · omega
      · omega
      · exact Or.inr ⟨hw, hv⟩
    · rw [if_neg ht0] at h1 h2 ⊢
      rcases h1 with ⟨hwt, rfl⟩ | ⟨hw, hu, hcl1⟩
      · exact h2
      · rcases h2 with ⟨hut, _⟩ | ⟨_, hv, hcl2⟩
        · omega
        · refine Or.inr ⟨hw, hv, ?_⟩
          rcases hcl1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hcl2 with ⟨hc, hd⟩ | ⟨hc, hd⟩
          · exact Or.inl ⟨ha, hd⟩
          · omega
          · omega
          · exact Or.inr ⟨ha, hd⟩
  have hObs : M.Obs_global := by
    intro t w hprev v hR j hj hej
    dsimp [M, m_F2Q_plus] at hR
    by_cases ht0 : t.val = 0
    · omega
    · rw [if_neg ht0] at hR
      rcases hR with ⟨_, rfl⟩ | ⟨_, hv, _⟩
      · exact hprev j hj hej
      · change v.val = j.val at hej
        omega
  have hRet : M.Ret_global := by
    intro r t hrt w v hR
    dsimp [M, m_F2Q_plus] at hR
    by_cases ht0 : t.val = 0
    · omega
    · rw [if_neg ht0] at hR
      rcases hR with ⟨_, rfl⟩ | ⟨hw, hv, hcl⟩
      · exact hT r v
      · dsimp [M, m_F2Q_plus]
        by_cases hr0 : r.val = 0
        · rw [if_pos hr0]; exact hcl
        · rw [if_neg hr0]; exact Or.inr ⟨by omega, by omega, hcl⟩
  have hEx_of_lt : ∀ v : Fin (N + 1), v.val < N → M.E_exacto v := fun v hv =>
    ⟨⟨⟨v.val, hv⟩, rfl⟩, fun _ _ h1 h2 => Fin.ext (h1.symm.trans h2)⟩
  have hKE_of_d : ∀ d : Fin N, K_E M hN ⟨d.val, by omega⟩ := by
    intro d v hv
    dsimp [M, m_F2Q_plus] at hv
    rcases hv with ⟨_, hvN⟩ | ⟨hdN, _⟩
    · exact hEx_of_lt v hvN
    · have := d.isLt; omega
  have hnotS_last : ¬ M.S ⟨N - 1, by omega⟩ := by
    exact F2Q_coste_KE_ultimo_dia M hN ⟨N - 1, by omega⟩
      (hEx_of_lt ⟨N - 1, by omega⟩ (show N - 1 < N by omega))
      (hKE_of_d ⟨N - 1, by omega⟩) hObs hRet rfl
  refine ⟨⟨hT, hD, hSym, hKK, hObs, hRet⟩, ?_, ?_, hnotS_last⟩
  · intro d wd
    have hdlt : d.val < N := d.isLt
    refine ⟨hKE_of_d d, ?_, ?_, ?_⟩
    · intro hKS
      let wlast : Fin (N + 1) := ⟨N - 1, by omega⟩
      have hR0 : M.R ⟨0, hN⟩ wd wlast := by
        dsimp [M, m_F2Q_plus, wd, wlast]
        exact Or.inl ⟨hdlt, by omega⟩
      exact hnotS_last (hKS wlast hR0)
    · exact hT ⟨0, hN⟩ wd
    · intro hR
      dsimp [M, m_F2Q_plus, wd, wnone] at hR
      rcases hR with ⟨_, hbad⟩ | ⟨hbad, _⟩ <;> omega
  · intro d hd wd
    let wlast : Fin (N + 1) := ⟨N - 1, by omega⟩
    have hRd_last : ∀ d' : Fin N, M.E d' wd → M.R d' wd wlast := by
      intro d' hd'
      have hd'eq : d'.val = d.val := hd'.symm
      dsimp [M, m_F2Q_plus, wd, wlast]
      by_cases h0 : d'.val = 0
      · rw [if_pos h0]; exact Or.inl ⟨by omega, by omega⟩
      · rw [if_neg h0]; exact Or.inr ⟨by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
    have hS : M.S wd := by
      intro d' hd' hK
      have hd'eq : d'.val = d.val := hd'.symm
      have hbad : N - 1 = d'.val := hK wlast (hRd_last d' hd')
      omega
    have hScond : S_cond M wd := by
      intro d' hd' hK
      have hd'eq : d'.val = d.val := hd'.symm
      have hbad : N - 1 = d'.val :=
        hK wlast (hRd_last d' hd') (hEx_of_lt wlast (show N - 1 < N by omega))
      omega
    exact ⟨hEx_of_lt wd (show d.val < N by omega), hS, fun _ => hScond⟩

/-- Testigo `C8` para `F2-Q+` en `Fin 3`: `{0, 1}` clase `Ra`, `{2}` aislada, `Rb` identidad. -/
def m_F2Qplus_C8 : Modelo2A (Fin 3) where
  P1 w := w = 0
  P2 w := w = 1
  Ra w v := (w = 2 ↔ v = 2)
  Rb w v := w = v

/-- **`F2-Q+` en `C8`:** `S5` para `a` y `b`, `K_a(P1 ∨ P2)`, `K_b(P1 ∨ P2)`, `AnuncioChow`, `¬K_a AnuncioChow` y `C3` estricta. -/
theorem Abogado_F2Qplus_C8_modelo :
    let M := m_F2Qplus_C8
    (∀ w, M.Ra w w) ∧ (∀ w v, M.Ra w v → M.Ra v w) ∧ (∀ w u v, M.Ra w u → M.Ra u v → M.Ra w v) ∧
    (∀ w, M.Rb w w) ∧ (∀ w v, M.Rb w v → M.Rb v w) ∧ (∀ w u v, M.Rb w u → M.Rb u v → M.Rb w v) ∧
    M.Ka (fun v => M.P1 v ∨ M.P2 v) 0 ∧
    M.Kb (fun v => M.P1 v ∨ M.P2 v) 0 ∧
    M.AnuncioChow 0 ∧
    ¬ M.Ka M.AnuncioChow 0 ∧
    (M.Ra 0 0 ∧ ¬ M.Ra 0 2) := by
  intro M
  refine ⟨fun _ => Iff.rfl, fun _ _ h => h.symm, fun _ _ _ h1 h2 => h1.trans h2,
          fun _ => rfl, fun _ _ h => h.symm, fun _ _ _ h1 h2 => h1.trans h2,
          ?_, ?_, ?_, ?_, ⟨Iff.rfl, fun h => by have := h.mpr rfl; cases this⟩⟩
  · intro v hv
    match v with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr rfl
    | 2 => cases (hv.mpr rfl)
  · intro v hv; subst hv; exact Or.inl rfl
  · refine ⟨Or.inl rfl, ?_, ?_, ?_⟩
    · intro _ hKa
      have hbad : (1 : Fin 3) = 0 := hKa 1 (by simp [M, m_F2Qplus_C8])
      cases hbad
    · intro h1; cases h1
    · intro h1; cases h1
  · intro hKa
    have hAn1 : M.AnuncioChow 1 := hKa 1 (by simp [M, m_F2Qplus_C8])
    exact hAn1.2.2.1 rfl (fun v hv => by subst hv; rfl)

/-! ## 3. Paso 3 — Demás versiones reforzadas (`+`) e imposibilidades -/

/--
Testigo parametrizado **`m_S5_DZ_plus N`** (`reconstrucción propia` sobre Dietzfelbinger
2026 §§4.3 y 6, análogo modal de `A_d` en Thm. 4.1(d)): días `< N` en una clase y `none` aislado.
-/
def m_S5_DZ_plus (N : Nat) : ModeloS5DZ (Run N) N where
  R w v := (w.val < N ∧ v.val < N) ∨ (w.val = N ∧ v.val = N)
  refl w := by
    have := w.isLt
    by_cases h : w.val < N
    · exact Or.inl ⟨h, h⟩
    · exact Or.inr ⟨by omega, by omega⟩
  symm _ _ h := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨h2, h1⟩
  trans _ _ _ h1 h2 := by
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h2 with ⟨c, d⟩ | ⟨c, d⟩
    · exact Or.inl ⟨a, d⟩
    · omega
    · omega
    · exact Or.inr ⟨a, d⟩
  run r := r

/--
**`F6-DZ+` (`∀ N ≥ 2`):** `◇σ ∧ □isDay` en `m_S5_DZ_plus N` satisface `□E`, reducción
estricta `C3` excluyendo `none_run N`, `◇σ ↔ □◇σ`, `C2` en `d < N − 1` y `C9` condicional.
-/
theorem Abogado_F6DZplus_modelo_N_ge_2 (N : Nat) (hN2 : 2 ≤ N) :
    let M := m_S5_DZ_plus N
    let sigma_cond : Run N → Prop := fun r => isDay (M.run r) → sigma_S5 M r
    (∀ d : Fin N,
      let wd : Run N := ⟨d.val, by omega⟩
      Box M (fun v => isDay (M.run v)) wd ∧
      M.R wd wd ∧ ¬ M.R wd (none_run N) ∧
      Dia M (sigma_S5 M) wd ∧ Box M (Dia M (sigma_S5 M)) wd ∧
      Dia M sigma_cond wd) ∧
    (∀ d : Fin N, d.val < N - 1 → sigma_S5 M ⟨d.val, by omega⟩) := by
  intro M sigma_cond
  have hsig_lt : ∀ d : Fin N, d.val < N - 1 → sigma_S5 M ⟨d.val, by omega⟩ := by
    intro d hd
    refine ⟨d.isLt, fun hB => ?_⟩
    have hbad := hB ⟨N - 1, by omega⟩ (Or.inl ⟨d.isLt, show N - 1 < N by omega⟩)
    change N - 1 ≤ d.val at hbad
    omega
  refine ⟨?_, hsig_lt⟩
  intro d wd
  have h0lt : (0 : Nat) < N - 1 := by omega
  have h0N : (0 : Nat) < N := by omega
  have hdia : Dia M (sigma_S5 M) wd :=
    ⟨⟨0, by omega⟩, Or.inl ⟨d.isLt, h0N⟩, hsig_lt ⟨0, by omega⟩ h0lt⟩
  have hcond : Dia M sigma_cond wd :=
    ⟨⟨0, by omega⟩, Or.inl ⟨d.isLt, h0N⟩, fun _ => hsig_lt ⟨0, by omega⟩ h0lt⟩
  refine ⟨?_, M.refl wd, ?_, hdia, (F6DZ_S5_Dia_iff_BoxDia M _ wd).mp hdia, hcond⟩
  · intro v hv
    rcases hv with ⟨_, hvN⟩ | ⟨hdN, _⟩
    · exact hvN
    · change d.val = N at hdN; have := d.isLt; omega
  · intro hR
    rcases hR with ⟨_, hbad⟩ | ⟨hbad, _⟩
    · change N < N at hbad; omega
    · change d.val = N at hbad; have := d.isLt; omega

/--
**Mismo intercambio `C3 ↔ C6` en `F6-DZ+` (`N = 1`):**
en todo modelo `ModeloS5DZ W 1`, saber `□isDay` impide `◇σ`.
-/
theorem Abogado_F6DZplus_N1_imposible {W : Type} (M : ModeloS5DZ W 1) (w0 : W)
    (hBoxE : Box M (fun v => isDay (M.run v)) w0) :
    ¬ Dia M (sigma_S5 M) w0 := by
  intro ⟨v, hw0v, _, hnotBox⟩
  apply hnotBox
  intro u hvu
  have hDayU : (M.run u).val < 1 := hBoxE u (M.trans w0 v u hw0v hvu)
  omega

/--
**`F7-RAM+` (`reconstrucción propia` sobre Ramezanian 2013 §3):**
en todo modelo Beth–Kripke reflexivo cuyo poset de Beth en `s` sea finito (`esPosetFinito`),
valen la fórmula objeto `φ ∨ ¬φ` (para **toda** `φ : FormCEPAL`, incluidas `.know`, `.boxA`
y `.diaA`), la factividad `T` y el cierre deductivo `K`.
(Nota: la bivalencia semántica en la raíz sigue fallando en `M_SEP3`.)
-/
theorem Abogado_F7RAMplus_C4_completa (M : BethKripkeModel) (s : M.World)
    (hfin : esPosetFinito (M.beth s)) (hrefl : M.rel s s)
    (φ ψ : FormCEPAL) :
    satM M s (.or φ (.neg φ)) ∧
    (satM M s (.know φ) → satM M s φ) ∧
    (satM M s (.know (.imp φ ψ)) → satM M s (.know φ) → satM M s (.know ψ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    rcases maxChain_has_leaf_ab hfin hC with ⟨l, hCl, hrl, hleaf⟩
    by_cases hf : forces M φ (todoVivo M) s l
    · exact ⟨l, hCl, hrl, Or.inl hf⟩
    · refine ⟨l, hCl, hrl, Or.inr ?_⟩
      intro β _ hlβ hfβ
      have heq : β = l := hleaf β hlβ
      subst heq
      exact hf hfβ
  · intro hK
    exact hK s hrefl trivial (M.beth s).root trivial
  · intro hKimp hKphi t hst htr β hβ
    exact hKimp t hst htr β hβ β trivial ((M.beth t).le_refl β) (hKphi t hst htr β hβ)

/--
**`F6-KR+` (`reconstrucción propia` sobre Kritchman y Raz 2010 pp. 4, 7–8 — CAMBIO DE VARA):**
conserva lógica clásica y factividad `T` en la **metateoría clásica** (`evalHM`), más el cierre
`K` interno de `Pr_TS` en `rGL`. Se declara explícitamente lo que se pierde: internamente
`GL + T ⊢ ⊥` (`Bateria_GL_con_T_inconsistente`) sigue intacto y `Con(T,S)` sigue siendo externa.
-/
theorem Abogado_F6KRplus_C4_metateoria :
    (∀ P : Prop, P ∨ ¬ P) ∧
    (∀ (φ : Formula) (v : Nat → Bool), evalHM (Pr φ) v → evalHM φ v) ∧
    (∀ {Γ : Formula → Prop} {Δ : List Formula} {S φ ψ : Formula},
      Prov Γ rGL Δ (Pr_TS S (φ.imp ψ)) →
      Prov Γ rGL Δ (Pr_TS S φ) →
      Prov Γ rGL Δ (Pr_TS S ψ)) ∧
    Prov (fun _ : Formula => False) { usarR1 := true, usarLob := true, usarT := true } [] .bot := by
  refine ⟨fun P => Classical.em P, fun _ v h => h v, ?_, Bateria_GL_con_T_inconsistente⟩
  intro Γ Δ S φ ψ h1 h2
  have hS_dist : Prov Γ rGL [] ((S.imp (φ.imp ψ)).imp ((S.imp φ).imp (S.imp ψ))) :=
    .impI (.impI (.impI
      (.impE (.impE (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                    (.hyp List.mem_cons_self))
             (.impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
                    (.hyp List.mem_cons_self)))))
  have hPr_dist : Prov Γ rGL Δ (Pr ((S.imp (φ.imp ψ)).imp ((S.imp φ).imp (S.imp ψ)))) :=
    .r1 rfl hS_dist
  exact .impE (.impE (.kPr rfl) (.impE (.impE (.kPr rfl) hPr_dist) h1)) h2

/--
**`F4-PAL+` (prueba de imposibilidad en Lean para todo `N`):**
ningún subconjunto no vacío `A : Fin N → Prop` puede satisfacer el anuncio persistente
*"seguirá siendo sorpresa después de decirlo"* (`∀ w, A w → SURPRISE_PAL A w`).
-/
theorem Abogado_F4PALplus_imposible_Ndias (N : Nat) (A : Fin N → Prop)
    (hself : ∀ w : Fin N, A w → SURPRISE_PAL A w) :
    ∀ w : Fin N, ¬ A w := by
  have hdesc : ∀ k : Nat, ∀ w : Fin N, N - k ≤ w.val → ¬ A w := by
    intro k
    induction k with
    | zero =>
      intro w hw
      have := w.isLt
      omega
    | succ k ih =>
      intro w hw hAw
      have hS := hself w hAw
      rcases (F4PAL_equivalencia_reduccion A w).2.mp hS with ⟨v, hAv, hlt⟩
      exact ih v (by omega) hAv
  intro w
  exact hdesc N w (by omega)

/--
Testigo único **`m_chow_baraja_Kb`** para `F2-C+` (`reconstrucción propia` sobre Chow 1998 §3
pp. 8–9): baraja `L = D` (`P1 = {0}`, `P2 = {1}`), `Ra` universal, `Rb` identidad (`S5`).
-/
def m_chow_baraja_Kb : Modelo2A (Fin 2) where
  P1 w := w = 0
  P2 w := w = 1
  Ra _ _ := True
  Rb w v := w = v

/--
**`F2-C+` (`reconstrucción propia`, solo `K_b` sin `K_a`):**
en el único testigo `m_chow_baraja_Kb` (`S5`, baraja `L = D`) valen `AnuncioChow`, `K_b(AnuncioChow)`,
`C3` estricta para `b`, `AnuncioChowCond` y `K_b(AnuncioChowCond)`, mientras cae `K_a(AnuncioChow)`.
-/
theorem Abogado_F2Cplus_solo_Kb :
    let M := m_chow_baraja_Kb
    (∀ w, M.Ra w w) ∧ (∀ w v, M.Ra w v → M.Ra v w) ∧ (∀ w u v, M.Ra w u → M.Ra u v → M.Ra w v) ∧
    (∀ w, M.Rb w w) ∧ (∀ w v, M.Rb w v → M.Rb v w) ∧ (∀ w u v, M.Rb w u → M.Rb u v → M.Rb w v) ∧
    (∀ w : Fin 2, M.P1 w ∨ M.P2 w) ∧
    M.AnuncioChow 0 ∧ M.Kb M.AnuncioChow 0 ∧ ¬ M.Ka M.AnuncioChow 0 ∧
    (M.Rb 0 0 ∧ ¬ M.Rb 0 1) ∧
    AnuncioChowCond M 0 ∧ M.Kb (AnuncioChowCond M) 0 := by
  intro M
  have hAn0 : M.AnuncioChow 0 := by
    refine ⟨Or.inl rfl, ?_, ?_, ?_⟩
    · intro _ hKa
      have hbad : (1 : Fin 2) = 0 := hKa 1 trivial
      cases hbad
    · intro h; cases h
    · intro h; cases h
  have hCond0 : AnuncioChowCond M 0 := by
    intro _
    refine ⟨?_, fun h => by cases h⟩
    intro _ hKa
    have hbad : (1 : Fin 2) = 0 := hKa 1 trivial (Or.inr rfl)
    cases hbad
  refine ⟨fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial,
          fun _ => rfl, fun _ _ h => h.symm, fun _ _ _ h1 h2 => h1.trans h2,
          ?_, hAn0, ?_, ?_, ⟨rfl, fun h => by cases h⟩, hCond0, ?_⟩
  · intro w
    match w with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr rfl
  · intro v hv; subst hv; exact hAn0
  · intro hKa
    have hAn1 : M.AnuncioChow 1 := hKa 1 trivial
    exact hAn1.2.2.1 rfl (fun v hv => by subst hv; rfl)
  · intro v hv; subst hv; exact hCond0

/--
**`F1-HM+` (`DIRECTA`, Halpern y Moses 1986 pp. 292–293, fórmula `I3'`, `∀ N ≥ 1`):**
salvar `C6` (`N = 1`, vía `F1HM_I3_consistente_todos_dias 1`) tiene como coste que `I3'` no
elimina ninguna valoración que cumpla `I1'` (`C3` falla — tercera instancia del intercambio
`C3 ↔ C6`), falla `C5` en la víspera del último día, y conserva `C9`.
-/
theorem Abogado_F1HMplus_I3_C3_no_reduce (N : Nat) (hN : 0 < N) :
    (∀ v : Nat → Bool, evalHM (I1_HM N) v → evalHM ((I1_HM N).and (I3_HM N (I2_sem N))) v) ∧
    (∀ v : Nat → Bool, evalHM (Pr ((((I1_HM N).and (I3_HM N (I2_sem N))).and (no_antes_f (N - 1))).imp (E_f (N - 1)))) v) ∧
    evalHM ((I1_HM N).neg.and (I3_HM N (I2_sem N))) (fun _ => false) ∧
    (∀ d : Fin N,
      let vd : Nat → Bool := fun k => decide (k = d.val)
      evalHM ((I1_HM N).and (I3_HM N (I2_sem N))) vd ∧ evalHM (E_f d.val) vd) := by
  have hnotCon : ∀ v : Nat → Bool, ¬ evalHM (Con ((I1_HM N).and (I2_sem N))) v := by
    intro _ hC
    apply hC
    intro v' hI12
    rw [evalHM_eq_evalK_ab, evalK_and, I1_HM, evalK_E_unico, I2_sem, evalK_no_antes] at hI12
    rcases hI12.1.1 with ⟨j, hj, hvj⟩
    exact hI12.2 j hj hvj
  have hI3_all : ∀ v : Nat → Bool, evalHM (I3_HM N (I2_sem N)) v := fun v hC =>
    False.elim (hnotCon v hC)
  refine ⟨fun v hI1 => (evalHM_eq_evalK_ab _ v).mpr (evalK_and.mpr ⟨(evalHM_eq_evalK_ab _ v).mp hI1, (evalHM_eq_evalK_ab _ v).mp (hI3_all v)⟩), ?_, ?_, (F1HM_I3_consistente_todos_dias N hN).2⟩
  · intro _ v' hprem
    rw [evalHM_eq_evalK_ab, evalK_and, evalK_and] at hprem
    have hI1 := hprem.1.1
    have hna := hprem.2
    rw [I1_HM, evalK_E_unico] at hI1
    rw [evalK_no_antes] at hna
    rcases hI1.1 with ⟨j, hj, hvj⟩
    by_cases hlt : j < N - 1
    · exact False.elim (hna j hlt hvj)
    · have : j = N - 1 := by omega
      subst this
      exact hvj
  · rw [evalHM_eq_evalK_ab, evalK_and]
    refine ⟨?_, (evalHM_eq_evalK_ab _ _).mp (hI3_all (fun _ => false))⟩
    intro hI1
    rw [I1_HM, evalK_E_unico] at hI1
    rcases hI1.1 with ⟨_, _, hf⟩
    cases hf

end SurpriseExam.Abogado
