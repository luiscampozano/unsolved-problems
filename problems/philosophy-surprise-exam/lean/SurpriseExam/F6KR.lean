import SurpriseExam.Familia1

/-!
# F4b — `F6-KR`: Kritchman y Raz (2010) y el segundo teorema de incompletitud

Formalización en Lean 4 (sin Mathlib, sin tácticas de decisión nativa y sin axiomas extra),
sobre el marco sintáctico modular `SurpriseExam.Familia1`.

## Texto que formaliza (ver `textos/citas.md`)

- Kritchman, S. y Raz, R. (2010), *"The Surprise Examination Paradox and the Second
  Incompleteness Theorem"*, *Notices of the AMS* 57(11):1454–1458, `arXiv:1011.4974`
  (pp. 4–8: condiciones HBL p. 4, `S` inicial p. 6, `S` revisado y paso
  `Con(T, S) → m ≠ 5` pp. 7–8, nota 3 vínculo con `I5` de H&M 1986) `[DIRECTA]`.

## Nota de rigor para la auditoría independiente (Paso 5)

En nuestra formalización del enunciado revisado `S` (`diag_KR N S`), las premisas
`Pr_{T,S}(m ≥ N → m = N)` y `Pr_{T,S}(m ≥ N → m = j)` (para `j ≠ N`) implican
conjuntamente `Pr_{T,S}(m ≠ N)`, no directamente `Pr_{T,S}(⊥)`. Por ello:

- `F6KR_contramodelo_sin_hipotesis_extra` certifica en `GL` completo (`Fin 2`, `0 → 1`)
  que `Con(T, S) → m ≠ N` **no** se deriva solo de `diag_KR N S` + HBL + Löb.
- Por tanto, **la derivación necesita esta hipótesis adicional en nuestra formalización**:
  ya sea `¬Pr_{T,S}(m ≠ N)` (`F6KR_ultimo_dia_con_noPr_neq`) o bien
  `(m = N → Pr_{T,S}(m ≥ N))` junto con `Con(T, S)` (`F6KR_ultimo_dia_con_obs_y_Con`).
- Este punto queda marcado explícitamente para la auditoría independiente de Claude
  (ver §15.6 del diario, donde se cita textualmente `arXiv:1011.4974`, pp. 6–7).
- Corrección de atribución (`2026-12-21`): el contramodelo candidato `0 → 1` fue propuesto
  por la sesión coordinadora (Claude) y aprobado por Luis; su auditoría por Claude no es
  independiente en esta pieza y requiere revisión humana.
-/

namespace SurpriseExam.F6KR

open SurpriseExam.Familia1

/-- Demostrabilidad relativa en `T + S`: `Pr_{T,S}(φ) := Pr_T(S → φ)` (arXiv:1011.4974, p. 8). -/
def Pr_TS (S φ : Formula) : Formula := Pr (S.imp φ)

/-- Consistencia relativa `Con(T, S) := ¬Pr_{T,S}(⊥)` (arXiv:1011.4974, p. 7). -/
def Con_TS (S : Formula) : Formula := (Pr_TS S .bot).neg

/--
Lado derecho del anuncio revisado `S` de Kritchman y Raz (2010, pp. 7–8), para `N` días
indexados `0, …, N − 1` (donde `i = N − 1` corresponde al último día).
-/
def rhs_KR (N : Nat) (S : Formula) : Formula :=
  (E_unico_f N).and
    (conj_lista ((List.range N).map (fun i =>
      ((Pr_TS S ((no_antes_f i).imp (E_f i))).and
        (conj_lista (((List.range N).filter (· ≠ i)).map (fun j =>
          (Pr_TS S ((no_antes_f i).imp (E_f j))).neg)))).imp
        (E_f i).neg)))

/-- Equivalencia diagonal del anuncio revisado `S` (`S ↔ rhs_KR N S`). -/
def diag_KR (N : Nat) (S : Formula) : Formula := S.iff (rhs_KR N S)

/-- Auxiliar: `Pr_TS` satisface distribución (`K`) a partir de `rR1K`. -/
private theorem Pr_TS_imp {Γ : Formula → Prop} {Δ : List Formula} {S φ ψ : Formula}
    (h1 : Prov Γ rR1K Δ (Pr_TS S (φ.imp ψ)))
    (h2 : Prov Γ rR1K Δ (Pr_TS S φ)) :
    Prov Γ rR1K Δ (Pr_TS S ψ) := by
  have hS_dist : Prov Γ rR1K [] ((S.imp (φ.imp ψ)).imp ((S.imp φ).imp (S.imp ψ))) :=
    .impI (.impI (.impI
      (.impE (.impE (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                    (.hyp List.mem_cons_self))
             (.impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
                    (.hyp List.mem_cons_self)))))
  have hPr_dist : Prov Γ rR1K Δ (Pr ((S.imp (φ.imp ψ)).imp ((S.imp φ).imp (S.imp ψ)))) :=
    .r1 rfl hS_dist
  exact .impE (.impE (.kPr rfl) (.impE (.impE (.kPr rfl) hPr_dist) h1)) h2

/-- Auxiliar: `Pr_TS` introduce desde `S → φ` derivable (`R1`). -/
private theorem Pr_TS_r1 {Γ : Formula → Prop} {Δ : List Formula} {S φ : Formula}
    (h : Prov Γ rR1K [] (S.imp φ)) : Prov Γ rR1K Δ (Pr_TS S φ) :=
  .r1 rfl h

/-- Auxiliar: extrae `conj_lista` introductoria por inducción en lista. -/
private theorem conj_lista_intro_f {Γ : Formula → Prop} {R : Reglas} {Δ : List Formula}
    {xs : List Formula} (h : ∀ φ ∈ xs, Prov Γ R Δ φ) :
    Prov Γ R Δ (conj_lista xs) := by
  induction xs with
  | nil => exact .topI
  | cons a rest ih =>
    exact (h a List.mem_cons_self).andI (ih (fun φ hm => h φ (List.mem_cons_of_mem _ hm)))

/-- Valuación del contramodelo `0 → 1` (`m = N − 1` en `0`, `m = 0` en `1`). -/
def V_KR_gap (N : Nat) (k : Nat) (w : Fin 2) : Prop :=
  k = N + 10 ∨ (w = 0 ∧ k = N - 1) ∨ (w = 1 ∧ k = 0)

/--
**Contramodelo en `GL` completo (Paso 5; contramodelo candidato propuesto por la sesión
coordinadora (Claude) y aprobado por Luis, `2026-12-21`):** en el marco transitivo e
irreflexivo `0 → 1` (`Fin 2`), con `m = N − 1` en el mundo `0` y `m = 0` en el mundo `1`
(`∀ N ≥ 2`), se cumplen `diag_KR N S` en ambos mundos, `S`, `Con(T, S)` y `E_{N−1}` en `0`.
Por tanto, `Con(T, S) → ¬E_{N−1}` **no** es derivable en `GL` solo desde `diag_KR N S`.
La derivación necesita una hipótesis adicional en nuestra formalización.
-/
theorem F6KR_contramodelo_sin_hipotesis_extra (N : Nat) (hN2 : 2 ≤ N) :
    let S : Formula := .atom (N + 10)
    let V := V_KR_gap N
    (∀ w : Fin 2, evalK Rel_GL2 V (diag_KR N S) w) ∧
    evalK Rel_GL2 V S 0 ∧
    evalK Rel_GL2 V (Con_TS S) 0 ∧
    evalK Rel_GL2 V (E_f (N - 1)) 0 ∧
    ¬ Prov (fun φ => φ = diag_KR N S) rGL [] (S.imp ((Con_TS S).imp (E_f (N - 1)).neg)) := by
  intro S V
  have hS_all : ∀ w : Fin 2, evalK Rel_GL2 V S w := fun _ => Or.inl rfl
  have hE0 : evalK Rel_GL2 V (E_unico_f N) 0 := by
    rw [evalK_E_unico]
    refine ⟨⟨N - 1, by omega, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, ?_⟩
    intro d j hd hj hVd hVj
    rcases hVd with h1 | ⟨_, hd'⟩ | ⟨h01, _⟩
    · omega
    · rcases hVj with h2 | ⟨_, hj'⟩ | ⟨h01, _⟩
      · omega
      · omega
      · cases h01
    · cases h01
  have hE1 : evalK Rel_GL2 V (E_unico_f N) 1 := by
    rw [evalK_E_unico]
    refine ⟨⟨0, by omega, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, ?_⟩
    intro d j hd hj hVd hVj
    rcases hVd with h1 | ⟨h10, _⟩ | ⟨_, hd'⟩
    · omega
    · cases h10
    · rcases hVj with h2 | ⟨h10, _⟩ | ⟨_, hj'⟩
      · omega
      · cases h10
      · omega
  have hdiag : ∀ w : Fin 2, evalK Rel_GL2 V (diag_KR N S) w := by
    intro w
    rw [diag_KR, evalK_iff]
    refine ⟨fun _ => ?_, fun _ => hS_all w⟩
    rw [rhs_KR, evalK_and, evalK_conj_lista]
    match w with
    | ⟨0, _⟩ =>
      refine ⟨hE0, ?_⟩
      intro φ hm
      rcases List.mem_map.mp hm with ⟨i, hi_r, rfl⟩
      have hi : i < N := List.mem_range.mp hi_r
      intro hprem hEi
      have hival : i = N - 1 := by
        rcases hEi with h1 | ⟨_, h2⟩ | ⟨h01, _⟩
        · omega
        · exact h2
        · cases h01
      subst hival
      have hneg_list := (evalK_and.mp hprem).2
      rw [evalK_conj_lista] at hneg_list
      have hmem0 : (Pr_TS S ((no_antes_f (N - 1)).imp (E_f 0))).neg ∈
          (((List.range N).filter (· ≠ N - 1)).map (fun j =>
            (Pr_TS S ((no_antes_f (N - 1)).imp (E_f j))).neg)) :=
        List.mem_map.mpr ⟨0, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
          decide_eq_true (by omega)⟩, rfl⟩
      have hneg0 := hneg_list _ hmem0
      apply hneg0
      intro v ⟨_, hv1⟩ _ _
      subst hv1
      exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | ⟨1, _⟩ =>
      refine ⟨hE1, ?_⟩
      intro φ hm
      rcases List.mem_map.mp hm with ⟨i, hi_r, rfl⟩
      have hi : i < N := List.mem_range.mp hi_r
      intro hprem _
      let j : Nat := if i = 0 then 1 else 0
      have hj_lt : j < N := by dsimp [j]; split <;> omega
      have hj_ne : j ≠ i := by dsimp [j]; split <;> omega
      have hneg_list := (evalK_and.mp hprem).2
      rw [evalK_conj_lista] at hneg_list
      have hmemj : (Pr_TS S ((no_antes_f i).imp (E_f j))).neg ∈
          (((List.range N).filter (· ≠ i)).map (fun x =>
            (Pr_TS S ((no_antes_f i).imp (E_f x))).neg)) :=
        List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hj_lt,
          decide_eq_true hj_ne⟩, rfl⟩
      exact hneg_list _ hmemj (fun _ ⟨h10, _⟩ => nomatch h10)
  have hCon0 : evalK Rel_GL2 V (Con_TS S) 0 := by
    intro hPrBot
    exact hPrBot 1 ⟨rfl, rfl⟩ (hS_all 1)
  have hElast0 : evalK Rel_GL2 V (E_f (N - 1)) 0 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  refine ⟨hdiag, hS_all 0, hCon0, hElast0, ?_⟩
  intro hp
  have hbad := sound_GL Rel_GL2_trans Rel_GL2_wf
    (fun _ heq w => heq ▸ hdiag w) rfl rfl hp 0 (fun _ hm => nomatch hm)
  exact hbad (hS_all 0) hCon0 hElast0

/--
**Opción (ii), refuerzo 1 (`∀ N ≥ 1`, solo `R1 + K_Pr`):** si se añade la hipótesis
explícita `¬Pr_{T,S}(m ≠ N)` (que evita derivar `Pr_{T,S}(⊥)` a partir de `Pr_{T,S}(m ≠ N)`),
entonces `S` implica `m ≠ N`.
-/
theorem F6KR_ultimo_dia_con_noPr_neq (N : Nat) (hN : 0 < N) (S : Formula) :
    Prov (fun φ => φ = diag_KR N S) rR1K []
      (S.imp ((Pr_TS S (E_f (N - 1)).neg).neg.imp (E_f (N - 1)).neg)) := by
  let Γ : Formula → Prop := fun φ => φ = diag_KR N S
  have hDiag : ∀ Δ, Prov Γ rR1K Δ (diag_KR N S) := fun _ => .ax rfl
  let last := N - 1
  -- De S ∧ no_antes_f last se sigue E_last
  have hBase : Prov Γ rR1K [] (S.imp ((no_antes_f last).imp (E_f last))) := by
    apply Prov.impI; apply Prov.impI
    let Δb : List Formula := [no_antes_f last, S]
    have hE : Prov Γ rR1K Δb (E_unico_f N) := (Prov.impE (hDiag Δb).iffEL (Prov.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).andEL
    have hna : Prov Γ rR1K Δb (no_antes_f last) := Prov.hyp List.mem_cons_self
    have haux : ∀ m : Nat, m ≤ N → Prov Γ rR1K [no_antes_f last, S] ((disj_hasta m).imp (E_f last)) := by
      intro m
      induction m with
      | zero => intro _; exact .impI (.botE (Prov.hyp List.mem_cons_self))
      | succ m ih =>
        intro hm
        apply Prov.impI
        apply Prov.orE (Prov.hyp List.mem_cons_self)
        · exact .impE ((ih (by omega)).weaken (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) (Prov.hyp List.mem_cons_self)
        · by_cases hlt : m < last
          · exact .botE (Prov.impE (Prov.no_antes_mem hlt (hna.weaken (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))))
                               (Prov.hyp List.mem_cons_self))
          · have heq : m = last := by omega
            subst heq; exact .hyp List.mem_cons_self
    exact .impE (haux N (Nat.le_refl N)) hE.andEL
  have hPr_last : ∀ Δ, Prov Γ rR1K Δ (Pr_TS S ((no_antes_f last).imp (E_f last))) :=
    fun _ => Pr_TS_r1 hBase
  -- Para todo j ≠ last, Pr_TS S (no_antes_f last → E_j) → Pr_TS S (¬E_last)
  apply Prov.impI; apply Prov.impI
  let Δ0 : List Formula := [(Pr_TS S (E_f last).neg).neg, S]
  have hS : Prov Γ rR1K Δ0 S := Prov.hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  have hnPrNeq : Prov Γ rR1K Δ0 (Pr_TS S (E_f last).neg).neg := Prov.hyp List.mem_cons_self
  have hRhs := (Prov.impE (hDiag Δ0).iffEL hS).andER
  have hmem_last : (((Pr_TS S ((no_antes_f last).imp (E_f last))).and
      (conj_lista (((List.range N).filter (· ≠ last)).map (fun j =>
        (Pr_TS S ((no_antes_f last).imp (E_f j))).neg)))).imp (E_f last).neg) ∈
      (List.range N).map (fun i =>
        ((Pr_TS S ((no_antes_f i).imp (E_f i))).and
          (conj_lista (((List.range N).filter (· ≠ i)).map (fun j =>
            (Pr_TS S ((no_antes_f i).imp (E_f j))).neg)))).imp (E_f i).neg) :=
    List.mem_map.mpr ⟨last, List.mem_range.mpr (by omega), rfl⟩
  have himp_last := Prov.conj_lista_mem hmem_last hRhs
  apply Prov.impE himp_last
  refine (hPr_last _).andI ?_
  apply conj_lista_intro_f
  intro φ hφ
  rcases List.mem_map.mp hφ with ⟨j, hj_f, rfl⟩
  rcases List.mem_filter.mp hj_f with ⟨hj_r, hne_b⟩
  have hj : j < N := List.mem_range.mp hj_r
  have hne : j ≠ last := by intro heq; subst heq; simp at hne_b
  apply Prov.impI
  have hstep : Prov Γ rR1K [] (S.imp (((no_antes_f last).imp (E_f j)).imp (E_f last).neg)) := by
    apply Prov.impI; apply Prov.impI; apply Prov.impI
    let Δs : List Formula := [E_f last, (no_antes_f last).imp (E_f j), S]
    have hE : Prov Γ rR1K Δs (E_unico_f N) :=
      (Prov.impE (hDiag Δs).iffEL (Prov.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).andEL
    have hElast : Prov Γ rR1K Δs (E_f last) := Prov.hyp List.mem_cons_self
    have hna : Prov Γ rR1K Δs (no_antes_f last) := Prov.E_unico_no_antes (by omega) hE hElast
    have hEj : Prov Γ rR1K Δs (E_f j) := Prov.impE (Prov.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) hna
    have hnEj : Prov Γ rR1K Δs (E_f j).neg := Prov.E_unico_distinto (by omega) hj hne hE hElast
    exact .impE hnEj hEj
  have hPr_neq : Prov Γ rR1K (Pr_TS S ((no_antes_f last).imp (E_f j)) :: Δ0) (Pr_TS S (E_f last).neg) :=
    Pr_TS_imp (Pr_TS_r1 hstep) (Prov.hyp List.mem_cons_self)
  exact .impE (hnPrNeq.weaken (fun _ hx => List.mem_cons_of_mem _ hx)) hPr_neq

/--
**Opción (ii), refuerzo 2 (`∀ N ≥ 1`, solo `R1 + K_Pr`):** si se añade la hipótesis
explícita de observabilidad del último día `m = N → Pr_{T,S}(m ≥ N)`, entonces junto
con `Con(T, S)` sí se deduce `m ≠ N`.
-/
theorem F6KR_ultimo_dia_con_obs_y_Con (N : Nat) (hN : 0 < N) (S : Formula) :
    Prov (fun φ => φ = diag_KR N S) rR1K []
      (S.imp ((Con_TS S).imp (((E_f (N - 1)).imp (Pr_TS S (no_antes_f (N - 1)))).imp
        (E_f (N - 1)).neg))) := by
  let Γ : Formula → Prop := fun φ => φ = diag_KR N S
  have hDiag : ∀ Δ, Prov Γ rR1K Δ (diag_KR N S) := fun _ => .ax rfl
  let last := N - 1
  have hBase : Prov Γ rR1K [] (S.imp ((no_antes_f last).imp (E_f last))) := by
    apply Prov.impI; apply Prov.impI
    let Δb : List Formula := [no_antes_f last, S]
    have hE : Prov Γ rR1K Δb (E_unico_f N) :=
      (Prov.impE (hDiag Δb).iffEL (Prov.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).andEL
    have hna : Prov Γ rR1K Δb (no_antes_f last) := Prov.hyp List.mem_cons_self
    have haux : ∀ m : Nat, m ≤ N → Prov Γ rR1K [no_antes_f last, S] ((disj_hasta m).imp (E_f last)) := by
      intro m
      induction m with
      | zero => intro _; exact .impI (.botE (Prov.hyp List.mem_cons_self))
      | succ m ih =>
        intro hm
        apply Prov.impI
        apply Prov.orE (Prov.hyp List.mem_cons_self)
        · exact .impE ((ih (by omega)).weaken (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) (Prov.hyp List.mem_cons_self)
        · by_cases hlt : m < last
          · exact .botE (Prov.impE (Prov.no_antes_mem hlt (hna.weaken (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))))
                               (Prov.hyp List.mem_cons_self))
          · have heq : m = last := by omega
            subst heq; exact .hyp List.mem_cons_self
    exact .impE (haux N (Nat.le_refl N)) hE.andEL
  have hPr_last : ∀ Δ, Prov Γ rR1K Δ (Pr_TS S ((no_antes_f last).imp (E_f last))) :=
    fun _ => Pr_TS_r1 hBase
  apply Prov.impI; apply Prov.impI; apply Prov.impI; apply Prov.impI
  let Δ0 : List Formula := [E_f last, (E_f last).imp (Pr_TS S (no_antes_f last)), Con_TS S, S]
  have hElast : Prov Γ rR1K Δ0 (E_f last) := Prov.hyp List.mem_cons_self
  have hObs   : Prov Γ rR1K Δ0 ((E_f last).imp (Pr_TS S (no_antes_f last))) := Prov.hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  have hCon   : Prov Γ rR1K Δ0 (Con_TS S) := Prov.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hS     : Prov Γ rR1K Δ0 S := Prov.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hPr_na : Prov Γ rR1K Δ0 (Pr_TS S (no_antes_f last)) := Prov.impE hObs hElast
  have hPr_Elast : Prov Γ rR1K Δ0 (Pr_TS S (E_f last)) := Pr_TS_imp (hPr_last Δ0) hPr_na
  have hRhs := (Prov.impE (hDiag Δ0).iffEL hS).andER
  have hmem_last : (((Pr_TS S ((no_antes_f last).imp (E_f last))).and
      (conj_lista (((List.range N).filter (· ≠ last)).map (fun j =>
        (Pr_TS S ((no_antes_f last).imp (E_f j))).neg)))).imp (E_f last).neg) ∈
      (List.range N).map (fun i =>
        ((Pr_TS S ((no_antes_f i).imp (E_f i))).and
          (conj_lista (((List.range N).filter (· ≠ i)).map (fun j =>
            (Pr_TS S ((no_antes_f i).imp (E_f j))).neg)))).imp (E_f i).neg) :=
    List.mem_map.mpr ⟨last, List.mem_range.mpr (by omega), rfl⟩
  have himp_last := Prov.conj_lista_mem hmem_last hRhs
  have hnot_Elast : Prov Γ rR1K Δ0 (E_f last).neg := by
    apply Prov.impE himp_last
    refine (hPr_last _).andI ?_
    apply conj_lista_intro_f
    intro φ hφ
    rcases List.mem_map.mp hφ with ⟨j, hj_f, rfl⟩
    rcases List.mem_filter.mp hj_f with ⟨hj_r, hne_b⟩
    have hj : j < N := List.mem_range.mp hj_r
    have hne : j ≠ last := by intro heq; subst heq; simp at hne_b
    apply Prov.impI
    let Δj : List Formula := Pr_TS S ((no_antes_f last).imp (E_f j)) :: Δ0
    have hPr_Ej : Prov Γ rR1K Δj (Pr_TS S (E_f j)) :=
      Pr_TS_imp (Prov.hyp List.mem_cons_self) (hPr_na.weaken (fun _ hx => List.mem_cons_of_mem _ hx))
    have hstep_bot : Prov Γ rR1K [] (S.imp ((E_f last).imp ((E_f j).imp .bot))) := by
      apply Prov.impI; apply Prov.impI; apply Prov.impI
      let Δs : List Formula := [E_f j, E_f last, S]
      have hE : Prov Γ rR1K Δs (E_unico_f N) :=
        (Prov.impE (hDiag Δs).iffEL (Prov.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).andEL
      have hnEj := Prov.E_unico_distinto (by omega) hj hne hE (Prov.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
      exact .impE hnEj (Prov.hyp List.mem_cons_self)
    have hPr_bot : Prov Γ rR1K Δj (Pr_TS S .bot) :=
      Pr_TS_imp (Pr_TS_imp (Pr_TS_r1 hstep_bot) (hPr_Elast.weaken (fun _ hx => List.mem_cons_of_mem _ hx))) hPr_Ej
    exact .impE (hCon.weaken (fun _ hx => List.mem_cons_of_mem _ hx)) hPr_bot
  exact .impE hnot_Elast hElast

/-- Valuación del bloqueo del paso hacia `d < N − 1` (`m = d` en `0`, `m = N − 1` en `1`). -/
def V_KR_bloqueo (N d : Nat) (k : Nat) (w : Fin 2) : Prop :=
  k = N + 10 ∨ (w = 0 ∧ k = d) ∨ (w = 1 ∧ k = N - 1)

/--
**Bloqueo del paso a `N − 1` (y a todo día `d < N − 1`, Paso 5):**
en el marco `GL` finito `0 → 1`, incluso cumpliéndose `Con(T, S)` y **ambas** hipótesis
adicionales (`¬Pr_{T,S}(m ≠ N)` y `m = N → Pr_{T,S}(m ≥ N)`), en el mundo `0` vale
`m = d`, `T + S` no prueba `Con(T, S)`, y `Pr_{T,S}(m ≥ d → m = d)` no es derivable.
-/
theorem F6KR_bloqueo_penultimo (N : Nat) (hN2 : 2 ≤ N) (d : Fin N) (hd : d.val < N - 1) :
    let S : Formula := .atom (N + 10)
    let V := V_KR_bloqueo N d.val
    (∀ w : Fin 2, evalK Rel_GL2 V (diag_KR N S) w) ∧
    evalK Rel_GL2 V S 0 ∧
    evalK Rel_GL2 V (Con_TS S) 0 ∧
    ¬ evalK Rel_GL2 V (Pr_TS S (Con_TS S)) 0 ∧
    evalK Rel_GL2 V (Pr_TS S (E_f (N - 1)).neg).neg 0 ∧
    evalK Rel_GL2 V ((E_f (N - 1)).imp (Pr_TS S (no_antes_f (N - 1)))) 0 ∧
    evalK Rel_GL2 V (E_f d.val) 0 ∧
    ¬ Prov (fun φ => φ = diag_KR N S) rGL []
        (S.imp ((Con_TS S).imp ((Pr_TS S (E_f (N - 1)).neg).neg.imp (E_f d.val).neg))) ∧
    ¬ Prov (fun φ => φ = diag_KR N S) rGL []
        (S.imp ((Con_TS S).imp (((E_f (N - 1)).imp (Pr_TS S (no_antes_f (N - 1)))).imp (E_f d.val).neg))) ∧
    ¬ Prov (fun φ => φ = diag_KR N S) rGL []
        (Pr_TS S ((no_antes_f d.val).imp (E_f d.val))) := by
  intro S V
  have hS_all : ∀ w : Fin 2, evalK Rel_GL2 V S w := fun _ => Or.inl rfl
  have hE0 : evalK Rel_GL2 V (E_unico_f N) 0 := by
    rw [evalK_E_unico]
    refine ⟨⟨d.val, d.isLt, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, ?_⟩
    intro a b ha hb hVa hVb
    rcases hVa with h1 | ⟨_, ha'⟩ | ⟨h01, _⟩
    · omega
    · rcases hVb with h2 | ⟨_, hb'⟩ | ⟨h01, _⟩
      · omega
      · omega
      · cases h01
    · cases h01
  have hE1 : evalK Rel_GL2 V (E_unico_f N) 1 := by
    rw [evalK_E_unico]
    refine ⟨⟨N - 1, by omega, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, ?_⟩
    intro a b ha hb hVa hVb
    rcases hVa with h1 | ⟨h10, _⟩ | ⟨_, ha'⟩
    · omega
    · cases h10
    · rcases hVb with h2 | ⟨h10, _⟩ | ⟨_, hb'⟩
      · omega
      · cases h10
      · omega
  have hdiag : ∀ w : Fin 2, evalK Rel_GL2 V (diag_KR N S) w := by
    intro w
    rw [diag_KR, evalK_iff]
    refine ⟨fun _ => ?_, fun _ => hS_all w⟩
    rw [rhs_KR, evalK_and, evalK_conj_lista]
    match w with
    | ⟨0, _⟩ =>
      refine ⟨hE0, ?_⟩
      intro φ hm
      rcases List.mem_map.mp hm with ⟨i, hi_r, rfl⟩
      have hi : i < N := List.mem_range.mp hi_r
      intro hprem hEi
      have hival : i = d.val := by
        rcases hEi with h1 | ⟨_, h2⟩ | ⟨h01, _⟩
        · omega
        · exact h2
        · cases h01
      subst hival
      have hneg_list := (evalK_and.mp hprem).2
      rw [evalK_conj_lista] at hneg_list
      have hmem_last : (Pr_TS S ((no_antes_f d.val).imp (E_f (N - 1)))).neg ∈
          (((List.range N).filter (· ≠ d.val)).map (fun j =>
            (Pr_TS S ((no_antes_f d.val).imp (E_f j))).neg)) :=
        List.mem_map.mpr ⟨N - 1, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
          decide_eq_true (by omega)⟩, rfl⟩
      apply hneg_list _ hmem_last
      intro v ⟨_, hv1⟩ _ _
      subst hv1
      exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | ⟨1, _⟩ =>
      refine ⟨hE1, ?_⟩
      intro φ hm
      rcases List.mem_map.mp hm with ⟨i, hi_r, rfl⟩
      have hi : i < N := List.mem_range.mp hi_r
      intro hprem _
      let j : Nat := if i = 0 then 1 else 0
      have hj_lt : j < N := by dsimp [j]; split <;> omega
      have hj_ne : j ≠ i := by dsimp [j]; split <;> omega
      have hneg_list := (evalK_and.mp hprem).2
      rw [evalK_conj_lista] at hneg_list
      have hmemj : (Pr_TS S ((no_antes_f i).imp (E_f j))).neg ∈
          (((List.range N).filter (· ≠ i)).map (fun x =>
            (Pr_TS S ((no_antes_f i).imp (E_f x))).neg)) :=
        List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hj_lt,
          decide_eq_true hj_ne⟩, rfl⟩
      exact hneg_list _ hmemj (fun _ ⟨h10, _⟩ => nomatch h10)
  have hCon0 : evalK Rel_GL2 V (Con_TS S) 0 := fun hPrBot => hPrBot 1 ⟨rfl, rfl⟩ (hS_all 1)
  have hnotPrCon : ¬ evalK Rel_GL2 V (Pr_TS S (Con_TS S)) 0 := by
    intro h
    exact h 1 ⟨rfl, rfl⟩ (hS_all 1) (fun _ ⟨h10, _⟩ => nomatch h10)
  have hnPrNeq : evalK Rel_GL2 V (Pr_TS S (E_f (N - 1)).neg).neg 0 := by
    intro h
    exact h 1 ⟨rfl, rfl⟩ (hS_all 1) (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hObsLast : evalK Rel_GL2 V ((E_f (N - 1)).imp (Pr_TS S (no_antes_f (N - 1)))) 0 := by
    intro hEl
    rcases hEl with h1 | ⟨_, h2⟩ | ⟨h01, _⟩
    · omega
    · omega
    · cases h01
  have hEd0 : evalK Rel_GL2 V (E_f d.val) 0 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  refine ⟨hdiag, hS_all 0, hCon0, hnotPrCon, hnPrNeq, hObsLast, hEd0, ?_, ?_, ?_⟩
  · intro hp
    exact sound_GL Rel_GL2_trans Rel_GL2_wf
      (fun _ heq w => heq ▸ hdiag w) rfl rfl hp 0 (fun _ hm => nomatch hm)
      (hS_all 0) hCon0 hnPrNeq hEd0
  · intro hp
    exact sound_GL Rel_GL2_trans Rel_GL2_wf
      (fun _ heq w => heq ▸ hdiag w) rfl rfl hp 0 (fun _ hm => nomatch hm)
      (hS_all 0) hCon0 hObsLast hEd0
  · intro hp
    have h1 := sound_GL Rel_GL2_trans Rel_GL2_wf
      (fun _ heq w => heq ▸ hdiag w) rfl rfl hp 0 (fun _ hm => nomatch hm)
      1 ⟨rfl, rfl⟩ (hS_all 1)
    have hna1 : evalK Rel_GL2 V (no_antes_f d.val) 1 := by
      rw [evalK_no_antes]
      intro j hj hVj
      rcases hVj with h1 | ⟨h10, _⟩ | ⟨_, h2⟩
      · omega
      · cases h10
      · omega
    rcases h1 hna1 with h1 | ⟨h10, _⟩ | ⟨_, h2⟩
    · omega
    · cases h10
    · omega

end SurpriseExam.F6KR
