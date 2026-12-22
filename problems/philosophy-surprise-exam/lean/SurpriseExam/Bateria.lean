import SurpriseExam.Nucleo
import SurpriseExam.Contramodelos
import SurpriseExam.Familia2
import SurpriseExam.Familia3
import SurpriseExam.Familia4PAL
import SurpriseExam.Familia1
import SurpriseExam.F6KR
import SurpriseExam.Familia6DZ
import SurpriseExam.Familia5KK
import SurpriseExam.Familia4TOP
import SurpriseExam.Familia7RAM

/-!
# F5 — Paso 2: `Bateria.lean` (teoremas faltantes para la matriz certificada `13 × 11`)

Formalización en Lean 4 (sin Mathlib, sin tácticas de decisión nativa y sin axiomas extra)
que completa la cobertura verificada por máquina de las 11 pruebas congeladas
(`C1–C9`, `C10a`, `C10b`) conforme a la traducción operativa congelada en
`resultados/traduccion_operativa.md` (commit `cbd2ee68`).

Reutiliza los `109` teoremas ya verificados en `Nucleo`, `Contramodelos`, `Familia1`,
`Familia2`, `Familia3`, `Familia4PAL`, `Familia4TOP`, `Familia5KK`, `Familia6DZ`,
`Familia7RAM` y `F6KR`.
-/


namespace SurpriseExam.Bateria

open SurpriseExam.Nucleo
open SurpriseExam.Contramodelos
open SurpriseExam.Familia2
open SurpriseExam.Familia3
open SurpriseExam.Familia4PAL
open SurpriseExam.Familia1
open SurpriseExam.F6KR
open SurpriseExam.Familia6DZ
open SurpriseExam.Familia5KK
open SurpriseExam.Familia4TOP
open SurpriseExam.Familia7RAM

/-! ## 1. `C4`: Lógica clásica, factividad `T` y cierre deductivo `K` -/

/-- En todo modelo `M1` (`Modelo W N`) con `T_global` valen LEM, `T` y `Cierre`. -/
theorem Bateria_M1_C4_clasica_y_cierre {W : Type} {N : Nat} (M : Modelo W N)
    (hT : M.T_global) :
    (∀ P : Prop, P ∨ ¬ P) ∧
    (∀ (t : Fin N) (w : W) (P : W → Prop), M.K t P w → P w) ∧
    (∀ (t : Fin N) (w : W) (P Q : W → Prop),
      M.K t (fun v => P v → Q v) w → M.K t P w → M.K t Q w) :=
  ⟨fun P => Classical.em P,
   fun t w _ hK => hK w (hT t w),
   fun _ _ _ _ hKimp hKP v hwv => hKimp v hwv (hKP v hwv)⟩

/-- Reglas `R1 + K + T` (lógica modal normal factiva). -/
def rR1KT : Reglas := { usarR1 := true, usarK := true, usarT := true }

/--
En `M2` (`Form`/`Prov`), valen clásica (`dne`), `T` (`tAx` con `usarT = true`) y
`Cierre` (`kPr` con `usarK = true`); además `rR1KT` es consistente en `evalHM`.
-/
theorem Bateria_M2_clasica_T_Cierre :
    (∀ φ : Formula, Prov (fun _ : Formula => False) rR1KT [] (φ.or φ.neg)) ∧
    (∀ φ : Formula, Prov (fun _ : Formula => False) rR1KT [] ((Pr φ).imp φ)) ∧
    (∀ φ ψ : Formula, Prov (fun _ : Formula => False) rR1KT []
      ((Pr (φ.imp ψ)).imp ((Pr φ).imp (Pr ψ)))) ∧
    (¬ Prov (fun _ : Formula => False) rR1KT [] .bot) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro φ
    exact .impI (.hyp List.mem_cons_self)
  · intro φ
    exact .axT (i := ()) rfl
  · intro φ ψ
    exact .kPr (i := ()) rfl
  · intro hbot
    let v0 : Nat → Bool := fun _ => false
    have hsound : ∀ {R : Reglas} {Δ : List Formula} {φ : Formula},
        R = rR1KT → Prov (fun _ : Formula => False) R Δ φ →
        ∀ v : Nat → Bool, (∀ ψ ∈ Δ, evalHM ψ v) → evalHM φ v := by
      intro R Δ φ hR hp
      induction hp with
      | hyp hm => intro v hΔ; exact hΔ _ hm
      | ax hf => exact False.elim hf
      | impI _ ih => intro v hΔ ha; exact ih hR v (fun ψ hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact ha
          · exact hΔ ψ hm')
      | impE _ _ ih1 ih2 => intro v hΔ; exact ih1 hR v hΔ (ih2 hR v hΔ)
      | botE _ ih => intro v hΔ; exact False.elim (ih hR v hΔ)
      | dne _ ih =>
        intro v hΔ
        exact Classical.byContradiction fun hn => ih hR v hΔ hn
      | r1 _ _ ih => intro _ _ v'; exact ih hR v' (fun _ h => nomatch h)
      | kPr _ => intro _ _ h1 h2 v'; exact h1 v' (h2 v')
      | four _ => intro _ _ h _ v'; exact h v'
      | lob h => subst hR; cases h
      | axT _ => intro v _ h; exact h v
      | axS2 h => subst hR; cases h
      | rS3 h _ => subst hR; cases h
    exact hsound rfl hbot v0 (fun _ h => nomatch h)

/-- En la semántica `S5` universal `evalHM` (Halpern y Moses 1986, p. 295) valen LEM, `T` y `Cierre`. -/
theorem Bateria_F1HM_evalHM_C4 :
    (∀ (φ : Formula) (v : Nat → Bool), evalHM (φ.or φ.neg) v) ∧
    (∀ (φ : Formula) (v : Nat → Bool), evalHM ((Pr φ).imp φ) v) ∧
    (∀ (φ ψ : Formula) (v : Nat → Bool), evalHM ((Pr (φ.imp ψ)).imp ((Pr φ).imp (Pr ψ))) v) := by
  refine ⟨?_, fun _ v h => h v, fun _ _ _ h1 h2 v' => h1 v' (h2 v')⟩
  intro φ v
  change (evalHM φ v → False) → (evalHM φ v → False)
  exact id

/-- En `M2`, añadir factividad interna `T` a `R1 + Löb` (`GL`) deriva contradicción (`⊥`). -/
theorem Bateria_GL_con_T_inconsistente :
    Prov (fun _ : Formula => False) { usarR1 := true, usarLob := true, usarT := true } [] .bot := by
  let R : Reglas := { usarR1 := true, usarLob := true, usarT := true }
  have h1 : Prov (fun _ : Formula => False) R [] ((Pr .bot).imp .bot) := .axT (i := ()) rfl
  have h2 : Prov (fun _ : Formula => False) R [] (Pr ((Pr .bot).imp .bot)) := .r1 (i := ()) rfl h1
  have h3 : Prov (fun _ : Formula => False) R [] (Pr .bot) := .impE (.lob (i := ()) rfl) h2
  exact .impE h1 h3

/-- Operador interior topológico `□_T A` para una base fuerte `T`. -/
def intT {X : Type} (T : BaseFuerte X) (A : X → Prop) (x : X) : Prop :=
  ∃ U : X → Prop, T.B U ∧ U x ∧ ∀ y : X, U y → A y

/-- En toda base fuerte `T`, el interior topológico `intT` satisface clásica, `T`, `Cierre` y `4` (`S4`). -/
theorem Bateria_F4TOP_C4_interior_S4 {X : Type} (T : BaseFuerte X) :
    (∀ P : Prop, P ∨ ¬ P) ∧
    (∀ (A : X → Prop) (x : X), intT T A x → A x) ∧
    (∀ (A B : X → Prop) (x : X), intT T (fun y => A y → B y) x → intT T A x → intT T B x) ∧
    (∀ (A : X → Prop) (x : X), intT T A x → intT T (intT T A) x) :=
  ⟨fun P => Classical.em P,
   fun _ x ⟨_, _, hUx, hsub⟩ => hsub x hUx,
   fun _ _ _ ⟨U, hU, hUx, hAB⟩ ⟨V, hV, hVx, hA⟩ =>
     ⟨fun y => U y ∧ V y, T.inter_mem U V hU hV, ⟨hUx, hVx⟩, fun y ⟨hyU, hyV⟩ => hAB y hyU (hA y hyV)⟩,
   fun _ _ ⟨U, hU, hUx, hsub⟩ => ⟨U, hU, hUx, fun _ hyU => ⟨U, hU, hyU, hsub⟩⟩⟩

/-- En todo modelo `ModeloS5DZ` (`F6-DZ`), `Box` satisface clásica, `T` y `Cierre`. -/
theorem Bateria_F6DZ_C4_S5 {W : Type} {N : Nat} (M : ModeloS5DZ W N) :
    (∀ P : Prop, P ∨ ¬ P) ∧
    (∀ (P : W → Prop) (w : W), Box M P w → P w) ∧
    (∀ (P Q : W → Prop) (w : W), Box M (fun v => P v → Q v) w → Box M P w → Box M Q w) :=
  ⟨fun P => Classical.em P,
   fun _ w hB => hB w (M.refl w),
   fun _ _ _ h1 h2 v hwv => h1 v hwv (h2 v hwv)⟩

/-! ## 2. `C3` (reducción estricta consistente) y `C5` (vigencia post-anuncio) -/

/-- En `m_F2Q N`, la relación en `t = 0` es universal: no excluye ningún mundo (ni `wnone`). -/
theorem Bateria_F2Q_C3_mF2Q_no_reduce (N : Nat) (hN : 0 < N) :
    ∀ w v : Fin (N + 1), (m_F2Q N).R ⟨0, hN⟩ w v := by
  intro w v
  change (w.val < 0 ∧ v = w) ∨ (0 ≤ w.val ∧ 0 ≤ v.val)
  exact Or.inr ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- En `m_semana N` (`N ≥ 2`), `R 0` retiene el día real `d < N` y excluye `wnone = N`. -/
theorem Bateria_F2BC_F3WS_C3_reduce (N : Nat) (hN2 : 2 ≤ N) (d : Fin N) :
    let hN : 0 < N := by omega
    let wd : Fin (N + 1) := ⟨d.val, by omega⟩
    let wnone : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
    (m_semana N).R ⟨0, hN⟩ wd wd ∧ ¬ (m_semana N).R ⟨0, hN⟩ wd wnone := by
  intro hN wd wnone
  refine ⟨Or.inl d.isLt, ?_⟩
  intro h
  rcases h with hlt | heq
  · change N < N at hlt; omega
  · change d.val = N at heq; have := d.isLt; omega

/--
En `m_F3KB_dos_niveles N`, la actitud doxástica `B_0` retiene `d < N` y excluye `wnone`,
mientras que el conocimiento `K_0` no excluye `wnone`.
-/
theorem Bateria_F3KB_C3_reduce_doxastico (N : Nat) (hN : 0 < N) (d : Fin N) :
    let M := m_F3KB_dos_niveles N
    let wd : Fin (N + 1) := ⟨d.val, by omega⟩
    let wnone : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
    M.R_B ⟨0, hN⟩ wd wd ∧
    M.R_K ⟨0, hN⟩ wd wnone ∧
    ¬ M.R_B ⟨0, hN⟩ wd wnone := by
  intro M wd wnone
  have hR_dd : M.R_K ⟨0, hN⟩ wd wd := fun _ hj => False.elim (Nat.not_lt_zero _ hj)
  have hR_dn : M.R_K ⟨0, hN⟩ wd wnone := fun _ hj => False.elim (Nat.not_lt_zero _ hj)
  refine ⟨⟨hR_dd, fun u _ => by
    change (if d.val < N then 0 else 1) ≤ (if u.val < N then 0 else 1)
    simp only [d.isLt, ↓reduceIte]; exact Nat.zero_le _⟩, hR_dn, ?_⟩
  intro ⟨_, hmin⟩
  have hbad := hmin wd hR_dd
  change (if N < N then 0 else 1) ≤ (if d.val < N then 0 else 1) at hbad
  simp only [Nat.lt_irrefl, d.isLt, ↓reduceIte] at hbad
  omega

/-- En `m_margen N` (`N ≥ 3`), `R 0` retiene el mundo `0` y excluye `N − 1`. -/
theorem Bateria_F5KK_C3_reduce (N : Nat) (hN3 : 3 ≤ N) :
    let hN : 0 < N := by omega
    (m_margen N).R ⟨0, hN⟩ ⟨0, hN⟩ ⟨0, hN⟩ ∧
    ¬ (m_margen N).R ⟨0, hN⟩ ⟨0, hN⟩ ⟨N - 1, by omega⟩ := by
  intro hN
  refine ⟨Or.inr ⟨Nat.zero_le _, Nat.zero_le _, by change 0 ≤ 0 + 1; omega, by change 0 ≤ 0 + 1; omega⟩, ?_⟩
  intro h
  rcases h with ⟨hlt, _⟩ | ⟨_, _, _, hle⟩
  · change 0 < 0 at hlt; omega
  · have hle' : N - 1 ≤ 1 := hle; omega

/-- Idempotencia general de `dInf` y núcleo propio no vacío en `baseMixto3` (sin el `∅` omitido arriba). -/
def baseMixto3' : BaseFuerte (Fin 3) where
  B U := U = (fun _ => True) ∨ U = (fun x : Fin 3 => x.val < 2) ∨
         U = (fun x : Fin 3 => x.val = 2) ∨ U = (fun _ => False)
  univ_mem := Or.inl rfl
  inter_mem := by
    intro U V hU hV
    rcases hU with rfl | rfl | rfl | rfl <;> rcases hV with rfl | rfl | rfl | rfl
    · exact Or.inl (funext fun _ => propext ⟨fun h => h.1, fun h => ⟨h, h⟩⟩)
    · exact Or.inr (Or.inl (funext fun _ => propext ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩))
    · exact Or.inr (Or.inr (Or.inl (funext fun _ => propext ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (funext fun _ => propext ⟨fun h => h.2, fun h => False.elim h⟩)))
    · exact Or.inr (Or.inl (funext fun _ => propext ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩))
    · exact Or.inr (Or.inl (funext fun _ => propext ⟨fun h => h.1, fun h => ⟨h, h⟩⟩))
    · exact Or.inr (Or.inr (Or.inr (funext fun _ => propext ⟨fun ⟨h1, h2⟩ => by omega, fun h => False.elim h⟩)))
    · exact Or.inr (Or.inr (Or.inr (funext fun _ => propext ⟨fun h => h.2, fun h => False.elim h⟩)))
    · exact Or.inr (Or.inr (Or.inl (funext fun _ => propext ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (funext fun _ => propext ⟨fun ⟨h1, h2⟩ => by omega, fun h => False.elim h⟩)))
    · exact Or.inr (Or.inr (Or.inl (funext fun _ => propext ⟨fun h => h.1, fun h => ⟨h, h⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (funext fun _ => propext ⟨fun h => h.2, fun h => False.elim h⟩)))
    · exact Or.inr (Or.inr (Or.inr (funext fun _ => propext ⟨fun h => h.1, fun h => False.elim h⟩)))
    · exact Or.inr (Or.inr (Or.inr (funext fun _ => propext ⟨fun h => h.1, fun h => False.elim h⟩)))
    · exact Or.inr (Or.inr (Or.inr (funext fun _ => propext ⟨fun h => h.1, fun h => False.elim h⟩)))
    · exact Or.inr (Or.inr (Or.inr (funext fun _ => propext ⟨fun h => h.1, fun h => False.elim h⟩)))

theorem Bateria_F4TOP_C3_C5_nucleo_propio :
    (∀ (X : Type) (T : BaseFuerte X) (A : X → Prop) (x : X),
      dInf T (dInf T A) x ↔ dInf T A x) ∧
    (∀ x : Fin 3, dInf baseMixto3' (fun _ => True) x ↔ x.val < 2) ∧
    dInf baseMixto3' (fun _ => True) ⟨0, by omega⟩ ∧
    ¬ dInf baseMixto3' (fun _ => True) ⟨2, by omega⟩ := by
  have hiff : ∀ x : Fin 3, dInf baseMixto3' (fun _ => True) x ↔ x.val < 2 := by
    intro x
    constructor
    · intro hx
      have hfix := (F4TOP_dInf_punto_fijo_maximo baseMixto3' (fun _ => True)).1 x |>.mp hx
      by_cases hlt : x.val < 2
      · exact hlt
      · have hx2 : x.val = 2 := by have := x.isLt; omega
        rcases hfix.2 (fun y : Fin 3 => y.val = 2) (Or.inr (Or.inr (Or.inl rfl))) hx2 with
          ⟨y, hy2, _, hne⟩
        exact False.elim (hne (Fin.ext (by omega)))
    · intro hlt
      refine ⟨fun y : Fin 3 => y.val < 2, ?_, hlt⟩
      intro y hy
      refine ⟨trivial, fun U hU hUy => ?_⟩
      rcases hU with rfl | rfl | rfl | rfl
      · by_cases hy0 : y.val = 0
        · exact ⟨⟨1, by omega⟩, trivial, show (1 : Nat) < 2 by omega, fun h => by have := congrArg Fin.val h; change 1 = y.val at this; omega⟩
        · exact ⟨⟨0, by omega⟩, trivial, show (0 : Nat) < 2 by omega, fun h => by have := congrArg Fin.val h; change 0 = y.val at this; omega⟩
      · by_cases hy0 : y.val = 0
        · exact ⟨⟨1, by omega⟩, show (1 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega, fun h => by have := congrArg Fin.val h; change 1 = y.val at this; omega⟩
        · exact ⟨⟨0, by omega⟩, show (0 : Nat) < 2 by omega, show (0 : Nat) < 2 by omega, fun h => by have := congrArg Fin.val h; change 0 = y.val at this; omega⟩
      · omega
      · exact False.elim hUy
  refine ⟨?_, hiff, (hiff ⟨0, by omega⟩).mpr (show (0 : Nat) < 2 by omega), fun h => by have hbad : (2 : Nat) < 2 := (hiff ⟨2, by omega⟩).mp h; omega⟩
  intro X T A x
  constructor
  · intro hx
    exact ((F4TOP_dInf_punto_fijo_maximo T (dInf T A)).1 x |>.mp hx).1
  · intro hx
    have hfix := (F4TOP_dInf_punto_fijo_maximo T A).1
    exact ⟨dInf T A, fun y hy => ⟨hy, (hfix y |>.mp hy).2⟩, hx⟩

/-- Modelo de Beth clásico vacío (sin examen en ningún día). -/
def bethVacio : BethModel where
  Node := Unit
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ := trivial
  root := ()
  root_le _ := trivial
  val _ _ := False
  val_mono _ hv := hv

/-- Modelo `M_antes_RAM` con mundo `true = beth3` y mundo clásico vacío `false = bethVacio`. -/
def M_antes_RAM : BethKripkeModel where
  World := Bool
  rel _ _ := True
  beth
    | true  => beth3
    | false => bethVacio

/--
**`F7-RAM`, `C3` (constructivo, sin `Classical.choice`):**
anunciar `anuncio_RAM` en `M_antes_RAM` conserva el mundo `true` (`beth3`) y elimina
estrictamente el mundo vacío sin examen `false` (`bethVacio`).
-/
theorem Bateria_F7RAM_C3_elimina_mundo_sin_examen :
    keepAlive M_antes_RAM (todoVivo M_antes_RAM) anuncio_RAM true (M_antes_RAM.beth true).root ∧
    ¬ keepAlive M_antes_RAM (todoVivo M_antes_RAM) anuncio_RAM false (M_antes_RAM.beth false).root := by
  -- Verificar directamente que `true` satisface `anuncio_RAM` en `M_antes_RAM`
  have hleaf : ∀ (alive : ∀ b : Bool, (M_antes_RAM.beth b).Node → Prop) (hPr : alive true .r)
      (p : Nat) (x : Node3), (x = .d1 ∨ x = .d2 ∨ x = .d3) → alive true x →
      (forces M_antes_RAM (.atom p) alive true x ↔ val3 x p) := by
    intro alive hPr p x hx hPx
    constructor
    · intro hb
      let C : Node3 → Bool := fun z => match z with | .r => true | _ => decide (z = x)
      have hmax : isMaxChainOn (Θ := beth3) (alive true) x C := by
        refine ⟨by rcases hx with rfl | rfl | rfl <;> rfl, ⟨?_, ?_⟩, ?_⟩
        · intro z hz
          rcases hx with rfl | rfl | rfl <;> cases z <;>
            first | exact hPr | exact hPx | (dsimp [C] at hz; cases hz)
        · intro a b ha hb
          rcases hx with rfl | rfl | rfl <;> cases a <;> cases b <;>
            simp [C] at ha hb <;> first | exact Or.inl trivial | exact Or.inr trivial
        · intro z _ hz
          rcases hx with rfl | rfl | rfl <;> cases z <;>
            first | rfl
                  | (rcases hz .d1 rfl with h | h <;> cases h)
                  | (rcases hz .d2 rfl with h | h <;> cases h)
                  | (rcases hz .d3 rfl with h | h <;> cases h)
      rcases hb C hmax with ⟨w, _, hxw, hwv⟩
      rcases hx with rfl | rfl | rfl <;> cases w <;> first | exact hwv | cases hxw
    · intro hv C hC
      exact ⟨x, hC.1, beth3.le_refl x, hv⟩
  have hnot_root : ∀ (p : Nat) (x : Node3), (x = .d1 ∨ x = .d2 ∨ x = .d3) → ¬ val3 x p →
      ¬ forces M_antes_RAM (.atom p) (todoVivo M_antes_RAM) true .r := by
    intro p x hx hno hb
    let C : Node3 → Bool := fun z => match z with | .r => true | _ => decide (z = x)
    have hmax : isMaxChainOn (Θ := beth3) (fun _ => True) .r C := by
      refine ⟨rfl, ⟨fun _ _ => trivial, ?_⟩, ?_⟩
      · intro a b ha hb
        rcases hx with rfl | rfl | rfl <;> cases a <;> cases b <;>
          simp [C] at ha hb <;> first | exact Or.inl trivial | exact Or.inr trivial
      · intro z _ hz
        rcases hx with rfl | rfl | rfl <;> cases z <;>
          first | rfl
                | (rcases hz .d1 rfl with h | h <;> cases h)
                | (rcases hz .d2 rfl with h | h <;> cases h)
                | (rcases hz .d3 rfl with h | h <;> cases h)
    rcases hb C hmax with ⟨w, hwC, _, hwv⟩
    rcases hx with rfl | rfl | rfl <;> cases w <;>
      first | exact hwv | exact hno hwv | (dsimp [C] at hwC; cases hwC)
  have hchain : ∀ C : Node3 → Bool, isMaxChainOn (Θ := beth3) (fun _ => True) .r C →
      C .d1 = true ∨ C .d2 = true ∨ C .d3 = true := by
    intro C hC
    cases h1 : C .d1 with
    | true => exact Or.inl rfl
    | false =>
      cases h2 : C .d2 with
      | true => exact Or.inr (Or.inl rfl)
      | false =>
        cases h3 : C .d3 with
        | true => exact Or.inr (Or.inr rfl)
        | false =>
          have hd1 : C .d1 = true := hC.2.2 .d1 trivial fun x hx => by
            cases x with
            | r => exact Or.inl trivial
            | d1 => exact Or.inl trivial
            | d2 => rw [h2] at hx; cases hx
            | d3 => rw [h3] at hx; cases hx
          rw [h1] at hd1; cases hd1
  have hphi0_t : forces M_antes_RAM phi0 (todoVivo M_antes_RAM) true .r := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro C hC
      rcases hchain C hC with h1 | h2 | h3
      · exact ⟨.d1, h1, trivial, Or.inl ((hleaf _ trivial 1 .d1 (Or.inl rfl) trivial).mpr trivial)⟩
      · exact ⟨.d2, h2, trivial, Or.inr (fun C' hC' => ⟨.d2, hC'.1, beth3.le_refl .d2,
          Or.inl ((hleaf _ trivial 2 .d2 (Or.inr (Or.inl rfl)) trivial).mpr trivial)⟩)⟩
      · exact ⟨.d3, h3, trivial, Or.inr (fun C' hC' => ⟨.d3, hC'.1, beth3.le_refl .d3,
          Or.inr ((hleaf _ trivial 3 .d3 (Or.inr (Or.inr rfl)) trivial).mpr trivial)⟩)⟩
    · intro x _ _ ⟨h1, h2⟩
      cases x with
      | r => exact hnot_root 1 .d2 (Or.inr (Or.inl rfl)) (fun h => h) h1
      | d1 => exact (hleaf _ trivial 2 .d1 (Or.inl rfl) trivial).mp h2
      | d2 => exact (hleaf _ trivial 1 .d2 (Or.inr (Or.inl rfl)) trivial).mp h1
      | d3 => exact (hleaf _ trivial 1 .d3 (Or.inr (Or.inr rfl)) trivial).mp h1
    · intro x _ _ ⟨h1, h3⟩
      cases x with
      | r => exact hnot_root 1 .d2 (Or.inr (Or.inl rfl)) (fun h => h) h1
      | d1 => exact (hleaf _ trivial 3 .d1 (Or.inl rfl) trivial).mp h3
      | d2 => exact (hleaf _ trivial 1 .d2 (Or.inr (Or.inl rfl)) trivial).mp h1
      | d3 => exact (hleaf _ trivial 1 .d3 (Or.inr (Or.inr rfl)) trivial).mp h1
    · intro x _ _ ⟨h2, h3⟩
      cases x with
      | r => exact hnot_root 2 .d1 (Or.inl rfl) (fun h => h) h2
      | d1 => exact (hleaf _ trivial 2 .d1 (Or.inl rfl) trivial).mp h2
      | d2 => exact (hleaf _ trivial 3 .d2 (Or.inr (Or.inl rfl)) trivial).mp h3
      | d3 => exact (hleaf _ trivial 2 .d3 (Or.inr (Or.inr rfl)) trivial).mp h2
  have hphi1_t : forces M_antes_RAM phi1 (todoVivo M_antes_RAM) true .r := by
    refine ⟨⟨⟨trivial, fun hn => hn .d1 trivial (show le3 .r .d1 from trivial)
        ((hleaf _ trivial 1 .d1 (Or.inl rfl) trivial).mpr trivial)⟩, trivial⟩,
      fun _ _ _ hK => (hleaf _ trivial 1 .d2 (Or.inr (Or.inl rfl)) trivial).mp
        (hK true trivial trivial .d2 trivial)⟩
  have han_t : forces M_antes_RAM anuncio_RAM (todoVivo M_antes_RAM) true .r :=
    ⟨hphi0_t, fun C hC => ⟨.r, hC.1, trivial, Or.inl hphi1_t⟩⟩
  refine ⟨⟨trivial, fun hn => hn .r trivial (show le3 .r .r from trivial) han_t⟩, ?_⟩
  intro ⟨_, hnn⟩
  apply hnn
  intro _ _ _ ⟨⟨hor, _⟩, _⟩
  let C : Unit → Bool := fun _ => true
  have hmax : isMaxChainOn (Θ := bethVacio) (fun _ => True) () C :=
    ⟨rfl, ⟨fun _ _ => trivial, fun _ _ _ _ => Or.inl trivial⟩, fun _ _ _ => rfl⟩
  rcases hor C hmax with ⟨_, _, _, h1 | h23⟩
  · rcases h1 C hmax with ⟨_, _, _, hv⟩; exact hv
  · rcases h23 C hmax with ⟨_, _, _, h2 | h3⟩
    · rcases h2 C hmax with ⟨_, _, _, hv⟩; exact hv
    · rcases h3 C hmax with ⟨_, _, _, hv⟩; exact hv

/-- En `F1-HM` (`I4'`, `N ≥ 2`), en la víspera del penúltimo día `N − 2` el examen ya es demostrable. -/
theorem Bateria_F1HM_I4_fallo_C5 (N : Nat) (hN2 : 2 ≤ N) (I2 : Formula) :
    Prov (fun φ => φ = Con (I1_HM N)) rSoloR1 []
      (Pr ((((I1_HM N).and (I4_HM N I2)).and (no_antes_f (N - 2))).imp (E_f (N - 2)))) := by
  let Γ : Formula → Prop := fun φ => φ = Con (I1_HM N)
  have hnot_last : Prov Γ rSoloR1 [] ((I4_HM N I2).imp (E_f (N - 1)).neg) :=
    F1HM_I4_descarta_ultimo N (by omega) I2
  apply Prov.r1 (i := ()) rfl
  apply Prov.impI
  let hyp0 := ((I1_HM N).and (I4_HM N I2)).and (no_antes_f (N - 2))
  have hI1 : Prov Γ rSoloR1 [hyp0] (I1_HM N) := (Prov.hyp List.mem_cons_self).andEL.andEL
  have hI4 : Prov Γ rSoloR1 [hyp0] (I4_HM N I2) := (Prov.hyp List.mem_cons_self).andEL.andER
  have hna : Prov Γ rSoloR1 [hyp0] (no_antes_f (N - 2)) := (Prov.hyp List.mem_cons_self).andER
  have hdisj : Prov Γ rSoloR1 [hyp0] (disj_hasta N) := hI1.andEL
  have hnlast : Prov Γ rSoloR1 [hyp0] (E_f (N - 1)).neg :=
    .impE (hnot_last.weaken (fun _ hx => nomatch hx)) hI4
  have haux : ∀ m : Nat, m ≤ N → Prov Γ rSoloR1 [hyp0] ((disj_hasta m).imp (E_f (N - 2))) := by
    intro m
    induction m with
    | zero => intro _; exact .impI (.botE (.hyp List.mem_cons_self))
    | succ m ih =>
      intro hm
      apply Prov.impI
      apply Prov.orE (.hyp List.mem_cons_self)
      · exact .impE ((ih (by omega)).weaken (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
                    (.hyp List.mem_cons_self)
      · by_cases hlt : m < N - 2
        · exact .botE (.impE ((Prov.no_antes_mem hlt hna).weaken (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
                             (.hyp List.mem_cons_self))
        · by_cases heq : m = N - 2
          · subst heq; exact .hyp List.mem_cons_self
          · have hm_last : m = N - 1 := by omega
            subst hm_last
            exact .botE (.impE (hnlast.weaken (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
                               (.hyp List.mem_cons_self))
  exact .impE (haux N (Nat.le_refl N)) hdisj

/--
**`F7-RAM`, `C5` (constructivo, sin `Classical.choice`):**
tras anunciar `anuncio_RAM` en `M_SEP3`, el anuncio sigue siendo verdadero en `M_SEP3 | anuncio_RAM`.
-/
theorem Bateria_F7RAM_C5_post_anuncio :
    satM M_SEP3 () (.boxA anuncio_RAM anuncio_RAM) ∧
    satM M_SEP3 () (.diaA anuncio_RAM anuncio_RAM) := by
  have han : satM M_SEP3 () anuncio_RAM := F7RAM_modelo_3dias_satisfacible.2.2.2.1
  have hkeep_all : ∀ s x, keepAlive M_SEP3 (todoVivo M_SEP3) anuncio_RAM s x ↔ todoVivo M_SEP3 s x := by
    intro _ x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    -- En `M_SEP3`, `anuncio_RAM` vale en `r`, y en cada hoja `d1, d2, d3` también vale `phi0 ∧ (phi1 ∨ phi2 ∨ phi3)`.
    have hleaf_p : ∀ (p : Nat) (y : Node3), (y = .d1 ∨ y = .d2 ∨ y = .d3) →
        (forces M_SEP3 (.atom p) (todoVivo M_SEP3) () y ↔ val3 y p) := by
      intro p y hy
      constructor
      · intro hb
        let C : Node3 → Bool := fun z => match z with | .r => true | _ => decide (z = y)
        have hmax : isMaxChainOn (Θ := beth3) (fun _ => True) y C := by
          refine ⟨by rcases hy with rfl | rfl | rfl <;> rfl, ⟨fun _ _ => trivial, ?_⟩, ?_⟩
          · intro a b ha hb
            rcases hy with rfl | rfl | rfl <;> cases a <;> cases b <;>
              simp [C] at ha hb <;> first | exact Or.inl trivial | exact Or.inr trivial
          · intro z _ hz
            rcases hy with rfl | rfl | rfl <;> cases z <;>
              first | rfl
                    | (rcases hz .d1 rfl with h | h <;> cases h)
                    | (rcases hz .d2 rfl with h | h <;> cases h)
                    | (rcases hz .d3 rfl with h | h <;> cases h)
        rcases hb C hmax with ⟨w, _, hyw, hwv⟩
        rcases hy with rfl | rfl | rfl <;> cases w <;> first | exact hwv | cases hyw
      · intro hv C hC
        exact ⟨y, hC.1, beth3.le_refl y, hv⟩
    have hphi1_all : ∀ y : Node3, forces M_SEP3 phi1 (todoVivo M_SEP3) () y :=
      fun _ => ⟨F7RAM_modelo_3dias_satisfacible.2.1.1,
        fun _ _ _ hK => F7RAM_modelo_3dias_satisfacible.2.1.2 .r trivial trivial hK⟩
    cases x with
    | r =>
      exact ⟨trivial, fun hn => hn .r trivial (show le3 .r .r from trivial) han⟩
    | d1 =>
      have h0 : forces M_SEP3 phi0 (todoVivo M_SEP3) () .d1 := by
        refine ⟨fun C hC => ⟨.d1, hC.1, beth3.le_refl .d1,
            Or.inl ((hleaf_p 1 .d1 (Or.inl rfl)).mpr trivial)⟩, ?_, ?_, ?_⟩
        · intro y _ hy ⟨_, h2⟩
          have : y = .d1 := by cases y <;> first | rfl | cases hy
          subst this; exact (hleaf_p 2 .d1 (Or.inl rfl)).mp h2
        · intro y _ hy ⟨_, h3⟩
          have : y = .d1 := by cases y <;> first | rfl | cases hy
          subst this; exact (hleaf_p 3 .d1 (Or.inl rfl)).mp h3
        · intro y _ hy ⟨h2, _⟩
          have : y = .d1 := by cases y <;> first | rfl | cases hy
          subst this; exact (hleaf_p 2 .d1 (Or.inl rfl)).mp h2
      exact ⟨trivial, fun hn => hn .d1 trivial (show le3 .d1 .d1 from trivial)
        ⟨h0, fun C hC => ⟨.d1, hC.1, beth3.le_refl .d1, Or.inl (hphi1_all .d1)⟩⟩⟩
    | d2 =>
      have h0 : forces M_SEP3 phi0 (todoVivo M_SEP3) () .d2 := by
        refine ⟨fun C hC => ⟨.d2, hC.1, beth3.le_refl .d2,
            Or.inr (fun C' hC' => ⟨.d2, hC'.1, beth3.le_refl .d2,
              Or.inl ((hleaf_p 2 .d2 (Or.inr (Or.inl rfl))).mpr trivial)⟩)⟩, ?_, ?_, ?_⟩
        · intro y _ hy ⟨h1, _⟩
          have : y = .d2 := by cases y <;> first | rfl | cases hy
          subst this; exact (hleaf_p 1 .d2 (Or.inr (Or.inl rfl))).mp h1
        · intro y _ hy ⟨h1, _⟩
          have : y = .d2 := by cases y <;> first | rfl | cases hy
          subst this; exact (hleaf_p 1 .d2 (Or.inr (Or.inl rfl))).mp h1
        · intro y _ hy ⟨_, h3⟩
          have : y = .d2 := by cases y <;> first | rfl | cases hy
          subst this; exact (hleaf_p 3 .d2 (Or.inr (Or.inl rfl))).mp h3
      exact ⟨trivial, fun hn => hn .d2 trivial (show le3 .d2 .d2 from trivial)
        ⟨h0, fun C hC => ⟨.d2, hC.1, beth3.le_refl .d2, Or.inl (hphi1_all .d2)⟩⟩⟩
    | d3 =>
      have h0 : forces M_SEP3 phi0 (todoVivo M_SEP3) () .d3 := by
        refine ⟨fun C hC => ⟨.d3, hC.1, beth3.le_refl .d3,
            Or.inr (fun C' hC' => ⟨.d3, hC'.1, beth3.le_refl .d3,
              Or.inr ((hleaf_p 3 .d3 (Or.inr (Or.inr rfl))).mpr trivial)⟩)⟩, ?_, ?_, ?_⟩
        · intro y _ hy ⟨h1, _⟩
          have : y = .d3 := by cases y <;> first | rfl | cases hy
          subst this; exact (hleaf_p 1 .d3 (Or.inr (Or.inr rfl))).mp h1
        · intro y _ hy ⟨h1, _⟩
          have : y = .d3 := by cases y <;> first | rfl | cases hy
          subst this; exact (hleaf_p 1 .d3 (Or.inr (Or.inr rfl))).mp h1
        · intro y _ hy ⟨h2, _⟩
          have : y = .d3 := by cases y <;> first | rfl | cases hy
          subst this; exact (hleaf_p 2 .d3 (Or.inr (Or.inr rfl))).mp h2
      exact ⟨trivial, fun hn => hn .d3 trivial (show le3 .d3 .d3 from trivial)
        ⟨h0, fun C hC => ⟨.d3, hC.1, beth3.le_refl .d3, Or.inl (hphi1_all .d3)⟩⟩⟩
  have hkeep_eq : ∀ s x, keepAlive M_SEP3 (todoVivo M_SEP3) anuncio_RAM s x ↔ todoVivo M_SEP3 s x := hkeep_all
  have hpost : forces M_SEP3 anuncio_RAM (keepAlive M_SEP3 (todoVivo M_SEP3) anuncio_RAM) () .r := by
    have hcongr : ∀ (φ : FormCEPAL) (a1 a2 : ∀ s : Unit, Node3 → Prop),
        (∀ s x, a1 s x ↔ a2 s x) → ∀ s x, forces M_SEP3 φ a1 s x ↔ forces M_SEP3 φ a2 s x := by
      intro φ a1 a2 heq
      have hbar : ∀ {P1 P2 : Node3 → Prop}, (∀ x, P1 x ↔ P2 x) →
          ∀ α {B1 B2 : Node3 → Prop}, (∀ β, B1 β ↔ B2 β) →
          (isBarOn (Θ := beth3) P1 α B1 ↔ isBarOn (Θ := beth3) P2 α B2) := by
        intro P1 P2 hP α B1 B2 hB
        have hmc : ∀ C, isMaxChainOn (Θ := beth3) P1 α C ↔ isMaxChainOn (Θ := beth3) P2 α C := by
          intro C
          constructor <;> intro ⟨h1, ⟨h2, h3⟩, h4⟩
          · exact ⟨h1, ⟨fun x hx => (hP x).mp (h2 x hx), h3⟩, fun z hz hc => h4 z ((hP z).mpr hz) hc⟩
          · exact ⟨h1, ⟨fun x hx => (hP x).mpr (h2 x hx), h3⟩, fun z hz hc => h4 z ((hP z).mp hz) hc⟩
        constructor <;> intro hb C hC
        · rcases hb C ((hmc C).mpr hC) with ⟨β, hCβ, hle, hBβ⟩
          exact ⟨β, hCβ, hle, (hB β).mp hBβ⟩
        · rcases hb C ((hmc C).mp hC) with ⟨β, hCβ, hle, hBβ⟩
          exact ⟨β, hCβ, hle, (hB β).mpr hBβ⟩
      induction φ generalizing a1 a2 with
      | atom _ => intro s x; exact hbar (heq s) x (fun _ => Iff.rfl)
      | top => intro _ _; exact Iff.rfl
      | bot => intro _ _; exact Iff.rfl
      | neg φ ih =>
        intro s x
        constructor <;> intro h β hβ hle hf
        · exact h β ((heq s β).mpr hβ) hle ((ih a1 a2 heq s β).mpr hf)
        · exact h β ((heq s β).mp hβ) hle ((ih a1 a2 heq s β).mp hf)
      | and φ ψ ih1 ih2 =>
        intro s x
        exact and_congr (ih1 a1 a2 heq s x) (ih2 a1 a2 heq s x)
      | or φ ψ ih1 ih2 =>
        intro s x
        exact hbar (heq s) x (fun β => or_congr (ih1 a1 a2 heq s β) (ih2 a1 a2 heq s β))
      | imp φ ψ ih1 ih2 =>
        intro s x
        constructor <;> intro h β hβ hle hf
        · exact (ih2 a1 a2 heq s β).mp (h β ((heq s β).mpr hβ) hle ((ih1 a1 a2 heq s β).mpr hf))
        · exact (ih2 a1 a2 heq s β).mpr (h β ((heq s β).mp hβ) hle ((ih1 a1 a2 heq s β).mp hf))
      | know φ ih =>
        intro s _
        constructor <;> intro h t hst htr β hβ
        · exact (ih a1 a2 heq t β).mp (h t hst ((heq t _).mpr htr) β ((heq t β).mpr hβ))
        · exact (ih a1 a2 heq t β).mpr (h t hst ((heq t _).mp htr) β ((heq t β).mp hβ))
      | boxA φ ψ ih1 ih2 =>
        intro s _
        have hkeq : ∀ t x, keepAlive M_SEP3 a1 φ t x ↔ keepAlive M_SEP3 a2 φ t x := by
          intro t x
          constructor <;> intro ⟨htx, hnn⟩
          · exact ⟨(heq t x).mp htx, fun hn => hnn fun β hβ hle hf =>
              hn β ((heq t β).mp hβ) hle ((ih1 a1 a2 heq t β).mp hf)⟩
          · exact ⟨(heq t x).mpr htx, fun hn => hnn fun β hβ hle hf =>
              hn β ((heq t β).mpr hβ) hle ((ih1 a1 a2 heq t β).mpr hf)⟩
        change (keepAlive M_SEP3 a1 φ s _ → forces M_SEP3 ψ (keepAlive M_SEP3 a1 φ) s _) ↔
               (keepAlive M_SEP3 a2 φ s _ → forces M_SEP3 ψ (keepAlive M_SEP3 a2 φ) s _)
        constructor <;> intro h hk
        · exact (ih2 _ _ hkeq s _).mp (h ((hkeq s _).mpr hk))
        · exact (ih2 _ _ hkeq s _).mpr (h ((hkeq s _).mp hk))
      | diaA φ ψ ih1 ih2 =>
        intro s _
        have hkeq : ∀ t x, keepAlive M_SEP3 a1 φ t x ↔ keepAlive M_SEP3 a2 φ t x := by
          intro t x
          constructor <;> intro ⟨htx, hnn⟩
          · exact ⟨(heq t x).mp htx, fun hn => hnn fun β hβ hle hf =>
              hn β ((heq t β).mp hβ) hle ((ih1 a1 a2 heq t β).mp hf)⟩
          · exact ⟨(heq t x).mpr htx, fun hn => hnn fun β hβ hle hf =>
              hn β ((heq t β).mpr hβ) hle ((ih1 a1 a2 heq t β).mpr hf)⟩
        change (keepAlive M_SEP3 a1 φ s _ ∧ forces M_SEP3 ψ (keepAlive M_SEP3 a1 φ) s _) ↔
               (keepAlive M_SEP3 a2 φ s _ ∧ forces M_SEP3 ψ (keepAlive M_SEP3 a2 φ) s _)
        exact and_congr (hkeq s _) (ih2 _ _ hkeq s _)
    exact (hcongr anuncio_RAM _ _ hkeep_eq () .r).mpr han
  exact ⟨fun _ => hpost, ⟨(hkeep_eq () .r).mpr trivial, hpost⟩⟩

/-! ## 3. `C6`: Variante de 1 día (forma mooreana) -/

/-- En `F1-HM` (`I4'`), para `N = 1`, `I1' ∧ I4'` es refutable con `Con(I1')` y `R1`. -/
theorem Bateria_F1HM_I4_fallo_n1_C6 (I2 : Formula) :
    Prov (fun φ => φ = Con (I1_HM 1)) rSoloR1 [] ((I1_HM 1).and (I4_HM 1 I2)).neg := by
  let Γ : Formula → Prop := fun φ => φ = Con (I1_HM 1)
  have hnot0 : Prov Γ rSoloR1 [] ((I4_HM 1 I2).imp (E_f 0).neg) :=
    F1HM_I4_descarta_ultimo 1 (by omega) I2
  apply Prov.impI
  have hE : Prov Γ rSoloR1 [(I1_HM 1).and (I4_HM 1 I2)] (E_f 0) := by
    have hdisj : Prov Γ rSoloR1 [(I1_HM 1).and (I4_HM 1 I2)] (Form.bot.or (E_f 0)) :=
      (Prov.hyp List.mem_cons_self).andEL.andEL
    exact .impE hdisj (.impI (.hyp List.mem_cons_self))
  exact .impE (.impE (hnot0.weaken (fun _ hx => nomatch hx)) (Prov.hyp List.mem_cons_self).andER) hE

/-- Propiedad de separación `T_0` sobre una base fuerte `T`. -/
def esT0 {X : Type} (T : BaseFuerte X) : Prop :=
  ∀ x y : X, x ≠ y → ∃ U : X → Prop, T.B U ∧ ((U x ∧ ¬ U y) ∨ (¬ U x ∧ U y))

private noncomputable def contar {α : Type} (P : α → Prop) : List α → Nat
  | []      => 0
  | x :: xs => (if @decide (P x) (Classical.propDecidable _) then 1 else 0) + contar P xs

private theorem contar_le_de_sub {α : Type} {P Q : α → Prop} (xs : List α)
    (hsub : ∀ x ∈ xs, P x → Q x) : contar P xs ≤ contar Q xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have hrest := ih (fun y hy => hsub y (List.mem_cons_of_mem _ hy))
    simp only [contar]
    have hx := hsub x List.mem_cons_self
    by_cases hp : P x <;> by_cases hq : Q x
    · have h1 : @decide (P x) (Classical.propDecidable _) = true := (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr hp
      have h2 : @decide (Q x) (Classical.propDecidable _) = true := (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr hq
      rw [h1, h2]; simp; omega
    · exact False.elim (hq (hx hp))
    · have h1 : @decide (P x) (Classical.propDecidable _) = false := (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr hp
      have h2 : @decide (Q x) (Classical.propDecidable _) = true := (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr hq
      rw [h1, h2]; simp; omega
    · have h1 : @decide (P x) (Classical.propDecidable _) = false := (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr hp
      have h2 : @decide (Q x) (Classical.propDecidable _) = false := (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr hq
      rw [h1, h2]; simp; omega

private theorem contar_lt_de_sub_estricto {α : Type} {P Q : α → Prop} (xs : List α)
    (hsub : ∀ x ∈ xs, P x → Q x) {z : α} (hz : z ∈ xs) (hQz : Q z) (hnPz : ¬ P z) :
    contar P xs < contar Q xs := by
  induction xs with
  | nil => cases hz
  | cons x xs ih =>
    simp only [contar]
    rcases List.mem_cons.mp hz with rfl | hz'
    · have hrest := contar_le_de_sub xs (fun y hy => hsub y (List.mem_cons_of_mem _ hy))
      have h1 : @decide (P z) (Classical.propDecidable _) = false := (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr hnPz
      have h2 : @decide (Q z) (Classical.propDecidable _) = true := (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr hQz
      rw [h1, h2]; simp; omega
    · have hrest := ih (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) hz'
      have hx := hsub x List.mem_cons_self
      by_cases hp : P x <;> by_cases hq : Q x
      · have h1 : @decide (P x) (Classical.propDecidable _) = true := (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr hp
        have h2 : @decide (Q x) (Classical.propDecidable _) = true := (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr hq
        rw [h1, h2]; simp; omega
      · exact False.elim (hq (hx hp))
      · have h1 : @decide (P x) (Classical.propDecidable _) = false := (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr hp
        have h2 : @decide (Q x) (Classical.propDecidable _) = true := (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr hq
        rw [h1, h2]; simp; omega
      · have h1 : @decide (P x) (Classical.propDecidable _) = false := (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr hp
        have h2 : @decide (Q x) (Classical.propDecidable _) = false := (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr hq
        rw [h1, h2]; simp; omega

/--
En `F4-TOP`, el núcleo perfecto es vacío tanto en toda base fuerte sobre `Fin 1` (`C6`)
como en toda base fuerte finita `T_0` sobre `Fin N` (`C7`, cartas distinguibles).
-/
theorem Bateria_F4TOP_C6_C7_finito_T0_vacio :
    (∀ (T : BaseFuerte (Fin 1)) (x : Fin 1), ¬ dInf T (fun _ => True) x) ∧
    (∀ (N : Nat) (T : BaseFuerte (Fin N)), esT0 T → ∀ x : Fin N, ¬ dInf T (fun _ => True) x) := by
  have hT0_vacio : ∀ (N : Nat) (T : BaseFuerte (Fin N)), esT0 T →
      ∀ x : Fin N, ¬ dInf T (fun _ => True) x := by
    intro N T hT0 x0 hx0
    let spec (x y : Fin N) : Prop := ∀ U : Fin N → Prop, T.B U → U x → U y
    let rank (x : Fin N) : Nat := contar (spec x) (List.finRange N)
    have hmin_exists : ∃ m : Fin N, dInf T (fun _ => True) m ∧
        ∀ y : Fin N, dInf T (fun _ => True) y → rank m ≤ rank y := by
      have hne : ∃ k : Nat, ∃ y : Fin N, dInf T (fun _ => True) y ∧ rank y = k :=
        ⟨rank x0, x0, hx0, rfl⟩
      have hexMin : ∀ (P : Nat → Prop), (∃ n, P n) → ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
        intro P ⟨n, hn⟩
        induction n using Nat.strongRecOn with
        | ind n ih =>
          by_cases hlt : ∃ k, k < n ∧ P k
          · rcases hlt with ⟨k, hkn, hk⟩; exact ih k hkn hk
          · exact ⟨n, hn, fun k hk => Classical.byContradiction fun hbad => hlt ⟨k, by omega, hk⟩⟩
      rcases hexMin (fun k => ∃ y : Fin N, dInf T (fun _ => True) y ∧ rank y = k) hne with
        ⟨k, ⟨m, hm, hmr⟩, hmin⟩
      exact ⟨m, hm, fun y hy => hmr ▸ hmin (rank y) ⟨y, hy, rfl⟩⟩
    rcases hmin_exists with ⟨m, hm, hmin⟩
    -- Construir básico U_m con U_m m y U_m ⊆ spec m intersectando sobre todos los z ∈ finRange N
    have hbuild : ∀ xs : List (Fin N), ∃ U : Fin N → Prop, T.B U ∧ U m ∧
        ∀ z ∈ xs, ¬ spec m z → ¬ U z := by
      intro xs
      induction xs with
      | nil => exact ⟨fun _ => True, T.univ_mem, trivial, fun _ h => nomatch h⟩
      | cons z zs ih =>
        rcases ih with ⟨U, hU, hUm, hrest⟩
        by_cases hsz : spec m z
        · exact ⟨U, hU, hUm, fun w hw hn => by
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact False.elim (hn hsz)
            · exact hrest w hw' hn⟩
        · have hex : ∃ V : Fin N → Prop, T.B V ∧ V m ∧ ¬ V z := by
            apply Classical.byContradiction
            intro hne
            apply hsz
            intro V hV hVm
            apply Classical.byContradiction
            intro hnVz
            exact hne ⟨V, hV, hVm, hnVz⟩
          rcases hex with ⟨V, hV, hVm, hnVz⟩
          exact ⟨fun y => U y ∧ V y, T.inter_mem U V hU hV, ⟨hUm, hVm⟩, fun w hw hn ⟨hUw, hVw⟩ => by
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact hnVz hVw
            · exact hrest w hw' hn hUw⟩
    rcases hbuild (List.finRange N) with ⟨Um, hUm_B, hUm_m, hUm_sub⟩
    have hfix := (F4TOP_dInf_punto_fijo_maximo T (fun _ => True)).1 m |>.mp hm
    rcases hfix.2 Um hUm_B hUm_m with ⟨y, hUmy, hy_inf, hne⟩
    have hmy : spec m y := Classical.byContradiction fun hn => hUm_sub y (List.mem_finRange y) hn hUmy
    have hsub : ∀ z ∈ List.finRange N, spec y z → spec m z := fun z _ hyz U hU hUm => hyz U hU (hmy U hU hUm)
    have hnot_ym : ¬ spec y m := by
      intro hym
      rcases hT0 m y (fun heq => hne heq.symm) with ⟨U, hU, ⟨hUm, hnUy⟩ | ⟨hnUm, hUy⟩⟩
      · exact hnUy (hmy U hU hUm)
      · exact hnUm (hym U hU hUy)
    have hlt : rank y < rank m :=
      contar_lt_de_sub_estricto (List.finRange N) hsub (List.mem_finRange m)
        (fun _ _ h => h) hnot_ym
    have hle : rank m ≤ rank y := hmin y hy_inf
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hle)
  refine ⟨?_, hT0_vacio⟩
  intro T x hx
  have hfix := (F4TOP_dInf_punto_fijo_maximo T (fun _ => True)).1 x |>.mp hx
  rcases hfix.2 (fun _ => True) T.univ_mem trivial with ⟨y, _, _, hne⟩
  exact hne (Subsingleton.elim y x)

/-- En `F6-KR`, para `N = 1` no existe `j ≠ 0`, luego `diag_KR 1 S` refuta `S` solo con `R1`. -/
theorem Bateria_F6KR_C6_fallo_n1 (S : Formula) :
    Prov (fun φ => φ = diag_KR 1 S) rSoloR1 [] S.neg := by
  let Γ : Formula → Prop := fun φ => φ = diag_KR 1 S
  apply Prov.impI
  have hRhs : Prov Γ rSoloR1 [S] (rhs_KR 1 S) :=
    .impE (Prov.ax (Γ := Γ) rfl).iffEL (.hyp List.mem_cons_self)
  have hE0 : Prov Γ rSoloR1 [S] (E_f 0) :=
    .impE hRhs.andEL.andEL (.impI (.botE (.hyp List.mem_cons_self)))
  have hstep : Prov Γ rSoloR1 [] (S.imp ((no_antes_f 0).imp (E_f 0))) := by
    apply Prov.impI
    apply Prov.impI
    have hRhs' : Prov Γ rSoloR1 [no_antes_f 0, S] (rhs_KR 1 S) :=
      .impE (Prov.ax (Γ := Γ) rfl).iffEL (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
    exact .impE hRhs'.andEL.andEL (.impI (.botE (.hyp List.mem_cons_self)))
  have hPr : Prov Γ rSoloR1 [S] (Pr_TS S ((no_antes_f 0).imp (E_f 0))) :=
    .r1 rfl hstep
  have hmem :
      (((Pr_TS S ((no_antes_f 0).imp (E_f 0))).and
        (conj_lista (((List.range 1).filter (· ≠ 0)).map (fun j =>
          (Pr_TS S ((no_antes_f 0).imp (E_f j))).neg)))).imp (E_f 0).neg) ∈
      (List.range 1).map (fun i =>
        ((Pr_TS S ((no_antes_f i).imp (E_f i))).and
          (conj_lista (((List.range 1).filter (· ≠ i)).map (fun j =>
            (Pr_TS S ((no_antes_f i).imp (E_f j))).neg)))).imp (E_f i).neg) :=
    List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩
  have himp := Prov.conj_lista_mem hmem hRhs.andER
  have hnE0 : Prov Γ rSoloR1 [S] (E_f 0).neg :=
    .impE himp (hPr.andI .topI)
  exact .impE hnE0 hE0

/-- Modelo de 1 día `M_SEP1` para `F7-RAM` en `C6`. -/
def beth1 : BethModel where
  Node := Unit
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ := trivial
  root := ()
  root_le _ := trivial
  val _ p := p = 1
  val_mono _ hv := hv

def M_SEP1 : BethKripkeModel where
  World := Unit
  rel _ _ := True
  beth _ := beth1

/--
**`F7-RAM`, `C6` (constructivo, sin `Classical.choice`):**
en todo modelo Beth–Kripke reflexivo falla `K(p_1 ∧ ¬K p_1)`, y en `M_SEP1` falla `p_1 ∧ ¬K p_1`.
-/
theorem Bateria_F7RAM_C6_fallo_n1 :
    (∀ (M : BethKripkeModel) (s : M.World), M.rel s s →
      ¬ satM M s (.know (.and p1 (.neg (.know p1))))) ∧
    ¬ satM M_SEP1 () (.and p1 (.neg (.know p1))) := by
  refine ⟨?_, ?_⟩
  · intro M s hrefl hK
    have h1 : forces M (.and p1 (.neg (.know p1))) (todoVivo M) s (M.beth s).root :=
      hK s hrefl trivial (M.beth s).root trivial
    exact h1.2 (M.beth s).root trivial ((M.beth s).le_refl _) (fun t hst _ β _ =>
      (hK t hst trivial β trivial).1)
  · intro ⟨_, hnegK⟩
    apply hnegK () trivial trivial
    intro _ _ _ _ _ C hC
    exact ⟨(), hC.1, trivial, rfl⟩

/-! ## 4. `C7`: Baraja de Ayer (`L = D`, sin mundo `wnone`) -/

/-- `F2-Q` en `C7` (`W = Fin N`, `∀ w, E_exacto w`, `S5 + Obs + Ret`): `Anuncio` vale y `K_Anuncio` falla. -/
theorem Bateria_F2Q_C7_baraja (N : Nat) (hN2 : 2 ≤ N) :
    let hN : 0 < N := by omega
    let M : Modelo (Fin N) N :=
      { E := fun d w => d = w
        R := fun t w v => (w.val < t.val ∧ v = w) ∨ (t.val ≤ w.val ∧ t.val ≤ v.val) }
    M.T_global ∧ M.D_global ∧ Sym_global M ∧ M.KK_global ∧ M.Obs_global ∧ M.Ret_global ∧
    (∀ w : Fin N, M.E_exacto w) ∧
    (∀ d : Fin N, d.val < N - 1 → M.Anuncio d ∧ ¬ M.K_Anuncio hN d) := by
  intro hN M
  have hT : M.T_global := fun t w => by
    by_cases h : w.val < t.val
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨by omega, by omega⟩
  have hD : M.D_global := fun t w => ⟨w, hT t w⟩
  have hSym : Sym_global M := fun t w v h => by
    rcases h with ⟨hlt, rfl⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hlt, rfl⟩
    · exact Or.inr ⟨h2, h1⟩
  have hKK : M.KK_global := fun t w u v h1 h2 => by
    rcases h1 with ⟨hlt, rfl⟩ | ⟨hw, hu⟩
    · exact h2
    · rcases h2 with ⟨hlt, _⟩ | ⟨_, hv⟩
      · omega
      · exact Or.inr ⟨hw, hv⟩
  have hObs : M.Obs_global := fun t w hprev v hwv j hj => by
    rcases hwv with ⟨_, rfl⟩ | ⟨_, hv⟩
    · exact hprev j hj
    · intro heq; change j = v at heq; subst heq; omega
  have hRet : M.Ret_global := fun r t hrt w v h => by
    rcases h with ⟨hlt, hvw⟩ | ⟨hw, hv⟩
    · subst hvw; exact hT r v
    · exact Or.inr ⟨by omega, by omega⟩
  have hEx : ∀ w : Fin N, M.E_exacto w := fun w =>
    ⟨⟨w, rfl⟩, fun d1 d2 h1 h2 => h1.trans h2.symm⟩
  refine ⟨hT, hD, hSym, hKK, hObs, hRet, hEx, fun d hd => ⟨⟨hEx d, ?_⟩, ?_⟩⟩
  · intro d' hEq hK
    have hEq' : d' = d := hEq; subst hEq'
    have hlast : M.R d' d' ⟨N - 1, by omega⟩ := Or.inr ⟨Nat.le_refl _, by change d'.val ≤ N - 1; have := d'.isLt; omega⟩
    have := hK ⟨N - 1, by omega⟩ hlast
    change d' = ⟨N - 1, by omega⟩ at this
    have := congrArg Fin.val this; change d'.val = N - 1 at this; omega
  · intro hKA
    exact choque_general_T M hN d hKA hObs hRet (fun u v h1 h2 => hKK ⟨0, hN⟩ d u v h1 h2) (hT ⟨0, hN⟩ d)

/-- `F2-BC (A5c)` / `F3-WS` en `C7` (`W = Fin N`, `N ≥ 3`, sin `wnone`). -/
theorem Bateria_F2BC_F3WS_C7_baraja (N : Nat) (hN3 : 3 ≤ N) :
    let hN : 0 < N := by omega
    let M : Modelo (Fin N) N :=
      { E := fun d w => d = w
        R := fun t w v =>
          if t.val = 0 then v.val < N - 1 ∨ w.val = N - 1
          else (w.val < t.val ∧ v = w) ∨ (t.val ≤ w.val ∧ t.val ≤ v.val) }
    M.T_global ∧ M.D_global ∧ M.KK_global ∧ M.Obs_global ∧ A5c_global M ∧
    (∀ w : Fin N, M.E_exacto w) ∧
    (∀ d : Fin N, d.val < N - 1 → M.Anuncio d ∧ M.K_Anuncio hN d) := by
  intro hN M
  have hT : M.T_global := fun t w => by
    change (if t.val = 0 then _ else _)
    by_cases ht : t.val = 0
    · simp only [ht, ↓reduceIte]
      by_cases hw : w.val < N - 1
      · exact Or.inl hw
      · exact Or.inr (by have := w.isLt; omega)
    · simp only [ht, ↓reduceIte]
      by_cases hw : w.val < t.val
      · exact Or.inl ⟨hw, trivial⟩
      · exact Or.inr ⟨Nat.le_of_not_lt hw, Nat.le_of_not_lt hw⟩
  have hD : M.D_global := fun t w => ⟨w, hT t w⟩
  have hKK : M.KK_global := fun t w u v h1 h2 => by
    change (if t.val = 0 then _ else _) at h1 h2 ⊢
    by_cases ht : t.val = 0
    · simp only [ht, ↓reduceIte] at h1 h2 ⊢
      rcases h1 with hu | hw
      · rcases h2 with hv | heq
        · exact Or.inl hv
        · omega
      · exact Or.inr hw
    · simp only [ht, ↓reduceIte] at h1 h2 ⊢
      rcases h1 with ⟨_, rfl⟩ | ⟨hw, hu⟩
      · exact h2
      · rcases h2 with ⟨hlt, _⟩ | ⟨_, hv⟩
        · omega
        · exact Or.inr ⟨hw, hv⟩
  have hObs : M.Obs_global := fun t w hprev v hwv j hj => by
    change (if t.val = 0 then _ else _) at hwv
    by_cases ht : t.val = 0
    · omega
    · simp only [ht, ↓reduceIte] at hwv
      rcases hwv with ⟨_, rfl⟩ | ⟨_, hv⟩
      · exact hprev j hj
      · intro heq; change j = v at heq; subst heq; omega
  have hA5c : A5c_global M := fun r t hrt w => (F2BC_A5c_correspondencia M r t w).mpr <| by
    by_cases hr : r.val = 0
    · by_cases hw : w.val < N - 1
      · refine ⟨⟨0, hN⟩, ?_, ?_⟩
        · change (if r.val = 0 then _ else _)
          simp only [hr, ↓reduceIte]
          exact Or.inl (show (0 : Nat) < N - 1 by omega)
        · intro v htv
          change (if t.val = 0 then _ else _) at htv
          have htne : t.val ≠ 0 := by omega
          simp only [htne, ↓reduceIte] at htv
          rcases htv with ⟨_, rfl⟩ | ⟨ht0, _⟩
          · change (if r.val = 0 then _ else _)
            simp only [hr, ↓reduceIte]
            exact Or.inl (show (0 : Nat) < N - 1 by omega)
          · change t.val ≤ 0 at ht0; omega
      · refine ⟨w, hT r w, fun v _ => ?_⟩
        change (if r.val = 0 then _ else _)
        simp only [hr, ↓reduceIte]
        exact Or.inr (by have := w.isLt; omega)
    · refine ⟨w, hT r w, fun v htv => ?_⟩
      change (if t.val = 0 then _ else _) at htv
      have htne : t.val ≠ 0 := by omega
      simp only [htne, ↓reduceIte] at htv
      change (if r.val = 0 then _ else _)
      simp only [hr, ↓reduceIte]
      rcases htv with ⟨_, hvw⟩ | ⟨htw, htv'⟩
      · subst hvw
        by_cases hvr : v.val < r.val
        · exact Or.inl ⟨hvr, rfl⟩
        · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
  have hEx : ∀ w : Fin N, M.E_exacto w := fun w =>
    ⟨⟨w, rfl⟩, fun d1 d2 h1 h2 => h1.trans h2.symm⟩
  have hAn : ∀ d : Fin N, d.val < N - 1 → M.Anuncio d := fun d hd =>
    ⟨hEx d, fun d' hEq hK => by
      have hEq' : d' = d := hEq; subst hEq'
      by_cases hd0 : d'.val = 0
      · have hR : M.R d' d' ⟨1, by omega⟩ := by
          change (if d'.val = 0 then _ else _)
          simp only [hd0, ↓reduceIte]
          exact Or.inl (by omega)
        have := hK ⟨1, by omega⟩ hR
        have := congrArg Fin.val this; change d'.val = 1 at this; omega
      · have hR : M.R d' d' ⟨N - 1, by omega⟩ := by
          change (if d'.val = 0 then _ else _)
          simp only [hd0, ↓reduceIte]
          exact Or.inr ⟨by omega, by omega⟩
        have := hK ⟨N - 1, by omega⟩ hR
        have := congrArg Fin.val this; change d'.val = N - 1 at this; omega⟩
  refine ⟨hT, hD, hKK, hObs, hA5c, hEx, fun d hd => ⟨hAn d hd, fun v hv => ?_⟩⟩
  change v.val < N - 1 ∨ d.val = N - 1 at hv
  rcases hv with hvlt | hdeq
  · exact hAn v hvlt
  · omega

/-- `F3-KB` en `C7` (`ModeloPlaus (Fin N) N`, sin `wnone`). -/
theorem Bateria_F3KB_C7_baraja (N : Nat) (hN2 : 2 ≤ N) :
    let hN : 0 < N := by omega
    let M : ModeloPlaus (Fin N) N :=
      { E := fun d w => d = w
        rank := fun w => if w.val < N - 1 then 0 else 1 }
    (∀ w : Fin N, M.aModeloK.E_exacto w) ∧
    (∀ d : Fin N, d.val < N - 1 →
      M.aModeloK.Anuncio d ∧ M.aModeloB.K ⟨0, hN⟩ M.aModeloK.Anuncio d) := by
  intro hN M
  have hEx : ∀ w : Fin N, M.aModeloK.E_exacto w := fun w =>
    ⟨⟨w, rfl⟩, fun d1 d2 h1 h2 => h1.trans h2.symm⟩
  have hAn : ∀ d : Fin N, d.val < N - 1 → M.aModeloK.Anuncio d := fun d hd =>
    ⟨hEx d, fun d' hEq hK => by
      have hEq' : d' = d := hEq; subst hEq'
      have hR : M.R_K d' d' ⟨N - 1, by omega⟩ := fun j hj => by
        change j = d' ↔ j = ⟨N - 1, by omega⟩
        constructor <;> intro h
        · have hv : j.val = d'.val := congrArg Fin.val h; omega
        · have hv : j.val = N - 1 := congrArg Fin.val h; have := d'.isLt; omega
      have := hK ⟨N - 1, by omega⟩ hR
      have := congrArg Fin.val this; change d'.val = N - 1 at this; omega⟩
  refine ⟨hEx, fun d hd => ⟨hAn d hd, fun v hv => ?_⟩⟩
  have hmin := hv.2 d (fun _ hj => by omega)
  change (if v.val < N - 1 then 0 else 1) ≤ (if d.val < N - 1 then 0 else 1) at hmin
  by_cases hvv : v.val < N - 1
  · exact hAn v hvv
  · simp only [hvv, hd, ↓reduceIte] at hmin; omega

/-- `F6-DZ` en `C7` (`m_S5_D N` sobre `W = Fin N`, sin `none_run`). -/
theorem Bateria_F6DZ_C7_baraja (N : Nat) (hN2 : 2 ≤ N) :
    let M : ModeloS5DZ (Fin N) N :=
      { R := fun _ _ => True
        refl := fun _ => trivial
        symm := fun _ _ _ => trivial
        trans := fun _ _ _ _ _ => trivial
        run := fun d => ⟨d.val, by omega⟩ }
    (∀ d : Fin N, d.val < N - 1 → sigma_S5 M d) ∧
    (∀ w : Fin N, Dia M (sigma_S5 M) w ∧ Box M (Dia M (sigma_S5 M)) w) := by
  intro M
  have hsig : ∀ d : Fin N, d.val < N - 1 → sigma_S5 M d := fun d hd =>
    ⟨d.isLt, fun hB => by
      have := hB ⟨N - 1, by omega⟩ trivial
      change N - 1 ≤ d.val at this; omega⟩
  refine ⟨hsig, fun _ => ⟨⟨⟨0, by omega⟩, trivial, hsig ⟨0, by omega⟩ (show 0 < N - 1 by omega)⟩,
    fun _ _ => ⟨⟨0, by omega⟩, trivial, hsig ⟨0, by omega⟩ (show 0 < N - 1 by omega)⟩⟩⟩

/-! ## 5. `C8`: Estudiante designado sincrónico (`F3-KB` en dos niveles) -/

/--
En `C8`, el modelo sincrónico de 2 agentes con `Ka, Kb` en `S5` y `Ba, Bb` en `KD45`
(plausibilidad: `rank 0 = {0}`, `rank 1 = {1}`, donde `0` es `p1` y `1` es `p2`)
satisface `AnuncioChow_K 0`, `Bb AnuncioChow_K 0` y `Ba (Bb AnuncioChow_K) 0`.
-/
theorem Bateria_F3KB_C8_dos_niveles :
    let M : Modelo2A (Fin 2) :=
      { P1 := fun w => w = 0
        P2 := fun w => w = 1
        Ra := fun _ _ => True
        Rb := fun w v => (w = 0 ∧ v = 0) ∨ (w = 1 ∧ v = 1) }
    let RBb : Fin 2 → Fin 2 → Prop := fun _ v => v = 0
    let RBa : Fin 2 → Fin 2 → Prop := fun _ v => v = 0
    let AnK : Fin 2 → Prop := fun w =>
      ((M.P1 w ∧ ¬ M.P2 w) ∨ (¬ M.P1 w ∧ M.P2 w)) ∧
      (M.P1 w → ¬ M.Ka M.P1 w) ∧ (M.P2 w → ¬ M.Kb M.P2 w)
    (∀ w v, M.P2 w → M.Rb w v → ¬ M.P1 v) ∧
    (∀ w, RBa w 0) ∧ (∀ w, RBb w 0) ∧
    AnK 0 ∧
    (∀ v, RBb 0 v → AnK v) ∧
    (∀ u, RBa 0 u → ∀ v, RBb u v → AnK v) := by
  intro M RBb RBa AnK
  have hAn0 : AnK 0 :=
    ⟨Or.inl ⟨rfl, (fun h => by change (0 : Fin 2) = 1 at h; cases h)⟩,
     ⟨(fun _ hKa => by have h1 : (1 : Fin 2) = 0 := hKa 1 trivial; cases h1),
      (fun h => by change (0 : Fin 2) = 1 at h; cases h)⟩⟩
  refine ⟨fun w v hw hR h1 => ?_, fun _ => rfl, fun _ => rfl, hAn0,
    fun v hv => by rw [hv]; exact hAn0,
    fun _ _ v hv => by rw [hv]; exact hAn0⟩
  change w = 1 at hw; change v = 0 at h1
  rcases hR with ⟨h, _⟩ | ⟨_, hv⟩
  · rw [hw] at h; cases h
  · rw [hv] at h1; cases h1

/-! ## 6. `C9`: Examen sorpresa condicional (`E → S_cond`) -/

/-- Sorpresa condicional: si hay examen el día `d`, no se sabe `E → E_d` en la víspera. -/
def S_cond {W : Type} {N : Nat} (M : Modelo W N) (w : W) : Prop :=
  ∀ d : Fin N, M.E d w → ¬ M.K d (fun v => M.E_exacto v → M.E d v) w

def AnuncioCond {W : Type} {N : Nat} (M : Modelo W N) (w : W) : Prop :=
  M.E_exacto w → S_cond M w

def K_AnuncioCond {W : Type} {N : Nat} (M : Modelo W N) (hN : 0 < N) (w0 : W) : Prop :=
  M.K ⟨0, hN⟩ (AnuncioCond M) w0

/-- Choque general del núcleo para `C9`: con `Obs, Ret, KK, T` y `K_0 AnuncioCond`, se excluye `E_exacto`. -/
theorem Bateria_C9_choque_nucleo {W : Type} {N : Nat} (M : Modelo W N) (hN : 0 < N) (w0 : W)
    (hKA : K_AnuncioCond M hN w0) (hObs : M.Obs_global) (hRet : M.Ret_global)
    (hKK : M.KK_w0_t0 hN w0) (hT : M.T_w0_t0 hN w0) :
    ¬ M.E_exacto w0 := by
  have hElim : ∀ (k : Nat) (v : W), M.R ⟨0, hN⟩ w0 v →
      ∀ d : Fin N, N - k ≤ d.val → M.E_exacto v → ¬ M.E d v := by
    intro k
    induction k with
    | zero => intro _ _ d hd _ _; have := d.isLt; omega
    | succ k ih =>
      intro v hw0v d hd hEv hEdv
      have hprev : ∀ j : Fin N, j.val < d.val → ¬ M.E j v := fun j hj hEj => by
        have := hEv.2 j d hEj hEdv
        subst this; omega
      apply hKA v hw0v hEv d hEdv
      intro u hdvu hEu
      have hw0u : M.R ⟨0, hN⟩ w0 u := by
        by_cases hd0 : d.val = 0
        · have : d = ⟨0, hN⟩ := Fin.ext hd0; subst this; exact hKK v u hw0v hdvu
        · exact hKK v u hw0v (hRet ⟨0, hN⟩ d (show (0 : Nat) < d.val by omega) v u hdvu)
      have hno_lt : ∀ j : Fin N, j.val < d.val → ¬ M.E j u := hObs d v hprev u hdvu
      rcases hEu.1 with ⟨d', hEd'u⟩
      by_cases h1 : d'.val < d.val
      · exact False.elim (hno_lt d' h1 hEd'u)
      · by_cases h2 : d'.val = d.val
        · have : d' = d := Fin.ext h2; subst this; exact hEd'u
        · exact False.elim (ih u hw0u d' (by omega) hEu hEd'u)
  intro hEw0
  rcases hEw0.1 with ⟨d, hEd⟩
  exact hElim N w0 hT d (by omega) hEw0 hEd

/-- `F2-Q` en `C9` (`m_F2Q N`, `N ≥ 2`): `E_exacto` y `AnuncioCond` valen, pero `¬K_0 AnuncioCond`. -/
theorem Bateria_F2Q_C9_condicional (N : Nat) (hN2 : 2 ≤ N) :
    let hN : 0 < N := by omega
    ∀ d : Fin N, d.val < N - 1 →
      let wd : Fin (N + 1) := ⟨d.val, by omega⟩
      (m_F2Q N).E_exacto wd ∧ AnuncioCond (m_F2Q N) wd ∧ ¬ K_AnuncioCond (m_F2Q N) hN wd := by
  intro hN d hd wd
  have hEx : (m_F2Q N).E_exacto wd :=
    ⟨⟨d, rfl⟩, fun d1 d2 h1 h2 => Fin.ext (h1.symm.trans h2)⟩
  have hprop := F2Q_modelo_S5 N hN
  refine ⟨hEx, fun _ d' hEq hK => ?_, fun hKA =>
    Bateria_C9_choque_nucleo (m_F2Q N) hN wd hKA hprop.2.2.2.2.1 hprop.2.2.2.2.2.1
      (fun u v h1 h2 => hprop.2.2.2.1 ⟨0, hN⟩ wd u v h1 h2) (hprop.1 ⟨0, hN⟩ wd) hEx⟩
  have hdeq : d' = d := Fin.ext hEq.symm; subst hdeq
  have hlast : (m_F2Q N).R d' wd ⟨N - 1, by omega⟩ := Or.inr ⟨Nat.le_refl _, by change d'.val ≤ N - 1; have := d'.isLt; omega⟩
  have hElast : (m_F2Q N).E_exacto ⟨N - 1, by omega⟩ :=
    ⟨⟨⟨N - 1, by omega⟩, rfl⟩, fun d1 d2 h1 h2 => Fin.ext (h1.symm.trans h2)⟩
  have := hK ⟨N - 1, by omega⟩ hlast hElast
  change N - 1 = d'.val at this; omega

/--
Modelo testigo de `F2-BC (A5c)` / `F3-WS` para `C9` (`N ≥ 3`, `Fin (N + 1)`):
`R 0` visita `{0..N−2, N}` (excluyendo `N − 1`, donde `AnuncioCond` falla cuando `wnone`
refuta `E_exacto`), preservando `T, D, KK, Obs` y `A5c` globales (enmienda `2026-12-22`).
-/
def m_semana_cond (N : Nat) : Modelo (Fin (N + 1)) N where
  E d w := w.val = d.val
  R t w v :=
    if t.val = 0 then v.val < N - 1 ∨ N - 1 ≤ w.val
    else (w.val < t.val ∧ v = w) ∨ (t.val ≤ w.val ∧ t.val ≤ v.val)

/-- `F2-BC (A5c)` / `F3-WS` en `C9` (`m_semana_cond N`, `N ≥ 3`). -/
theorem Bateria_F2BC_F3WS_C9_condicional (N : Nat) (hN3 : 3 ≤ N) :
    let hN : 0 < N := by omega
    let M := m_semana_cond N
    M.T_global ∧ M.D_global ∧ M.KK_global ∧ M.Obs_global ∧ A5c_global M ∧
    ∀ d : Fin N, d.val < N - 1 →
      let wd : Fin (N + 1) := ⟨d.val, by omega⟩
      M.E_exacto wd ∧ AnuncioCond M wd ∧ K_AnuncioCond M hN wd := by
  intro hN M
  have hT : M.T_global := fun t w => by
    change (if t.val = 0 then _ else _)
    by_cases ht : t.val = 0
    · simp only [ht, ↓reduceIte]
      by_cases hw : w.val < N - 1
      · exact Or.inl hw
      · exact Or.inr (by omega)
    · simp only [ht, ↓reduceIte]
      by_cases hw : w.val < t.val
      · exact Or.inl ⟨hw, trivial⟩
      · exact Or.inr ⟨Nat.le_of_not_lt hw, Nat.le_of_not_lt hw⟩
  have hD : M.D_global := fun t w => ⟨w, hT t w⟩
  have hKK : M.KK_global := fun t w u v h1 h2 => by
    change (if t.val = 0 then _ else _) at h1 h2 ⊢
    by_cases ht : t.val = 0
    · simp only [ht, ↓reduceIte] at h1 h2 ⊢
      rcases h1 with hu | hw
      · rcases h2 with hv | heq
        · exact Or.inl hv
        · omega
      · exact Or.inr hw
    · simp only [ht, ↓reduceIte] at h1 h2 ⊢
      rcases h1 with ⟨_, rfl⟩ | ⟨hw, hu⟩
      · exact h2
      · rcases h2 with ⟨hlt, _⟩ | ⟨_, hv⟩
        · omega
        · exact Or.inr ⟨hw, hv⟩
  have hObs : M.Obs_global := fun t w hprev v hwv j hj => by
    change (if t.val = 0 then _ else _) at hwv
    by_cases ht : t.val = 0
    · omega
    · simp only [ht, ↓reduceIte] at hwv
      rcases hwv with ⟨_, rfl⟩ | ⟨_, hv⟩
      · exact hprev j hj
      · intro heq; change v.val = j.val at heq; omega
  have hA5c : A5c_global M := fun r t hrt w => (F2BC_A5c_correspondencia M r t w).mpr <| by
    by_cases hr : r.val = 0
    · by_cases hw : w.val < N - 1
      · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
        · change (if r.val = 0 then _ else _)
          simp only [hr, ↓reduceIte]
          exact Or.inl (show (0 : Nat) < N - 1 by omega)
        · intro v htv
          change (if t.val = 0 then _ else _) at htv
          have htne : t.val ≠ 0 := by omega
          simp only [htne, ↓reduceIte] at htv
          rcases htv with ⟨_, rfl⟩ | ⟨ht0, _⟩
          · change (if r.val = 0 then _ else _)
            simp only [hr, ↓reduceIte]
            exact Or.inl (show (0 : Nat) < N - 1 by omega)
          · change t.val ≤ 0 at ht0; omega
      · refine ⟨w, hT r w, fun v _ => ?_⟩
        change (if r.val = 0 then _ else _)
        simp only [hr, ↓reduceIte]
        exact Or.inr (by omega)
    · refine ⟨w, hT r w, fun v htv => ?_⟩
      change (if t.val = 0 then _ else _) at htv
      have htne : t.val ≠ 0 := by omega
      simp only [htne, ↓reduceIte] at htv
      change (if r.val = 0 then _ else _)
      simp only [hr, ↓reduceIte]
      rcases htv with ⟨_, hvw⟩ | ⟨htw, htv'⟩
      · subst hvw
        by_cases hvr : v.val < r.val
        · exact Or.inl ⟨hvr, rfl⟩
        · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
  have hEx_of_lt : ∀ v : Fin (N + 1), v.val < N → M.E_exacto v := fun v hv =>
    ⟨⟨⟨v.val, hv⟩, rfl⟩, fun d1 d2 h1 h2 => Fin.ext (h1.symm.trans h2)⟩
  have hCond : ∀ v : Fin (N + 1), v.val < N - 1 → AnuncioCond M v := by
    intro v hv _ d' hEq hK
    have hdeq : d'.val = v.val := hEq.symm
    let w_other : Fin (N + 1) := if d'.val = 0 then ⟨1, by omega⟩ else ⟨N - 1, by omega⟩
    have hw_ne : w_other.val ≠ d'.val := by
      dsimp [w_other]
      by_cases hd0 : d'.val = 0
      · simp [hd0]
      · simp [hd0]; omega
    have hw_lt : w_other.val < N := by
      dsimp [w_other]
      by_cases hd0 : d'.val = 0 <;> simp [hd0] <;> omega
    have hRw : M.R d' v w_other := by
      change (if d'.val = 0 then _ else _)
      by_cases hd0 : d'.val = 0
      · simp only [hd0, ↓reduceIte]
        exact Or.inl (by dsimp [w_other]; simp [hd0]; omega)
      · simp only [hd0, ↓reduceIte]
        exact Or.inr ⟨by omega, by dsimp [w_other]; simp [hd0]; omega⟩
    have hbad := hK w_other hRw (hEx_of_lt w_other hw_lt)
    change w_other.val = d'.val at hbad
    exact hw_ne hbad
  refine ⟨hT, hD, hKK, hObs, hA5c, fun d hd => ?_⟩
  refine ⟨hEx_of_lt ⟨d.val, by omega⟩ d.isLt, hCond ⟨d.val, by omega⟩ hd, fun v hv => ?_⟩
  change v.val < N - 1 ∨ N - 1 ≤ d.val at hv
  rcases hv with hlt | hge
  · exact hCond v hlt
  · omega

/-- `F3-KB` en `C9` (`m_F3KB_derrota N`, `N ≥ 2`, donde `rank 0 = {0..N−2}`). -/
theorem Bateria_F3KB_C9_condicional (N : Nat) (hN2 : 2 ≤ N) :
    let hN : 0 < N := by omega
    let M := m_F3KB_derrota N
    M.aModeloK.E_exacto ⟨0, by omega⟩ ∧
    AnuncioCond M.aModeloK ⟨0, by omega⟩ ∧
    M.aModeloB.K ⟨0, hN⟩ (AnuncioCond M.aModeloK) ⟨0, by omega⟩ := by
  intro hN M
  have hCond : ∀ v : Fin (N + 1), v.val < N - 1 → AnuncioCond M.aModeloK v := by
    intro v hv _ d' hEq hK
    have hdeq : d'.val = v.val := hEq.symm
    let wlast : Fin (N + 1) := ⟨N - 1, by omega⟩
    have hRw : M.R_K d' v wlast := fun j hj => by
      change v.val = j.val ↔ N - 1 = j.val
      constructor <;> intro h <;> omega
    have hElast : M.aModeloK.E_exacto wlast :=
      ⟨⟨⟨N - 1, by omega⟩, rfl⟩, fun d1 d2 h1 h2 => Fin.ext (h1.symm.trans h2)⟩
    have hbad := hK wlast hRw hElast
    change N - 1 = d'.val at hbad
    omega
  have hEx0 : M.aModeloK.E_exacto ⟨0, by omega⟩ :=
    ⟨⟨⟨0, hN⟩, rfl⟩, fun d1 d2 h1 h2 => Fin.ext (h1.symm.trans h2)⟩
  refine ⟨hEx0, hCond ⟨0, by omega⟩ (by change 0 < N - 1; omega), fun v hv => ?_⟩
  have hmin := hv.2 ⟨0, by omega⟩ (fun _ hj => False.elim (Nat.not_lt_zero _ hj))
  change (if v.val < N - 1 then 0 else 1) ≤ (if 0 < N - 1 then 0 else 1) at hmin
  by_cases hvv : v.val < N - 1
  · exact hCond v hvv
  · simp only [hvv, show 0 < N - 1 by omega, ↓reduceIte] at hmin; omega

/-- `F5-KK` en `C9` (`m_margen N`, `N ≥ 3`). -/
theorem Bateria_F5KK_C9_condicional (N : Nat) (hN3 : 3 ≤ N) :
    let hN : 0 < N := by omega
    (m_margen N).E_exacto ⟨0, hN⟩ ∧
    AnuncioCond (m_margen N) ⟨0, hN⟩ ∧
    K_AnuncioCond (m_margen N) hN ⟨0, hN⟩ := by
  intro hN
  have hCond : ∀ w : Fin N, w.val < N - 1 → AnuncioCond (m_margen N) w := by
    intro w hw _ d' hEq hK
    have hEq' : w = d' := hEq
    subst hEq'
    let w_next : Fin N := ⟨w.val + 1, by omega⟩
    have hRw : (m_margen N).R w w w_next :=
      Or.inr ⟨Nat.le_refl _, by dsimp [w_next]; omega, by dsimp [w_next]; omega, by dsimp [w_next]; omega⟩
    have hEnext : (m_margen N).E_exacto w_next :=
      ⟨⟨w_next, rfl⟩, fun d1 d2 h1 h2 => h1.symm.trans h2⟩
    have hbad := hK w_next hRw hEnext
    have hval := congrArg Fin.val hbad
    change w.val + 1 = w.val at hval; omega
  have hEx0 : (m_margen N).E_exacto ⟨0, hN⟩ :=
    ⟨⟨⟨0, hN⟩, rfl⟩, fun d1 d2 h1 h2 => h1.symm.trans h2⟩
  refine ⟨hEx0, hCond ⟨0, hN⟩ (by change 0 < N - 1; omega), fun v hv => ?_⟩
  have hlt : v.val ≤ 1 := by
    rcases hv with ⟨h, _⟩ | ⟨_, _, _, h⟩ <;> omega
  exact hCond v (by omega)

/-- Lado derecho condicional de `F1-FB` (`E → S_cond` autorreferencial). -/
def rhs_FB_cond (N : Nat) (S : Formula) : Formula :=
  conj_lista ((List.range N).map (fun d =>
    (E_f d).imp (Pr (((S.and (E_unico_f N)).and (no_antes_f d)).imp (E_f d))).neg))

def diag_FB_cond (N : Nat) (S : Formula) : Formula := S.iff (rhs_FB_cond N S)

/-- `F1-FB` en `C9` (`∀ N ≥ 1`): el anuncio condicional autorreferencial refuta `E_unico_f N` solo con `R1`. -/
theorem Bateria_F1FB_C9_condicional_refuta_E (N : Nat) (S : Formula) :
    Prov (fun φ => φ = diag_FB_cond N S) rSoloR1 [] (S.imp (E_unico_f N).neg) := by
  let Γ : Formula → Prop := fun φ => φ = diag_FB_cond N S
  have hDiag : ∀ Δ, Prov Γ rSoloR1 Δ (diag_FB_cond N S) := fun _ => .ax rfl
  have hElim : ∀ k : Nat, ∀ d : Nat, d < N → N - k ≤ d →
      Prov Γ rSoloR1 [] ((S.and (E_unico_f N)).imp (E_f d).neg) := by
    intro k
    induction k with
    | zero => intro _ _ h; omega
    | succ k ih =>
      intro d hd hge
      have hStep : Prov Γ rSoloR1 [] (((S.and (E_unico_f N)).and (no_antes_f d)).imp (E_f d)) := by
        apply Prov.impI
        let hyp0 := (S.and (E_unico_f N)).and (no_antes_f d)
        have hSE : Prov Γ rSoloR1 [hyp0] (S.and (E_unico_f N)) := (Prov.hyp List.mem_cons_self).andEL
        have hna : Prov Γ rSoloR1 [hyp0] (no_antes_f d) := (Prov.hyp List.mem_cons_self).andER
        have hdisj : Prov Γ rSoloR1 [hyp0] (disj_hasta N) := hSE.andER.andEL
        have haux : ∀ m : Nat, m ≤ N → Prov Γ rSoloR1 [hyp0] ((disj_hasta m).imp (E_f d)) := by
          intro m
          induction m with
          | zero => intro _; exact .impI (.botE (.hyp List.mem_cons_self))
          | succ m ihm =>
            intro hm
            apply Prov.impI
            apply Prov.orE (.hyp List.mem_cons_self)
            · exact .impE ((ihm (by omega)).weaken (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
                          (.hyp List.mem_cons_self)
            · by_cases hlt : m < d
              · exact .botE (.impE ((Prov.no_antes_mem hlt hna).weaken (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
                                   (.hyp List.mem_cons_self))
              · by_cases heq : m = d
                · subst heq; exact .hyp List.mem_cons_self
                · have hnm : Prov Γ rSoloR1 [hyp0] (E_f m).neg :=
                    .impE ((ih m (by omega) (by omega)).weaken (fun _ hx => nomatch hx)) hSE
                  exact .botE (.impE (hnm.weaken (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
                                     (.hyp List.mem_cons_self))
        exact .impE (haux N (Nat.le_refl N)) hdisj
      have hPr := Prov.r1 (i := ()) (Δ := [S.and (E_unico_f N)]) rfl hStep
      apply Prov.impI
      have hRhs : Prov Γ rSoloR1 [S.and (E_unico_f N)] (rhs_FB_cond N S) :=
        .impE (hDiag _).iffEL (Prov.hyp List.mem_cons_self).andEL
      have hmem :
          ((E_f d).imp (Pr (((S.and (E_unico_f N)).and (no_antes_f d)).imp (E_f d))).neg) ∈
          (List.range N).map (fun j =>
            (E_f j).imp (Pr (((S.and (E_unico_f N)).and (no_antes_f j)).imp (E_f j))).neg) :=
        List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩
      have himp := Prov.conj_lista_mem hmem hRhs
      exact .impI (.impE (.impE (himp.weaken (fun _ hx => List.mem_cons_of_mem _ hx))
                                (.hyp List.mem_cons_self))
                         (hPr.weaken (fun _ hx => List.mem_cons_of_mem _ hx)))
  apply Prov.impI
  apply Prov.impI
  have hSE : Prov Γ rSoloR1 [E_unico_f N, S] (S.and (E_unico_f N)) :=
    (Prov.hyp (List.mem_cons_of_mem _ List.mem_cons_self)).andI (.hyp List.mem_cons_self)
  have hkill : ∀ m : Nat, m ≤ N → Prov Γ rSoloR1 [E_unico_f N, S] (disj_hasta m).neg := by
    intro m
    induction m with
    | zero => intro _; exact .impI (.hyp List.mem_cons_self)
    | succ m ih =>
      intro hm
      apply Prov.impI
      apply Prov.orE (.hyp List.mem_cons_self)
      · exact .impE ((ih (by omega)).weaken (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
                    (.hyp List.mem_cons_self)
      · have hnm : Prov Γ rSoloR1 [E_unico_f N, S] (E_f m).neg :=
          .impE ((hElim N m (by omega) (by omega)).weaken (fun _ hx => nomatch hx)) hSE
        exact .impE (hnm.weaken (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
                    (.hyp List.mem_cons_self)
  exact .impE (hkill N (Nat.le_refl N)) (Prov.hyp List.mem_cons_self).andEL

/-- `F1-KM` (`D3` condicional, 2 días): `D3_cond` + `B1c–B4c` refuta `M ⊻ T`. -/
def E2_km : FormulaKM := (M_km.and T_km.neg).or (M_km.neg.and T_km)

def diag_D3_cond : FormulaKM :=
  D3_km.iff (E2_km.imp
    (((M_km.and T_km.neg).and (Form.box .ks ((D3_km.and E2_km).imp M_km)).neg).or
     ((M_km.neg.and T_km).and (Form.box .km ((D3_km.and E2_km).imp T_km)).neg)))

def B2_km_c : FormulaKM :=
  ((Form.box .pr (M_km.neg.imp ((D3_km.and E2_km).imp T_km))).and (Form.box .km M_km.neg)).imp
    (Form.box .km ((D3_km.and E2_km).imp T_km))

def B3_km_c : FormulaKM := Form.box .ks (B1_km.and B2_km_c)

def B4_km_c : FormulaKM :=
  ((Form.box .pr ((B1_km.and B2_km_c).imp ((D3_km.and E2_km).imp M_km))).and
   (Form.box .ks (B1_km.and B2_km_c))).imp
    (Form.box .ks ((D3_km.and E2_km).imp M_km))

theorem Bateria_F1KM_C9_condicional_refuta_E :
    Prov (fun φ => φ = diag_D3_cond) rSoloR1 []
      (((B1_km.and B2_km_c).and (B3_km_c.and B4_km_c)).imp (D3_km.imp E2_km.neg)) := by
  let Γ : FormulaKM → Prop := fun φ => φ = diag_D3_cond
  have h1 : Prov Γ rSoloR1 [] (M_km.neg.imp ((D3_km.and E2_km).imp T_km)) := by
    apply Prov.impI; apply Prov.impI
    have hE2 : Prov Γ rSoloR1 [D3_km.and E2_km, M_km.neg] E2_km := (Prov.hyp List.mem_cons_self).andER
    apply Prov.orE hE2
    · exact .botE (.impE (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                         (Prov.hyp List.mem_cons_self).andEL)
    · exact (Prov.hyp List.mem_cons_self).andER
  have hPr1 : Prov Γ rSoloR1 [] (Form.box .pr (M_km.neg.imp ((D3_km.and E2_km).imp T_km))) :=
    .r1 rfl h1
  have h2 : Prov Γ rSoloR1 [] ((B1_km.and B2_km_c).imp ((D3_km.and E2_km).imp M_km)) := by
    apply Prov.impI; apply Prov.impI
    have hB12 : Prov Γ rSoloR1 [D3_km.and E2_km, B1_km.and B2_km_c] (B1_km.and B2_km_c) :=
      .hyp (List.mem_cons_of_mem _ List.mem_cons_self)
    have hD3 : Prov Γ rSoloR1 [D3_km.and E2_km, B1_km.and B2_km_c] D3_km :=
      (Prov.hyp List.mem_cons_self).andEL
    have hE2 : Prov Γ rSoloR1 [D3_km.and E2_km, B1_km.and B2_km_c] E2_km :=
      (Prov.hyp List.mem_cons_self).andER
    have hdisj := Prov.impE (Prov.impE (Prov.ax (Γ := Γ) rfl).iffEL hD3) hE2
    apply Prov.orE hdisj
    · exact (Prov.hyp List.mem_cons_self).andEL.andEL
    · apply Prov.botE
      let Δ2 := ((M_km.neg.and T_km).and (Form.box .km ((D3_km.and E2_km).imp T_km)).neg) ::
                [D3_km.and E2_km, B1_km.and B2_km_c]
      have hnM : Prov Γ rSoloR1 Δ2 M_km.neg := (Prov.hyp List.mem_cons_self).andEL.andEL
      have hnkm : Prov Γ rSoloR1 Δ2 (Form.box .km ((D3_km.and E2_km).imp T_km)).neg :=
        (Prov.hyp List.mem_cons_self).andER
      have hkm_nM := Prov.impE (hB12.weaken (fun _ hx => List.mem_cons_of_mem _ hx)).andEL hnM
      have hkm_DT := Prov.impE (hB12.weaken (fun _ hx => List.mem_cons_of_mem _ hx)).andER
        ((hPr1.weaken (fun _ hx => nomatch hx)).andI hkm_nM)
      exact .impE hnkm hkm_DT
  have hPr2 : Prov Γ rSoloR1 [] (Form.box .pr ((B1_km.and B2_km_c).imp ((D3_km.and E2_km).imp M_km))) :=
    .r1 rfl h2
  apply Prov.impI; apply Prov.impI; apply Prov.impI
  let Δ := [E2_km, D3_km, (B1_km.and B2_km_c).and (B3_km_c.and B4_km_c)]
  have hB : Prov Γ rSoloR1 Δ ((B1_km.and B2_km_c).and (B3_km_c.and B4_km_c)) :=
    .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hD3 : Prov Γ rSoloR1 Δ D3_km := .hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  have hE2 : Prov Γ rSoloR1 Δ E2_km := .hyp List.mem_cons_self
  have hks : Prov Γ rSoloR1 Δ (Form.box .ks ((D3_km.and E2_km).imp M_km)) :=
    .impE hB.andER.andER ((hPr2.weaken (fun _ hx => nomatch hx)).andI hB.andER.andEL)
  have hdisj := Prov.impE (Prov.impE (Prov.ax (Γ := Γ) rfl).iffEL hD3) hE2
  apply Prov.orE hdisj
  · exact .impE (Prov.hyp List.mem_cons_self).andER (hks.weaken (fun _ hx => List.mem_cons_of_mem _ hx))
  · let Δ3 := ((M_km.neg.and T_km).and (Form.box .km ((D3_km.and E2_km).imp T_km)).neg) :: Δ
    have hnM : Prov Γ rSoloR1 Δ3 M_km.neg := (Prov.hyp List.mem_cons_self).andEL.andEL
    have hnkm : Prov Γ rSoloR1 Δ3 (Form.box .km ((D3_km.and E2_km).imp T_km)).neg :=
      (Prov.hyp List.mem_cons_self).andER
    have hB12 := (hB.weaken (Δ' := Δ3) (fun _ hx => List.mem_cons_of_mem _ hx)).andEL
    have hkm_nM := Prov.impE hB12.andEL hnM
    have hkm_DT := Prov.impE hB12.andER ((hPr1.weaken (fun _ hx => nomatch hx)).andI hkm_nM)
    exact .impE hnkm hkm_DT

/-- `F1-HM` (`I4'`) en `C9` (`N ≥ 2`): consistente tanto con `¬I1'` como con `I1' ∧ E_d` (`d < N − 1`). -/
theorem Bateria_F1HM_C9_condicional (N : Nat) (hN2 : 2 ≤ N) :
    (evalHM ((I1_HM N).neg.and (I4_HM N (I2_sem N))) (fun _ => false)) ∧
    (∀ d : Fin N, d.val < N - 1 →
      evalHM ((I1_HM N).and (I4_HM N (I2_sem N))) (fun k => decide (k = d.val)) ∧
      evalHM (E_f d.val) (fun k => decide (k = d.val))) := by
  have hconv : ∀ φ (v : Nat → Bool),
      evalHM φ v ↔ evalK (fun _ _ _ => True) (fun n u => u n = true) φ v := by
    intro φ
    induction φ with
    | bot => intro _; exact Iff.rfl
    | atom _ => intro _; exact Iff.rfl
    | imp a b iha ihb => intro v; simp [evalHM, evalK, iha, ihb]
    | box _ a iha =>
      intro _; simp only [evalHM, evalK]
      exact ⟨fun h v' _ => (iha v').mp (h v'), fun h v' => (iha v').mpr (h v' trivial)⟩
  have hI4 := (F1HM_I4_consistente_salvo_ultimo N hN2).2.1
  refine ⟨?_, fun d hd => ⟨(hI4 d hd).1, by simp [evalHM, E_f]⟩⟩
  rw [hconv, evalK_and]
  refine ⟨?_, ?_⟩
  · intro hI1
    have h := evalK_E_unico.mp hI1
    rcases h.1 with ⟨_, _, hfalse⟩; cases hfalse
  · rw [I4_HM, evalK_and]
    refine ⟨?_, ?_⟩
    · intro hC
      exfalso
      apply hC
      intro v' _ hI12
      rw [evalK_and, I1_HM, evalK_E_unico, I2_sem, evalK_no_antes] at hI12
      rcases hI12.1.1 with ⟨j, hj, hvj⟩
      exact hI12.2 j hj hvj
    · intro _
      rw [evalK_conj_lista]
      intro φ hm
      rcases List.mem_map.mp hm with ⟨j, _, rfl⟩
      intro hf
      cases hf

/-- `F6-KR` en `C9` (`N ≥ 2`, `d < N − 1`): `diag_KR_cond` vale en `V_KR_bloqueo` junto con `S, Con, E_d`. -/
def rhs_KR_cond (N : Nat) (S : Formula) : Formula :=
  conj_lista ((List.range N).map (fun i =>
    ((Pr_TS S (((E_unico_f N).and (no_antes_f i)).imp (E_f i))).and
      (conj_lista (((List.range N).filter (· ≠ i)).map (fun j =>
        (Pr_TS S (((E_unico_f N).and (no_antes_f i)).imp (E_f j))).neg)))).imp
      (E_f i).neg))

def diag_KR_cond (N : Nat) (S : Formula) : Formula := S.iff (rhs_KR_cond N S)

theorem Bateria_F6KR_C9_condicional (N : Nat) (hN2 : 2 ≤ N) (d : Fin N) (hd : d.val < N - 1) :
    let S : Formula := .atom (N + 10)
    let V := V_KR_bloqueo N d.val
    (∀ w : Fin 2, evalK Rel_GL2 V (diag_KR_cond N S) w) ∧
    evalK Rel_GL2 V S 0 ∧
    evalK Rel_GL2 V (Con_TS S) 0 ∧
    evalK Rel_GL2 V (E_f d.val) 0 := by
  intro S V
  have hS : ∀ w : Fin 2, evalK Rel_GL2 V S w := fun _ => Or.inl rfl
  have hCon0 : evalK Rel_GL2 V (Con_TS S) 0 := fun hPr => hPr 1 ⟨rfl, rfl⟩ (hS 1)
  have hEd0 : evalK Rel_GL2 V (E_f d.val) 0 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hE1 : evalK Rel_GL2 V (E_unico_f N) 1 := by
    rw [evalK_E_unico]
    refine ⟨⟨N - 1, by omega, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, fun i j _ _ hi hj => ?_⟩
    rcases hi with h1 | ⟨h1, _⟩ | ⟨_, h1⟩ <;> rcases hj with h2 | ⟨h2, _⟩ | ⟨_, h2⟩ <;>
      first | omega | cases h1 | cases h2
  have hdiag : ∀ w : Fin 2, evalK Rel_GL2 V (diag_KR_cond N S) w := by
    intro w
    rw [diag_KR_cond, evalK_iff]
    refine ⟨fun _ => ?_, fun _ => hS w⟩
    rw [rhs_KR_cond, evalK_conj_lista]
    intro φ hmem
    rcases List.mem_map.mp hmem with ⟨i, hi_r, rfl⟩
    have hi : i < N := List.mem_range.mp hi_r
    intro hand hEi
    rcases evalK_and.mp hand with ⟨hPr_ii, hPr_neg⟩
    have hi_val : (w = 0 ∧ i = d.val) ∨ (w = 1 ∧ i = N - 1) := by
      rcases hEi with hbad | ⟨hw, hEq⟩ | ⟨hw, hEq⟩
      · omega
      · exact Or.inl ⟨hw, hEq⟩
      · exact Or.inr ⟨hw, hEq⟩
    rcases hi_val with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- En w = 0, i = d < N - 1: el mundo 1 tiene m = N - 1 y no tiene examen antes de d, luego ¬Pr_TS(E_unico ∧ no_antes d → E_d)
      have hna1 : evalK Rel_GL2 V (no_antes_f d.val) 1 := by
        rw [evalK_no_antes]
        intro j hj hEj
        rcases hEj with h1 | ⟨h1, _⟩ | ⟨_, h1⟩ <;> first | omega | cases h1
      have hEd1 : evalK Rel_GL2 V (E_f d.val) 1 :=
        hPr_ii 1 ⟨rfl, rfl⟩ (hS 1) (evalK_and.mpr ⟨hE1, hna1⟩)
      rcases hEd1 with h1 | ⟨h1, _⟩ | ⟨_, h1⟩ <;> first | omega | cases h1
    · -- En w = 1 no hay sucesores: Pr_TS(E_unico ∧ no_antes (N-1) → E_d) vale vacuamente, contradiciendo hPr_neg
      have hmem_d : (Pr_TS S (((E_unico_f N).and (no_antes_f (N - 1))).imp (E_f d.val))).neg ∈
          ((List.range N).filter (· ≠ N - 1)).map (fun j =>
            (Pr_TS S (((E_unico_f N).and (no_antes_f (N - 1))).imp (E_f j))).neg) :=
        List.mem_map.mpr ⟨d.val, List.mem_filter.mpr ⟨List.mem_range.mpr d.isLt, by simp; omega⟩, rfl⟩
      have hnot := (evalK_conj_lista.mp hPr_neg) _ hmem_d
      apply hnot
      intro u hu
      cases u <;> cases hu.1
  exact ⟨hdiag, hS 0, hCon0, hEd0⟩

/-- `F4-PAL` en `C9` (`Fin (N + 1)`, `N` = sin examen): tras actualizar, sobreviven `{0..N−2, N}`. -/
def paso_PAL_cond (N : Nat) (w : Fin (N + 1)) : Prop :=
  w.val < N → ∀ i : Fin N, i.val ≤ w.val →
    ¬ (∀ v : Fin (N + 1), v.val < N → i.val ≤ v.val → v.val = i.val)

theorem Bateria_F4PAL_C9_condicional (N : Nat) (hN2 : 2 ≤ N) :
    (∀ w : Fin (N + 1), w.val < N - 1 → paso_PAL_cond N w) ∧
    (¬ paso_PAL_cond N ⟨N - 1, by omega⟩) ∧
    paso_PAL_cond N ⟨N, Nat.lt_succ_self N⟩ := by
  refine ⟨?_, ?_, fun h => False.elim (Nat.lt_irrefl N h)⟩
  · intro w hw _ i hi hall
    have hbad : N - 1 = i.val :=
      hall ⟨N - 1, by omega⟩ (show N - 1 < N by omega) (show i.val ≤ N - 1 by have := i.isLt; omega)
    omega
  · intro h
    apply h (show N - 1 < N by omega) ⟨N - 1, by omega⟩ (Nat.le_refl _)
    intro v hv hle; have := v.isLt; change N - 1 ≤ v.val at hle; change v.val = N - 1; omega

/-- `F4-TOP` en `C9`: núcleo perfecto condicional sobre `E = {0, 1} ⊊ Fin 3`. -/
theorem Bateria_F4TOP_C9_condicional :
    let E : Fin 3 → Prop := fun x => x.val < 2
    ∀ x : Fin 3, dInf baseMixto3' E x ↔ E x := by
  intro E x
  constructor
  · intro hx
    exact ((F4TOP_dInf_punto_fijo_maximo baseMixto3' E).1 x |>.mp hx).1
  · intro hE
    refine ⟨E, fun y hy => ⟨hy, fun U hU hUy => ?_⟩, hE⟩
    rcases hU with rfl | rfl | rfl | rfl
    · by_cases hy0 : y.val = 0
      · exact ⟨⟨1, by omega⟩, trivial, (show (1 : Nat) < 2 by omega),
          fun h => by have := congrArg Fin.val h; change 1 = y.val at this; omega⟩
      · exact ⟨⟨0, by omega⟩, trivial, (show (0 : Nat) < 2 by omega),
          fun h => by have := congrArg Fin.val h; change 0 = y.val at this; omega⟩
    · by_cases hy0 : y.val = 0
      · exact ⟨⟨1, by omega⟩, (show (1 : Nat) < 2 by omega), (show (1 : Nat) < 2 by omega),
          fun h => by have := congrArg Fin.val h; change 1 = y.val at this; omega⟩
      · exact ⟨⟨0, by omega⟩, (show (0 : Nat) < 2 by omega), (show (0 : Nat) < 2 by omega),
          fun h => by have := congrArg Fin.val h; change 0 = y.val at this; omega⟩
    · omega
    · exact False.elim hUy

/-- `F6-DZ` en `C9`: `sigma_cond := isDay r → sigma_S5 r` en `m_S5_R N` (`N ≥ 2`). -/
theorem Bateria_F6DZ_C9_condicional (N : Nat) (hN2 : 2 ≤ N) :
    let M := m_S5_R N
    let sigma_cond : Run N → Prop := fun r => isDay (M.run r) → sigma_S5 M r
    (∀ d : Fin N, d.val < N - 1 → sigma_cond ⟨d.val, by omega⟩) ∧
    (∀ w : Run N, Dia M sigma_cond w ∧ Box M (Dia M sigma_cond) w) := by
  intro M sigma_cond
  have hsig : ∀ d : Fin N, d.val < N - 1 → sigma_cond ⟨d.val, by omega⟩ := fun d hd _ =>
    ⟨d.isLt, fun hB => by
      have := hB ⟨N - 1, by omega⟩ trivial
      change N - 1 ≤ d.val at this; omega⟩
  refine ⟨hsig, fun _ => ⟨⟨⟨0, by omega⟩, trivial, hsig ⟨0, by omega⟩ (show (0 : Nat) < N - 1 by omega)⟩,
    fun _ _ => ⟨⟨0, by omega⟩, trivial, hsig ⟨0, by omega⟩ (show (0 : Nat) < N - 1 by omega)⟩⟩⟩

/-- Árbol de Beth de 3 días más hoja `dnone` sin examen (`F7-RAM`, `C9`). -/
inductive Node4 : Type where
  | r     : Node4
  | d1    : Node4
  | d2    : Node4
  | d3    : Node4
  | dnone : Node4
  deriving DecidableEq

def le4 : Node4 → Node4 → Prop
  | .r,     _      => True
  | .d1,    .d1    => True
  | .d2,    .d2    => True
  | .d3,    .d3    => True
  | .dnone, .dnone => True
  | _,      _      => False

def val4 : Node4 → Nat → Prop
  | .d1, 1 => True
  | .d2, 2 => True
  | .d3, 3 => True
  | _,   _ => False

def beth4 : BethModel where
  Node := Node4
  le := le4
  le_refl := fun x => by cases x <;> trivial
  le_trans := fun {x y z} hxy hyz => by
    cases x <;> cases y <;> cases z <;> first | trivial | exact False.elim hxy | exact False.elim hyz
  root := .r
  root_le := fun _ => trivial
  val := val4
  val_mono := fun {x y p} hxy hv => by
    cases x <;> cases y <;> first | exact hv | exact False.elim hxy | exact False.elim hv

def M_SEP3_cond : BethKripkeModel where
  World := Unit
  rel _ _ := True
  beth _ := beth4

def anuncio_RAM_cond : FormCEPAL :=
  .imp (.or p1 (.or p2 p3)) anuncio_RAM

/--
**`F7-RAM`, `C9` (constructivo, sin `Classical.choice`):**
en `M_SEP3_cond` (con hoja adicional `dnone` sin examen), `anuncio_RAM_cond ∧ ⟨p_1⟩⊤` es satisfacible.
-/
theorem Bateria_F7RAM_C9_condicional :
    satM M_SEP3_cond () (.and anuncio_RAM_cond (.diaA p1 .top)) := by
  let leafC (leaf x : Node4) : Bool := match x with | .r => true | _ => decide (x = leaf)
  have hleafC_max : ∀ (leaf : Node4), (leaf = .d1 ∨ leaf = .d2 ∨ leaf = .d3 ∨ leaf = .dnone) →
      isMaxChainOn (Θ := beth4) (fun _ => True) .r (leafC leaf) := by
    intro leaf hl
    refine ⟨rfl, ⟨fun _ _ => trivial, ?_⟩, ?_⟩
    · intro a b ha hb
      rcases hl with rfl | rfl | rfl | rfl <;> cases a <;> cases b <;>
        simp [leafC] at ha hb <;> first | exact Or.inl trivial | exact Or.inr trivial
    · intro z _ hz
      rcases hl with rfl | rfl | rfl | rfl <;> cases z <;>
        first | rfl
              | (rcases hz .d1 rfl with h | h <;> cases h)
              | (rcases hz .d2 rfl with h | h <;> cases h)
              | (rcases hz .d3 rfl with h | h <;> cases h)
              | (rcases hz .dnone rfl with h | h <;> cases h)
  have hleaf_p : ∀ (p : Nat) (x : Node4), (x = .d1 ∨ x = .d2 ∨ x = .d3 ∨ x = .dnone) →
      (forces M_SEP3_cond (.atom p) (todoVivo M_SEP3_cond) () x ↔ val4 x p) := by
    intro p x hx
    constructor
    · intro hb
      have hm := hleafC_max x hx
      have hmax : isMaxChainOn (Θ := beth4) (fun _ => True) x (leafC x) :=
        ⟨by rcases hx with rfl | rfl | rfl | rfl <;> rfl, hm.2.1, hm.2.2⟩
      rcases hb (leafC x) hmax with ⟨w, _, hxw, hwv⟩
      rcases hx with rfl | rfl | rfl | rfl <;> cases w <;> first | exact hwv | cases hxw
    · intro hv C hC
      exact ⟨x, hC.1, beth4.le_refl x, hv⟩
  have hphi1_all : ∀ x : Node4, forces M_SEP3_cond phi1 (todoVivo M_SEP3_cond) () x := by
    intro _
    refine ⟨⟨⟨trivial, fun hn => hn .d1 trivial (show le4 .r .d1 from trivial)
        ((hleaf_p 1 .d1 (Or.inl rfl)).mpr trivial)⟩, trivial⟩,
      fun _ _ _ hK => (hleaf_p 1 .dnone (Or.inr (Or.inr (Or.inr rfl)))).mp
        (hK () trivial trivial .dnone trivial)⟩
  refine ⟨?_, ⟨⟨trivial, fun hn => hn .d1 trivial (show le4 .r .d1 from trivial)
      ((hleaf_p 1 .d1 (Or.inl rfl)).mpr trivial)⟩, trivial⟩⟩
  intro x _ _ hE
  cases x with
  | r =>
    exfalso
    rcases hE (leafC .dnone) (hleafC_max .dnone (Or.inr (Or.inr (Or.inr rfl)))) with ⟨w, hwC, _, hor⟩
    cases w with
    | r =>
      rcases hor with h1 | h23
      · rcases h1 (leafC .dnone) (hleafC_max .dnone (Or.inr (Or.inr (Or.inr rfl)))) with ⟨u, huC, _, huv⟩
        cases u <;> first | exact huv | (dsimp [leafC] at huC; cases huC)
      · rcases h23 (leafC .dnone) (hleafC_max .dnone (Or.inr (Or.inr (Or.inr rfl)))) with ⟨u, huC, _, h2 | h3⟩
        · rcases h2 (leafC .dnone) ⟨huC, (hleafC_max .dnone (Or.inr (Or.inr (Or.inr rfl)))).2.1,
            (hleafC_max .dnone (Or.inr (Or.inr (Or.inr rfl)))).2.2⟩ with ⟨v, hvC, _, hv⟩
          cases v <;> first | exact hv | (dsimp [leafC] at hvC; cases hvC)
        · rcases h3 (leafC .dnone) ⟨huC, (hleafC_max .dnone (Or.inr (Or.inr (Or.inr rfl)))).2.1,
            (hleafC_max .dnone (Or.inr (Or.inr (Or.inr rfl)))).2.2⟩ with ⟨v, hvC, _, hv⟩
          cases v <;> first | exact hv | (dsimp [leafC] at hvC; cases hvC)
    | d1 => dsimp [leafC] at hwC; cases hwC
    | d2 => dsimp [leafC] at hwC; cases hwC
    | d3 => dsimp [leafC] at hwC; cases hwC
    | dnone =>
      rcases hor with h1 | h23
      · exact (hleaf_p 1 .dnone (Or.inr (Or.inr (Or.inr rfl)))).mp h1
      · have hm := hleafC_max .dnone (Or.inr (Or.inr (Or.inr rfl)))
        rcases h23 (leafC .dnone) ⟨rfl, hm.2.1, hm.2.2⟩ with ⟨u, huC, _, h2 | h3⟩
        · rcases h2 (leafC .dnone) ⟨huC, hm.2.1, hm.2.2⟩ with ⟨v, hvC, _, hv⟩
          cases v <;> first | exact hv | (dsimp [leafC] at hvC; cases hvC)
        · rcases h3 (leafC .dnone) ⟨huC, hm.2.1, hm.2.2⟩ with ⟨v, hvC, _, hv⟩
          cases v <;> first | exact hv | (dsimp [leafC] at hvC; cases hvC)
  | dnone =>
    exfalso
    have hm := hleafC_max .dnone (Or.inr (Or.inr (Or.inr rfl)))
    rcases hE (leafC .dnone) ⟨rfl, hm.2.1, hm.2.2⟩ with ⟨w, _, hle, hor⟩
    have : w = .dnone := by cases w <;> first | rfl | cases hle
    subst this
    rcases hor with h1 | h23
    · exact (hleaf_p 1 .dnone (Or.inr (Or.inr (Or.inr rfl)))).mp h1
    · rcases h23 (leafC .dnone) ⟨rfl, hm.2.1, hm.2.2⟩ with ⟨u, _, hlu, h2 | h3⟩
      · have : u = .dnone := by cases u <;> first | rfl | cases hlu
        subst this; exact (hleaf_p 2 .dnone (Or.inr (Or.inr (Or.inr rfl)))).mp h2
      · have : u = .dnone := by cases u <;> first | rfl | cases hlu
        subst this; exact (hleaf_p 3 .dnone (Or.inr (Or.inr (Or.inr rfl)))).mp h3
  | d1 =>
    refine ⟨⟨hE, ?_, ?_, ?_⟩, fun C hC => ⟨.d1, hC.1, beth4.le_refl .d1, Or.inl (hphi1_all .d1)⟩⟩
    · intro y _ hy ⟨_, h2⟩
      have : y = .d1 := by cases y <;> first | rfl | cases hy
      subst this; exact (hleaf_p 2 .d1 (Or.inl rfl)).mp h2
    · intro y _ hy ⟨_, h3⟩
      have : y = .d1 := by cases y <;> first | rfl | cases hy
      subst this; exact (hleaf_p 3 .d1 (Or.inl rfl)).mp h3
    · intro y _ hy ⟨h2, _⟩
      have : y = .d1 := by cases y <;> first | rfl | cases hy
      subst this; exact (hleaf_p 2 .d1 (Or.inl rfl)).mp h2
  | d2 =>
    refine ⟨⟨hE, ?_, ?_, ?_⟩, fun C hC => ⟨.d2, hC.1, beth4.le_refl .d2, Or.inl (hphi1_all .d2)⟩⟩
    · intro y _ hy ⟨h1, _⟩
      have : y = .d2 := by cases y <;> first | rfl | cases hy
      subst this; exact (hleaf_p 1 .d2 (Or.inr (Or.inl rfl))).mp h1
    · intro y _ hy ⟨h1, _⟩
      have : y = .d2 := by cases y <;> first | rfl | cases hy
      subst this; exact (hleaf_p 1 .d2 (Or.inr (Or.inl rfl))).mp h1
    · intro y _ hy ⟨_, h3⟩
      have : y = .d2 := by cases y <;> first | rfl | cases hy
      subst this; exact (hleaf_p 3 .d2 (Or.inr (Or.inl rfl))).mp h3
  | d3 =>
    refine ⟨⟨hE, ?_, ?_, ?_⟩, fun C hC => ⟨.d3, hC.1, beth4.le_refl .d3, Or.inl (hphi1_all .d3)⟩⟩
    · intro y _ hy ⟨h1, _⟩
      have : y = .d3 := by cases y <;> first | rfl | cases hy
      subst this; exact (hleaf_p 1 .d3 (Or.inr (Or.inr (Or.inl rfl)))).mp h1
    · intro y _ hy ⟨h1, _⟩
      have : y = .d3 := by cases y <;> first | rfl | cases hy
      subst this; exact (hleaf_p 1 .d3 (Or.inr (Or.inr (Or.inl rfl)))).mp h1
    · intro y _ hy ⟨h2, _⟩
      have : y = .d3 := by cases y <;> first | rfl | cases hy
      subst this; exact (hleaf_p 2 .d3 (Or.inr (Or.inr (Or.inl rfl)))).mp h2

/-! ## 7. `C10a`: Retención de Chihara en `F3-KB` -/

/--
En `m_F3KB_dos_niveles N` (`∀ N ≥ 1`), `Ret_global` vale tanto para `K` como para `B`,
y en la víspera del último día `B_{N−1}` cree `E_{N−1}` (conservando la sorpresa epistémica `S_K`).
En contraste, en `m_F3KB_derrota N` (`∀ N ≥ 2`), `Ret_global` falla para `B`.
-/
theorem Bateria_F3KB_C10a_retencion_y_derrota :
    (∀ (N : Nat) (hN : 0 < N),
      let M := m_F3KB_dos_niveles N
      M.aModeloK.Ret_global ∧
      M.aModeloB.Ret_global ∧
      M.aModeloB.K ⟨N - 1, by omega⟩ (M.aModeloK.E ⟨N - 1, by omega⟩) ⟨N - 1, by omega⟩) ∧
    (∀ (N : Nat) (_hN2 : 2 ≤ N),
      ¬ (m_F3KB_derrota N).aModeloB.Ret_global) := by
  refine ⟨?_, ?_⟩
  · intro N hN M
    have hRetK : M.aModeloK.Ret_global := (F3KB_K_es_S5_Obs_Ret M).2.2.2.2.2
    have hRetB : M.aModeloB.Ret_global := fun r t hrt w v ⟨hKtv, hmin⟩ => by
      refine ⟨hRetK r t hrt w v hKtv, fun u _ => ?_⟩
      have hrv0 : M.rank v = 0 := by
        by_cases hwlt : w.val < t.val
        · have hv_eq : v.val = w.val := (hKtv ⟨w.val, by omega⟩ hwlt).mp rfl
          change (if v.val < N then 0 else 1) = 0
          have hvlt : v.val < N := by omega
          simp only [hvlt, ↓reduceIte]
        · let wt : Fin (N + 1) := ⟨t.val, by omega⟩
          have hKtwt : M.R_K t w wt := fun j hj => by
            constructor
            · intro h; change w.val = j.val at h; omega
            · intro h; change t.val = j.val at h; omega
          have hle := hmin wt hKtwt
          change M.rank v ≤ (if t.val < N then 0 else 1) at hle
          simp only [t.isLt, ↓reduceIte] at hle
          omega
      omega
    have hBlast : M.aModeloB.K ⟨N - 1, by omega⟩ (M.aModeloK.E ⟨N - 1, by omega⟩) ⟨N - 1, by omega⟩ := by
      intro v ⟨hKv, hmin⟩
      have hvw := hmin ⟨N - 1, by omega⟩ ((F3KB_K_es_S5_Obs_Ret M).1 ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩)
      have hvn : v.val < N := by
        change (if v.val < N then 0 else 1) ≤ (if N - 1 < N then 0 else 1) at hvw
        by_cases h : v.val < N
        · exact h
        · simp only [h, show N - 1 < N by omega, ↓reduceIte] at hvw; omega
      change v.val = N - 1
      by_cases hlt : v.val < N - 1
      · have hbad : N - 1 = v.val := (hKv ⟨v.val, by omega⟩ hlt).mpr rfl
        omega
      · omega
    exact ⟨hRetK, hRetB, hBlast⟩
  · intro N hN2 hRetB
    let M := m_F3KB_derrota N
    let dlast : Fin N := ⟨N - 1, by omega⟩
    let wlast : Fin (N + 1) := ⟨N - 1, by omega⟩
    let wnone : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
    have hRlast : M.R_B dlast wlast wnone := by
      refine ⟨?_, ?_⟩
      · intro j hj
        constructor
        · intro h; change N - 1 = j.val at h; omega
        · intro h; change N = j.val at h; omega
      · intro u hu
        have huge : N - 1 ≤ u.val := by
          by_cases hlt : u.val < N - 1
          · exfalso
            have hbad : N - 1 = u.val := (hu ⟨u.val, by omega⟩ hlt).mpr rfl
            omega
          · omega
        change (if N < N - 1 then 0 else 1) ≤ (if u.val < N - 1 then 0 else 1)
        simp only [show ¬ (N < N - 1) by omega, show ¬ (u.val < N - 1) by omega, ↓reduceIte]
        exact Nat.le_refl 1
    have hR0 := hRetB ⟨0, by omega⟩ dlast (show (0 : Nat) < N - 1 by omega) wlast wnone hRlast
    have hbad := hR0.2 ⟨0, by omega⟩ (fun _ hj => False.elim (Nat.not_lt_zero _ hj))
    change (if N < N - 1 then 0 else 1) ≤ (if 0 < N - 1 then 0 else 1) at hbad
    simp only [show ¬ (N < N - 1) by omega, show 0 < N - 1 by omega, ↓reduceIte] at hbad
    omega

/-! ## 8. F5b: Teoremas de corrección (una sola vara, `C4` con diagonal, `F2-C` y `F4-TOP` solo `N` días) -/

/--
**F5b — `F1-KM-D5` en `C4` (sin axiomas):**
`diag_D5` (`D5 ↔ Pr(¬D5)`) junto con `R1` y `T` deriva `⊥` (`T` da `¬D5`, `R1` da `Pr(¬D5)`,
y `diag_D5` da `D5`). No se necesitan `S2`, `S3` ni `K_Pr`.
-/
theorem Bateria_F1KM_D5_C4_inconsistente :
    Prov (fun φ => φ = diag_D5) { usarR1 := true, usarT := true } [] .bot := by
  let Γ : Formula → Prop := fun φ => φ = diag_D5
  let R : Reglas := { usarR1 := true, usarT := true }
  have hDiag : ∀ Δ, Prov Γ R Δ diag_D5 := fun _ => .ax rfl
  have hnD5 : Prov Γ R [] D5_f.neg := by
    apply Prov.impI
    have hK : Prov Γ R [D5_f] (Pr D5_f.neg) :=
      Prov.impE (hDiag [D5_f]).iffEL (.hyp List.mem_cons_self)
    have hn : Prov Γ R [D5_f] D5_f.neg := Prov.impE (.axT rfl) hK
    exact .impE hn (.hyp List.mem_cons_self)
  have hPr : Prov Γ R [] (Pr D5_f.neg) := .r1 rfl hnD5
  have hD5 : Prov Γ R [] D5_f := Prov.impE (hDiag []).iffER hPr
  exact .impE hnD5 hD5

/-- Auxiliar: corrección de `rR1KT` en un modelo `S5` de un solo mundo (`Unit`). -/
private theorem sound_rR1KT_unit {ι : Type} {V : Nat → Unit → Prop}
    {Γ : Form ι → Prop} {R : Reglas} {Δ : List (Form ι)} {φ : Form ι}
    (hR : R = rR1KT)
    (hΓ : ∀ ψ, Γ ψ → evalK (fun (_ : ι) (_ _ : Unit) => True) V ψ ())
    (hp : Prov Γ R Δ φ) :
    (∀ ψ ∈ Δ, evalK (fun (_ : ι) (_ _ : Unit) => True) V ψ ()) →
    evalK (fun (_ : ι) (_ _ : Unit) => True) V φ () := by
  induction hp with
  | hyp hm => intro hΔ; exact hΔ _ hm
  | ax ha => intro _; exact hΓ _ ha
  | impI _ ih =>
    intro hΔ ha
    exact ih hR (fun ψ hm => by
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact ha
      · exact hΔ ψ hm')
  | impE _ _ ih1 ih2 => intro hΔ; exact ih1 hR hΔ (ih2 hR hΔ)
  | botE _ ih => intro hΔ; exact False.elim (ih hR hΔ)
  | dne _ ih =>
    intro hΔ
    exact Classical.byContradiction fun hn => ih hR hΔ hn
  | r1 _ _ ih => intro _ _ _; exact ih hR (fun _ h => nomatch h)
  | kPr _ => intro _ h1 h2 _ _; exact h1 () trivial (h2 () trivial)
  | four _ => intro _ h _ _ _ _; exact h () trivial
  | lob h => subst hR; cases h
  | axT _ => intro _ h; exact h () trivial
  | axS2 h => subst hR; cases h
  | rS3 h _ => subst hR; cases h

/--
**F5b — `F1-KM-D3` en `C4`:**
en un modelo `S5` de 1 mundo (`M = True`, `T = False`, `D3 = False`), `diag_D3`, `B1–B4` y
`E2_km` son simultáneamente verdaderos bajo `rR1KT` (clásica + `T` + `Cierre` + `R1`).
-/
theorem Bateria_F1KM_D3_C4_consistente :
    ¬ Prov (fun φ : FormulaKM =>
        φ = diag_D3 ∨ φ = B1_km ∨ φ = B2_km ∨ φ = B3_km ∨ φ = B4_km ∨ φ = E2_km)
      rR1KT [] .bot := by
  let Rel : ModKM → Unit → Unit → Prop := fun _ _ _ => True
  let V : Nat → Unit → Prop := fun k _ => k = 0
  have hB1 : evalK Rel V B1_km () := fun h => False.elim (h rfl)
  have hB2 : evalK Rel V B2_km () := fun _ _ _ hD3 => False.elim (by cases hD3)
  have hB3 : evalK Rel V B3_km () := fun _ _ => evalK_and.mpr ⟨hB1, hB2⟩
  have hB4 : evalK Rel V B4_km () := fun _ _ _ hD3 => False.elim (by cases hD3)
  have hE2 : evalK Rel V E2_km () := fun hn => False.elim (hn (evalK_and.mpr ⟨rfl, fun h => by cases h⟩))
  have hdiag : evalK Rel V diag_D3 () := by
    rw [diag_D3, evalK_iff]
    constructor
    · intro hD3; cases hD3
    · intro hor
      have h1 : ¬ evalK Rel V ((M_km.and T_km.neg).and (Form.box .ks (D3_km.imp M_km)).neg) () := by
        intro hc
        exact (evalK_and.mp hc).2 (fun _ _ hD3 => False.elim (by cases hD3))
      have h2 : evalK Rel V ((M_km.neg.and T_km).and (Form.box .km (D3_km.imp T_km)).neg) () :=
        hor h1
      exact False.elim ((evalK_and.mp (evalK_and.mp h2).1).1 rfl)
  intro hp
  refine sound_rR1KT_unit (V := V) rfl ?_ hp (fun _ h => nomatch h)
  intro ψ hψ
  rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hdiag
  · exact hB1
  · exact hB2
  · exact hB3
  · exact hB4
  · exact hE2

/--
**F5b — `F1-FB` en `C4` (`∀ N ≥ 1`):**
en un modelo `S5` de 1 mundo (`E_0 = True`, `S = False`), `diag_FB N S` y `E_unico_f N` son
simultáneamente verdaderos bajo `rR1KT` (clásica + `T` + `Cierre` + `R1`).
-/
theorem Bateria_F1FB_C4_consistente (N : Nat) (hN : 0 < N) :
    let S : Formula := .atom (N + 10)
    ¬ Prov (fun φ : Formula => φ = diag_FB N S ∨ φ = E_unico_f N) rR1KT [] .bot := by
  intro S
  let Rel : Unit → Unit → Unit → Prop := fun _ _ _ => True
  let V : Nat → Unit → Prop := fun k _ => k = 0
  have hE : evalK Rel V (E_unico_f N) () := by
    rw [evalK_E_unico]
    exact ⟨⟨0, hN, rfl⟩, fun _ _ _ _ h1 h2 => h2.trans h1.symm⟩
  have hdiag : evalK Rel V (diag_FB N S) () := by
    rw [diag_FB, evalK_iff]
    constructor
    · intro hS; change N + 10 = 0 at hS; omega
    · intro hrhs
      rw [rhs_FB, evalK_and, evalK_conj_lista] at hrhs
      have h0 := hrhs.2
        ((E_f 0).imp (Pr ((S.and (no_antes_f 0)).imp (E_f 0))).neg)
        (List.mem_map.mpr ⟨0, List.mem_range.mpr hN, rfl⟩)
        rfl
      apply False.elim
      apply h0
      intro _ _ hSn
      have hS0 : N + 10 = 0 := (evalK_and.mp hSn).1
      omega
  intro hp
  refine sound_rR1KT_unit (V := V) rfl ?_ hp (fun _ h => nomatch h)
  intro ψ hψ
  rcases hψ with rfl | rfl
  · exact hdiag
  · exact hE

/--
**F5b — `F3-KB`, lectura solo con `K` (`S5`):**
en todo `ModeloPlaus W N` (`N ≥ 1`), exigir `K_0(Anuncio_K)` colapsa; además, en
`m_F3KB_dos_niveles N`, `R_K 0` es universal (sin reducir ningún mundo).
-/
theorem Bateria_F3KB_soloK_colapso :
    (∀ {W : Type} {N : Nat} (hN : 0 < N) (M : ModeloPlaus W N) (w0 : W),
      ¬ M.aModeloK.K_Anuncio hN w0) ∧
    (∀ (N : Nat) (hN : 0 < N) (w v : Fin (N + 1)),
      (m_F3KB_dos_niveles N).R_K ⟨0, hN⟩ w v) := by
  refine ⟨?_, fun _ _ _ _ _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  intro W N hN M w0 hKA
  have hK := F3KB_K_es_S5_Obs_Ret M
  exact choque_general_T M.aModeloK hN w0 hKA hK.2.2.2.2.1 hK.2.2.2.2.2
    (hK.2.2.2.1 ⟨0, hN⟩ w0) (hK.1 ⟨0, hN⟩ w0)

/--
Modelo sincrónico `S5` de 3 mundos para Chow (`F2-C`, `(‡)`):
- `0`: `p1`; `1`: `p2`; `2`: ninguno (excluido por el anuncio).
- `Ra` distingue `{2}` de `{0, 1}`; `Rb` distingue `{0}` de `{1, 2}`.
-/
def m_chow_fuerte : Modelo2A (Fin 3) where
  P1 w := w = 0
  P2 w := w = 1
  Ra w v := (w = 2 ∧ v = 2) ∨ (w ≠ 2 ∧ v ≠ 2)
  Rb w v := (w = 0 ∧ v = 0) ∨ (w ≠ 0 ∧ v ≠ 0)

/--
**F5b — `F2-C` (Chow `(‡)`, lectura fuerte en `S5`):**
un único modelo `m_chow_fuerte` satisface `S5` para `a` y `b`, `P1 0`, `AnuncioChow 0`,
`K_a AnuncioChow 0`, `K_b AnuncioChow 0`, `¬K_a K_b AnuncioChow 0`, y reducción estricta
(`C3`) para ambos agentes (excluye el mundo `2`).
-/
theorem Bateria_F2C_chow_fuerte :
    let M := m_chow_fuerte
    (∀ w, M.Ra w w) ∧ (∀ w v, M.Ra w v → M.Ra v w) ∧ (∀ w u v, M.Ra w u → M.Ra u v → M.Ra w v) ∧
    (∀ w, M.Rb w w) ∧ (∀ w v, M.Rb w v → M.Rb v w) ∧ (∀ w u v, M.Rb w u → M.Rb u v → M.Rb w v) ∧
    M.P1 0 ∧ M.AnuncioChow 0 ∧ M.Ka M.AnuncioChow 0 ∧ M.Kb M.AnuncioChow 0 ∧
    ¬ M.Ka (M.Kb M.AnuncioChow) 0 ∧
    (M.Ra 0 0 ∧ ¬ M.Ra 0 2) ∧ (M.Rb 0 0 ∧ ¬ M.Rb 0 2) := by
  intro M
  have hAn0 : M.AnuncioChow 0 :=
    ⟨Or.inl rfl,
     (fun _ hKa => by have h1 : (1 : Fin 3) = 0 := hKa 1 (Or.inr ⟨by decide, by decide⟩); cases h1),
     (fun h => by change (0 : Fin 3) = 1 at h; cases h),
     (fun h => by change (0 : Fin 3) = 1 at h; cases h)⟩
  have hAn1 : M.AnuncioChow 1 :=
    ⟨Or.inr rfl,
     (fun h => by change (1 : Fin 3) = 0 at h; cases h),
     (fun _ hKb => by have h2 : (2 : Fin 3) = 1 := hKb 2 (Or.inr ⟨by decide, by decide⟩); cases h2),
     (fun _ v hRb hp1 => by
       have hv0 : v = 0 := hp1
       subst hv0
       rcases hRb with ⟨h10, _⟩ | ⟨_, hne⟩
       · cases h10
       · exact hne rfl)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, hAn0, ?_, ?_, ?_, ?_, ?_⟩
  · intro w; match w with | 0 | 1 => exact Or.inr ⟨by decide, by decide⟩ | 2 => exact Or.inl ⟨rfl, rfl⟩
  · intro w v h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl ⟨h2, h1⟩; exact Or.inr ⟨h2, h1⟩
  · intro w u v h1 h2
    rcases h1 with ⟨hw, hu⟩ | ⟨hw, hu⟩ <;> rcases h2 with ⟨hu', hv⟩ | ⟨hu', hv⟩
    · exact Or.inl ⟨hw, hv⟩
    · exact False.elim (hu' hu)
    · exact False.elim (hu hu')
    · exact Or.inr ⟨hw, hv⟩
  · intro w; match w with | 0 => exact Or.inl ⟨rfl, rfl⟩ | 1 | 2 => exact Or.inr ⟨by decide, by decide⟩
  · intro w v h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl ⟨h2, h1⟩; exact Or.inr ⟨h2, h1⟩
  · intro w u v h1 h2
    rcases h1 with ⟨hw, hu⟩ | ⟨hw, hu⟩ <;> rcases h2 with ⟨hu', hv⟩ | ⟨hu', hv⟩
    · exact Or.inl ⟨hw, hv⟩
    · exact False.elim (hu' hu)
    · exact False.elim (hu hu')
    · exact Or.inr ⟨hw, hv⟩
  · intro v hRa
    match v with
    | 0 => exact hAn0
    | 1 => exact hAn1
    | 2 =>
      rcases hRa with ⟨h02, _⟩ | ⟨_, hne⟩
      · cases h02
      · exact False.elim (hne rfl)
  · intro v hRb
    match v with
    | 0 => exact hAn0
    | 1 | 2 =>
      rcases hRb with ⟨_, hne⟩ | ⟨h0ne, _⟩
      · cases hne
      · exact False.elim (h0ne rfl)
  · exact F2BC_chow_KT M 0 (Or.inr ⟨by decide, by decide⟩) (fun v _ => by
      match v with | 0 => exact Or.inl ⟨rfl, rfl⟩ | 1 | 2 => exact Or.inr ⟨by decide, by decide⟩)
  · refine ⟨Or.inr ⟨by decide, by decide⟩, fun h => ?_⟩
    rcases h with ⟨h02, _⟩ | ⟨_, hne⟩
    · cases h02
    · exact hne rfl
  · refine ⟨Or.inl ⟨rfl, rfl⟩, fun h => ?_⟩
    rcases h with ⟨_, h20⟩ | ⟨hne, _⟩
    · cases h20
    · exact hne rfl

/--
**F5b — `F2-C` en `C7` (baraja / `L = D`):**
si `P1 ∨ P2` vale en todo mundo (sin mundo "ninguno"), `K_a(AnuncioChow)` es imposible en
todo marco reflexivo para `a`.
-/
theorem Bateria_F2C_C7_baraja_imposible {W : Type} (M : Modelo2A W) (w0 : W)
    (hLD : ∀ w : W, M.P1 w ∨ M.P2 w) (hTa : M.Ra w0 w0) :
    ¬ M.Ka M.AnuncioChow w0 := by
  intro hKa
  have hAn0 : M.AnuncioChow w0 := hKa w0 hTa
  have hKaP1 : M.Ka M.P1 w0 := by
    intro v hRav
    have hAnv : M.AnuncioChow v := hKa v hRav
    rcases hAnv.1 with hp1 | hp2
    · exact hp1
    · exfalso
      have hnotKbP2 : ¬ M.Kb M.P2 v := hAnv.2.2.1 hp2
      have hKbNotP1 : M.Kb (fun u => ¬ M.P1 u) v := hAnv.2.2.2 hp2
      apply hnotKbP2
      intro u hRbu
      rcases hLD u with hp1u | hp2u
      · exact False.elim (hKbNotP1 u hRbu hp1u)
      · exact hp2u
  exact hAn0.2.1 (hKaP1 w0 hTa) hKaP1

/-- Anuncio condicional sincrónico de Chow (`(P1 ∨ P2) → S_cond`). -/
def AnuncioChowCond {W : Type} (M : Modelo2A W) (w : W) : Prop :=
  (M.P1 w ∨ M.P2 w) →
    (M.P1 w → ¬ M.Ka (fun v => (M.P1 v ∨ M.P2 v) → M.P1 v) w) ∧
    (M.P2 w → M.Kb (fun v => ¬ M.P1 v) w ∧ ¬ M.Kb (fun v => (M.P1 v ∨ M.P2 v) → M.P2 v) w)

/--
**F5b — `F2-C` en `C9` (condicional sincrónico):**
bajo `K_a(AnuncioChowCond)` y reflexividad de `a`, se descarta `P1 ∨ P2` en `w0`.
-/
theorem Bateria_F2C_C9_condicional_imposible {W : Type} (M : Modelo2A W) (w0 : W)
    (hTa : M.Ra w0 w0) (hKa : M.Ka (AnuncioChowCond M) w0) :
    ¬ (M.P1 w0 ∨ M.P2 w0) := by
  intro hor0
  have hAn0 := hKa w0 hTa hor0
  have hKaImp : M.Ka (fun v => (M.P1 v ∨ M.P2 v) → M.P1 v) w0 := by
    intro v hRav horv
    rcases horv with hp1 | hp2
    · exact hp1
    · exfalso
      have ⟨hKbNotP1, hnotKbImp⟩ := (hKa v hRav (Or.inr hp2)).2 hp2
      apply hnotKbImp
      intro u hRbu horu
      rcases horu with hp1u | hp2u
      · exact False.elim (hKbNotP1 u hRbu hp1u)
      · exact hp2u
  rcases hor0 with hp1 | hp2
  · exact hAn0.1 hp1 hKaImp
  · have ⟨hKbNotP1, hnotKbImp⟩ := hAn0.2 hp2
    apply hnotKbImp
    intro u hRbu horu
    rcases horu with hp1u | hp2u
    · exact False.elim (hKbNotP1 u hRbu hp1u)
    · exact hp2u

/--
**F5b — `F4-TOP` (lectura solo `N` días) en `C9`:**
en la topología discreta de `N` días (`baseDias N hN`), el núcleo perfecto `d_∞(E)` es vacío
para **cualquier** subconjunto `E : Fin N → Prop`.
-/
theorem Bateria_F4TOP_soloNdias_C9_vacio (N : Nat) (hN : 0 < N) (E : Fin N → Prop) (x : Fin N) :
    ¬ dInf (baseDias N hN) E x := by
  intro ⟨P, hPsub, hPx⟩
  exact F4TOP_N_dias_nucleo_vacio N hN x ⟨P, fun y hy => ⟨trivial, (hPsub y hy).2⟩, hPx⟩

end SurpriseExam.Bateria
