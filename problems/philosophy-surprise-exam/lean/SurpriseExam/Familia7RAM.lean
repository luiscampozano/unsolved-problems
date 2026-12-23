/-!
# F4c — `F7-RAM`: Lógica epistémica constructiva con anuncio público (`CEPAL`) y modelos Beth–Kripke

Formalización en Lean 4 (sin Mathlib, sin tácticas de decisión nativa y sin axiomas extra).

## Texto que formaliza (ver `textos/citas.md`)

- Ramezanian, R. (2013), *"A Constructive Epistemic Logic with Public Announcement
  (Non-Predetermined Possibilities)"*, preprint `arXiv:1302.0975v1` [cs.LO], §§1–3
  (versión HTML pública sin paginación PDF; se cita por sección, definición y teorema)
  `[DIRECTA]`.

## Nota de representación

La actualización pública `M|φ` (§2.2) restringe cada mundo `s` a los nodos vivos
`Θ_s|φ = {α ∈ Θ_s | α ⊮_M ¬φ}` y el conjunto de mundos a los `t` cuya raíz sigue viva.
Para evitar tipos `Subtype` anidados en el kernel de Lean 4, representamos exactamente
la misma restricción mediante una máscara `alive : ∀ s : M.World, (M.beth s).Node → Prop`
sobre un marco fijo `M`: el estado inicial tiene `alive _ _ := True`, y anunciar `φ`
actualiza `alive` a `keepAlive M alive φ`.

## Alcance formalizado vs. no formalizado de `CEPAL`

- **Formalizado aquí:**
  - Semántica de modelos Beth–Kripke (Def. 1.5, Def. 1.7) y actualización de anuncio público
    `M|φ` (§2.2), con disyunción vía barra de Beth (no el `∨` clásico de Lean).
  - El modelo de 3 días `M_SEP3` (§3), con `φ_0, φ_1, φ_2, φ_3`, el anuncio
    `φ_0 ∧ (φ_1 ∨ φ_2 ∨ φ_3)` y la ejecutabilidad `exec_SEP`.
  - Los 3 teoremas constructivos (sin `Classical.choice`):
    1. `F7RAM_modelo_3dias_satisfacible`: satisfacibilidad del anuncio, `φ_1`, `φ_2` y
       `exec_SEP` en `M_SEP3`, junto con `¬φ_3`.
    2. `F7RAM_no_bivalencia_p3_y_LEM_finito`: fallo de bivalencia semántica para `p_1, p_2, p_3`
       en `M_SEP3` (ni `⊨ p_i` ni `⊨ ¬p_i`), junto con la validez de la fórmula objeto
       `p_3 ∨ ¬p_3` en el árbol finito de 4 nodos (mediante la barra `{d1, d2, d3}`).
    3. `F7RAM_beth_infinito_refuta_LEM_objeto`: en un árbol de Beth infinito con tronco
       no predeterminado, falla incluso la fórmula objeto `p_3 ∨ ¬p_3`.
  - Los 3 teoremas de colapso clásico (cuando cada mundo tiene un único nodo clásico,
    `∀ x, x = root`, usando lógica clásica del metalenguaje):
    4. `F7RAM_clasico_1mundo_inconsistente`.
    5. `F7RAM_clasico_ejecutabilidad_imposible`.
    6. `F7RAM_clasico_retroceso_K_colapso` (bajo `K(anuncio)` en marco reflexivo y transitivo).
- **No formalizado en esta fase:**
  - Axiomatización de Hilbert `IS6` (`A1–A6`, `R1–R2`, §1.1).
  - Teorema de corrección y completitud `Teorema 1.10` (§1.1).
  - `Proposición 2.2` (no reducibilidad de `⟨p⟩⊤` a fórmulas proposicionales, §2.2).
  - `Teorema 2.3` (`[φ]ψ ↔ (φ → ψ)` en modelos Beth–Kripke `S5` finitos, §2.2).
-/

namespace SurpriseExam.Familia7RAM

/-! ## 1. Sintaxis `CEPAL` (§2.1) -/

/-- Fórmulas de `L_IEPAL` (§2.1) extendidas con el dual explícito `⟨φ⟩ψ` (§2.2). -/
inductive FormCEPAL : Type where
  | atom : Nat → FormCEPAL
  | top  : FormCEPAL
  | bot  : FormCEPAL
  | neg  : FormCEPAL → FormCEPAL
  | and  : FormCEPAL → FormCEPAL → FormCEPAL
  | or   : FormCEPAL → FormCEPAL → FormCEPAL
  | imp  : FormCEPAL → FormCEPAL → FormCEPAL
  | know : FormCEPAL → FormCEPAL
  | boxA : FormCEPAL → FormCEPAL → FormCEPAL
  | diaA : FormCEPAL → FormCEPAL → FormCEPAL
  deriving DecidableEq

/-! ## 2. Modelos de Beth, barras y modelos Beth–Kripke (§§1 y 2.2) -/

/-- Modelo de Beth enraizado `Θ = ⟨Node, le, val⟩` (§1). -/
structure BethModel where
  Node     : Type
  le       : Node → Node → Prop
  le_refl  : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  root     : Node
  root_le  : ∀ x, le root x
  val      : Node → Nat → Prop
  val_mono : ∀ {x y p}, le x y → val x p → val y p

/-- Cadena decidible restringida a los nodos vivos `P`. -/
def isChainOn {Θ : BethModel} (P : Θ.Node → Prop) (C : Θ.Node → Bool) : Prop :=
  (∀ x, C x = true → P x) ∧
  (∀ x y, C x = true → C y = true → Θ.le x y ∨ Θ.le y x)

/-- Camino máximo dentro de los nodos vivos `P` que pasa por `α` (Notación 1.1). -/
def isMaxChainOn {Θ : BethModel} (P : Θ.Node → Prop) (α : Θ.Node) (C : Θ.Node → Bool) : Prop :=
  C α = true ∧ isChainOn P C ∧
  ∀ z, P z → (∀ x, C x = true → Θ.le x z ∨ Θ.le z x) → C z = true

/-- Barra `B` para `α` en el subposet de nodos vivos `P` (Notación 1.1). -/
def isBarOn {Θ : BethModel} (P : Θ.Node → Prop) (α : Θ.Node) (B : Θ.Node → Prop) : Prop :=
  ∀ C : Θ.Node → Bool, isMaxChainOn P α C → ∃ β, C β = true ∧ Θ.le α β ∧ B β

/-- Modelo Beth–Kripke monoagente `M = ⟨World, rel, beth⟩` (Def. 1.5). -/
structure BethKripkeModel where
  World : Type
  rel   : World → World → Prop
  beth  : World → BethModel

/-- Máscara inicial donde todos los mundos y nodos están vivos. -/
def todoVivo (M : BethKripkeModel) : ∀ s : M.World, (M.beth s).Node → Prop :=
  fun _ _ => True

/--
Forzamiento intuicionista `α ⊩_{M|alive} φ` (Def. 1.5 y §2.2).
La disyunción `or` exige una barra de Beth (no el `∨` clásico de Lean en `α`).
La actualización pública restringe `alive` a los nodos donde `¬¬∃β ≥ x, β ⊩ φ`.
-/
def forces (M : BethKripkeModel) :
    FormCEPAL → (∀ s : M.World, (M.beth s).Node → Prop) →
    ∀ s : M.World, (M.beth s).Node → Prop
  | .atom p, alive, s, α =>
      isBarOn (alive s) α (fun β => (M.beth s).val β p)
  | .top, _, _, _ =>
      True
  | .bot, _, _, _ =>
      False
  | .neg φ, alive, s, α =>
      ∀ β, alive s β → (M.beth s).le α β → ¬ forces M φ alive s β
  | .and φ ψ, alive, s, α =>
      forces M φ alive s α ∧ forces M ψ alive s α
  | .or φ ψ, alive, s, α =>
      isBarOn (alive s) α (fun β => forces M φ alive s β ∨ forces M ψ alive s β)
  | .imp φ ψ, alive, s, α =>
      ∀ β, alive s β → (M.beth s).le α β → forces M φ alive s β → forces M ψ alive s β
  | .know φ, alive, s, _ =>
      ∀ t, M.rel s t → alive t (M.beth t).root →
      ∀ β, alive t β → forces M φ alive t β
  | .boxA φ ψ, alive, s, _ =>
      let alive' := fun t x =>
        alive t x ∧ ¬ ∀ β, alive t β → (M.beth t).le x β → ¬ forces M φ alive t β
      alive' s (M.beth s).root → forces M ψ alive' s (M.beth s).root
  | .diaA φ ψ, alive, s, _ =>
      let alive' := fun t x =>
        alive t x ∧ ¬ ∀ β, alive t β → (M.beth t).le x β → ¬ forces M φ alive t β
      alive' s (M.beth s).root ∧ forces M ψ alive' s (M.beth s).root

/-- Máscara resultante de anunciar `φ` sobre `alive` (§2.2). -/
def keepAlive (M : BethKripkeModel) (alive : ∀ s : M.World, (M.beth s).Node → Prop)
    (φ : FormCEPAL) : ∀ s : M.World, (M.beth s).Node → Prop :=
  fun t x => alive t x ∧ ¬ ∀ β, alive t β → (M.beth t).le x β → ¬ forces M φ alive t β

/-- Satisfacción en un estado Beth–Kripke `(M, s) ⊨ φ` (Def. 1.7). -/
def satM (M : BethKripkeModel) (s : M.World) (φ : FormCEPAL) : Prop :=
  forces M φ (todoVivo M) s (M.beth s).root

private theorem keep_intro {M : BethKripkeModel}
    {alive : ∀ s : M.World, (M.beth s).Node → Prop} {φ : FormCEPAL}
    {t : M.World} {x β : (M.beth t).Node}
    (hx : alive t x) (hβ : alive t β) (hle : (M.beth t).le x β)
    (hf : forces M φ alive t β) :
    keepAlive M alive φ t x :=
  ⟨hx, fun h => h β hβ hle hf⟩

private theorem isBarOn_congr {Θ : BethModel} {P1 P2 : Θ.Node → Prop}
    (hP : ∀ x, P1 x ↔ P2 x) (α : Θ.Node) {B1 B2 : Θ.Node → Prop}
    (hB : ∀ β, B1 β ↔ B2 β) :
    isBarOn P1 α B1 ↔ isBarOn P2 α B2 := by
  have hmc : ∀ C, isMaxChainOn P1 α C ↔ isMaxChainOn P2 α C := by
    intro C
    constructor <;> intro ⟨h1, ⟨h2, h3⟩, h4⟩
    · exact ⟨h1, ⟨fun x hx => (hP x).mp (h2 x hx), h3⟩, fun z hz hc => h4 z ((hP z).mpr hz) hc⟩
    · exact ⟨h1, ⟨fun x hx => (hP x).mpr (h2 x hx), h3⟩, fun z hz hc => h4 z ((hP z).mp hz) hc⟩
  constructor <;> intro hb C hC
  · rcases hb C ((hmc C).mpr hC) with ⟨β, hCβ, hle, hBβ⟩
    exact ⟨β, hCβ, hle, (hB β).mp hBβ⟩
  · rcases hb C ((hmc C).mp hC) with ⟨β, hCβ, hle, hBβ⟩
    exact ⟨β, hCβ, hle, (hB β).mpr hBβ⟩

private theorem forces_eq_of_alive_iff {M : BethKripkeModel}
    (φ : FormCEPAL) {a1 a2 : ∀ s : M.World, (M.beth s).Node → Prop}
    (heq : ∀ s x, a1 s x ↔ a2 s x) :
    ∀ s x, forces M φ a1 s x ↔ forces M φ a2 s x := by
  induction φ generalizing a1 a2 with
  | atom p =>
    intro s x
    exact isBarOn_congr (heq s) x (fun _ => Iff.rfl)
  | top => intro _ _; exact Iff.rfl
  | bot => intro _ _; exact Iff.rfl
  | neg φ ih =>
    intro s x
    constructor <;> intro h β hβ hle hf
    · exact h β ((heq s β).mpr hβ) hle ((ih heq s β).mpr hf)
    · exact h β ((heq s β).mp hβ) hle ((ih heq s β).mp hf)
  | and φ ψ ih1 ih2 =>
    intro s x
    constructor <;> intro ⟨h1, h2⟩
    · exact ⟨(ih1 heq s x).mp h1, (ih2 heq s x).mp h2⟩
    · exact ⟨(ih1 heq s x).mpr h1, (ih2 heq s x).mpr h2⟩
  | or φ ψ ih1 ih2 =>
    intro s x
    exact isBarOn_congr (heq s) x (fun β => or_congr (ih1 heq s β) (ih2 heq s β))
  | imp φ ψ ih1 ih2 =>
    intro s x
    constructor <;> intro h β hβ hle hf
    · exact (ih2 heq s β).mp (h β ((heq s β).mpr hβ) hle ((ih1 heq s β).mpr hf))
    · exact (ih2 heq s β).mpr (h β ((heq s β).mp hβ) hle ((ih1 heq s β).mp hf))
  | know φ ih =>
    intro s _
    constructor <;> intro h t hst htr β hβ
    · exact (ih heq t β).mp (h t hst ((heq t _).mpr htr) β ((heq t β).mpr hβ))
    · exact (ih heq t β).mpr (h t hst ((heq t _).mp htr) β ((heq t β).mp hβ))
  | boxA φ ψ ih1 ih2 =>
    intro s _
    have hkeq : ∀ t x, keepAlive M a1 φ t x ↔ keepAlive M a2 φ t x := by
      intro t x
      constructor <;> intro ⟨htx, hnn⟩
      · refine ⟨(heq t x).mp htx, fun hn => hnn fun β hβ hle hf =>
          hn β ((heq t β).mp hβ) hle ((ih1 heq t β).mp hf)⟩
      · refine ⟨(heq t x).mpr htx, fun hn => hnn fun β hβ hle hf =>
          hn β ((heq t β).mpr hβ) hle ((ih1 heq t β).mpr hf)⟩
    change (keepAlive M a1 φ s _ → forces M ψ (keepAlive M a1 φ) s _) ↔
           (keepAlive M a2 φ s _ → forces M ψ (keepAlive M a2 φ) s _)
    constructor <;> intro h hk
    · exact (ih2 hkeq s _).mp (h ((hkeq s _).mpr hk))
    · exact (ih2 hkeq s _).mpr (h ((hkeq s _).mp hk))
  | diaA φ ψ ih1 ih2 =>
    intro s _
    have hkeq : ∀ t x, keepAlive M a1 φ t x ↔ keepAlive M a2 φ t x := by
      intro t x
      constructor <;> intro ⟨htx, hnn⟩
      · refine ⟨(heq t x).mp htx, fun hn => hnn fun β hβ hle hf =>
          hn β ((heq t β).mp hβ) hle ((ih1 heq t β).mp hf)⟩
      · refine ⟨(heq t x).mpr htx, fun hn => hnn fun β hβ hle hf =>
          hn β ((heq t β).mpr hβ) hle ((ih1 heq t β).mpr hf)⟩
    change (keepAlive M a1 φ s _ ∧ forces M ψ (keepAlive M a1 φ) s _) ↔
           (keepAlive M a2 φ s _ ∧ forces M ψ (keepAlive M a2 φ) s _)
    exact and_congr (hkeq s _) (ih2 hkeq s _)

/-! ## 3. Fórmulas del examen sorpresa y modelo `M_SEP3` (§3) -/

def p1 : FormCEPAL := .atom 1
def p2 : FormCEPAL := .atom 2
def p3 : FormCEPAL := .atom 3

/-- `φ_0 := (p_1 ∨ p_2 ∨ p_3) ∧ ¬(p_1 ∧ p_2) ∧ ¬(p_1 ∧ p_3) ∧ ¬(p_2 ∧ p_3)` (§3). -/
def phi0 : FormCEPAL :=
  .and (.or p1 (.or p2 p3))
    (.and (.neg (.and p1 p2))
      (.and (.neg (.and p1 p3))
            (.neg (.and p2 p3))))

/-- `φ_1 := ⟨p_1⟩⊤ ∧ ¬K p_1` (§3). -/
def phi1 : FormCEPAL :=
  .and (.diaA p1 .top) (.neg (.know p1))

/-- `φ_2 := ⟨¬p_1⟩⟨p_2⟩⊤ ∧ ⟨¬p_1⟩¬K p_2` (§3). -/
def phi2 : FormCEPAL :=
  .and (.diaA (.neg p1) (.diaA p2 .top))
       (.diaA (.neg p1) (.neg (.know p2)))

/-- `φ_3 := ⟨¬p_1⟩⟨¬p_2⟩⟨p_3⟩⊤ ∧ ⟨¬p_1⟩⟨¬p_2⟩¬K p_3` (§3). -/
def phi3 : FormCEPAL :=
  .and (.diaA (.neg p1) (.diaA (.neg p2) (.diaA p3 .top)))
       (.diaA (.neg p1) (.diaA (.neg p2) (.neg (.know p3))))

/-- Anuncio completo del profesor: `φ_0 ∧ (φ_1 ∨ φ_2 ∨ φ_3)` (§3). -/
def anuncio_RAM : FormCEPAL :=
  .and phi0 (.or phi1 (.or phi2 phi3))

/-- Ejecutabilidad de los anuncios sucesivos del profesor (§3). -/
def exec_SEP : FormCEPAL :=
  .and (.diaA p1 .top)
    (.and (.diaA (.neg p1) .top)
      (.and (.diaA (.neg p1) (.diaA p2 .top))
        (.and (.diaA (.neg p1) (.diaA (.neg p2) .top))
              (.diaA (.neg p1) (.diaA (.neg p2) (.diaA p3 .top))))))

/-- Nodos de `Θ_s = {α_s, β, γ, δ}` (§3): `r` = raíz `α_s`; `d1, d2, d3` = hojas `β, γ, δ`. -/
inductive Node3 : Type where
  | r  : Node3
  | d1 : Node3
  | d2 : Node3
  | d3 : Node3
  deriving DecidableEq

def le3 : Node3 → Node3 → Prop
  | .r,  _   => True
  | .d1, .d1 => True
  | .d2, .d2 => True
  | .d3, .d3 => True
  | _,   _   => False

def val3 : Node3 → Nat → Prop
  | .d1, 1 => True
  | .d2, 2 => True
  | .d3, 3 => True
  | _,   _ => False

def beth3 : BethModel where
  Node := Node3
  le := le3
  le_refl := fun x => by cases x <;> trivial
  le_trans := fun {x y z} hxy hyz => by
    cases x <;> cases y <;> cases z <;> first | trivial | exact False.elim hxy | exact False.elim hyz
  root := .r
  root_le := fun _ => trivial
  val := val3
  val_mono := fun {x y p} hxy hv => by
    cases x <;> cases y <;> first | exact hv | exact False.elim hxy | exact False.elim hv

/-- Modelo Beth–Kripke de 3 días `M_SEP3` (Ramezanian 2013, §3). -/
def M_SEP3 : BethKripkeModel where
  World := Unit
  rel   := fun _ _ => True
  beth  := fun _ => beth3

/-! ### Máscaras y lemas constructivos sobre `M_SEP3` -/

/-- Máscara tras anunciar `¬p_1`: sobreviven `{r, d2, d3}`. -/
def mask1 : ∀ _ : Unit, Node3 → Prop := fun _ x => x ≠ .d1

/-- Máscara tras anunciar `¬p_1` y `¬p_2`: sobreviven `{r, d3}`. -/
def mask2 : ∀ _ : Unit, Node3 → Prop := fun _ x => x = .r ∨ x = .d3

private def leafChain (leaf x : Node3) : Bool :=
  match x with
  | .r => true
  | _  => decide (x = leaf)

private theorem leafChain_max (P : Node3 → Prop) (hPr : P .r) (leaf : Node3)
    (hl : leaf = .d1 ∨ leaf = .d2 ∨ leaf = .d3) (hPl : P leaf) :
    isMaxChainOn (Θ := beth3) P .r (leafChain leaf) := by
  refine ⟨rfl, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rcases hl with rfl | rfl | rfl <;> cases x <;> first | exact hPr | exact hPl | cases hx
  · intro x y hx hy
    rcases hl with rfl | rfl | rfl <;> cases x <;> cases y <;>
      simp [leafChain] at hx hy <;>
      first | exact Or.inl trivial | exact Or.inr trivial
  · intro z _ hz
    rcases hl with rfl | rfl | rfl <;> cases z <;>
      first
      | rfl
      | (rcases hz .d1 rfl with h | h <;> cases h)
      | (rcases hz .d2 rfl with h | h <;> cases h)
      | (rcases hz .d3 rfl with h | h <;> cases h)

private theorem leafChain_max_self (P : Node3 → Prop) (hPr : P .r) (leaf : Node3)
    (hl : leaf = .d1 ∨ leaf = .d2 ∨ leaf = .d3) (hPl : P leaf) :
    isMaxChainOn (Θ := beth3) P leaf (leafChain leaf) := by
  have hm := leafChain_max P hPr leaf hl hPl
  exact ⟨by rcases hl with rfl | rfl | rfl <;> rfl, hm.2.1, hm.2.2⟩

private theorem chain_hit_leaf (C : Node3 → Bool)
    (hC : isMaxChainOn (Θ := beth3) (fun _ => True) .r C) :
    C .d1 = true ∨ C .d2 = true ∨ C .d3 = true := by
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
          | r  => exact Or.inl trivial
          | d1 => exact Or.inl trivial
          | d2 => rw [h2] at hx; cases hx
          | d3 => rw [h3] at hx; cases hx
        rw [h1] at hd1; cases hd1

private theorem atom_leaf_iff (alive : ∀ _ : Unit, Node3 → Prop) (hPr : alive () .r)
    (p : Nat) (x : Node3) (hx : x = .d1 ∨ x = .d2 ∨ x = .d3) (hPx : alive () x) :
    forces M_SEP3 (.atom p) alive () x ↔ val3 x p := by
  constructor
  · intro hb
    rcases hb (leafChain x) (leafChain_max_self (alive ()) hPr x hx hPx) with ⟨w, _, hxw, hw⟩
    rcases hx with rfl | rfl | rfl <;> cases w <;> first | exact hw | cases hxw
  · intro hv C hC
    exact ⟨x, hC.1, beth3.le_refl x, hv⟩

private theorem not_atom_root (alive : ∀ _ : Unit, Node3 → Prop) (hPr : alive () .r)
    (p : Nat) (x : Node3) (hx : x = .d1 ∨ x = .d2 ∨ x = .d3) (hPx : alive () x)
    (hno : ¬ val3 x p) :
    ¬ forces M_SEP3 (.atom p) alive () .r := by
  intro hb
  rcases hb (leafChain x) (leafChain_max (alive ()) hPr x hx hPx) with ⟨w, hwC, _, hwv⟩
  rcases hx with rfl | rfl | rfl <;> cases w <;>
    first | exact hwv | exact hno hwv | (dsimp [leafChain] at hwC; cases hwC)

private theorem neg_atom_leaf (alive : ∀ _ : Unit, Node3 → Prop) (hPr : alive () .r)
    (p : Nat) (x : Node3) (hx : x = .d1 ∨ x = .d2 ∨ x = .d3) (hPx : alive () x)
    (hno : ¬ val3 x p) :
    forces M_SEP3 (.neg (.atom p)) alive () x := by
  intro y hPy hxy hyf
  have heq : y = x := by rcases hx with rfl | rfl | rfl <;> cases y <;> first | rfl | cases hxy
  rw [heq] at hyf
  exact hno ((atom_leaf_iff alive hPr p x hx hPx).mp hyf)

private theorem keep_neg_p1_iff :
    ∀ s x, keepAlive M_SEP3 (todoVivo M_SEP3) (.neg p1) s x ↔ mask1 s x := by
  intro _ x
  cases x with
  | r =>
    exact ⟨(fun _ h => by cases h), fun _ =>
      keep_intro (β := .d2) trivial trivial (show le3 .r .d2 from trivial)
        (neg_atom_leaf (todoVivo M_SEP3) trivial 1 .d2 (Or.inr (Or.inl rfl)) trivial (fun h => h))⟩
  | d1 =>
    refine ⟨fun ⟨_, hnn⟩ => ?_, fun h => False.elim (h rfl)⟩
    exfalso; apply hnn
    intro y _ hle hneg
    have : y = .d1 := by cases y <;> first | rfl | cases hle
    subst this
    exact hneg .d1 trivial trivial ((atom_leaf_iff (todoVivo M_SEP3) trivial 1 .d1 (Or.inl rfl) trivial).mpr trivial)
  | d2 =>
    exact ⟨(fun _ h => by cases h), fun _ =>
      keep_intro (β := .d2) trivial trivial (show le3 .d2 .d2 from trivial)
        (neg_atom_leaf (todoVivo M_SEP3) trivial 1 .d2 (Or.inr (Or.inl rfl)) trivial (fun h => h))⟩
  | d3 =>
    exact ⟨(fun _ h => by cases h), fun _ =>
      keep_intro (β := .d3) trivial trivial (show le3 .d3 .d3 from trivial)
        (neg_atom_leaf (todoVivo M_SEP3) trivial 1 .d3 (Or.inr (Or.inr rfl)) trivial (fun h => h))⟩

private theorem keep_neg_p2_iff :
    ∀ s x, keepAlive M_SEP3 mask1 (.neg p2) s x ↔ mask2 s x := by
  have hm1r : mask1 () .r := fun h => by cases h
  have hm1d2 : mask1 () .d2 := fun h => by cases h
  have hm1d3 : mask1 () .d3 := fun h => by cases h
  intro _ x
  cases x with
  | r =>
    exact ⟨fun _ => Or.inl rfl, fun _ =>
      keep_intro hm1r hm1d3 (show le3 .r .d3 from trivial)
        (neg_atom_leaf mask1 hm1r 2 .d3 (Or.inr (Or.inr rfl)) hm1d3 (fun h => h))⟩
  | d1 =>
    exact ⟨fun ⟨h, _⟩ => False.elim (h rfl), fun h => by rcases h with h | h <;> cases h⟩
  | d2 =>
    refine ⟨fun ⟨_, hnn⟩ => ?_, fun h => by rcases h with h | h <;> cases h⟩
    exfalso; apply hnn
    intro y _ hle hneg
    have : y = .d2 := by cases y <;> first | rfl | cases hle
    subst this
    exact hneg .d2 hm1d2 trivial ((atom_leaf_iff mask1 hm1r 2 .d2 (Or.inr (Or.inl rfl)) hm1d2).mpr trivial)
  | d3 =>
    exact ⟨fun _ => Or.inr rfl, fun _ =>
      keep_intro hm1d3 hm1d3 (show le3 .d3 .d3 from trivial)
        (neg_atom_leaf mask1 hm1r 2 .d3 (Or.inr (Or.inr rfl)) hm1d3 (fun h => h))⟩

/--
**Teorema 1 (constructivo, sin `Classical.choice`):**
en `M_SEP3` (Ramezanian 2013, §3), el anuncio completo `φ_0 ∧ (φ_1 ∨ φ_2 ∨ φ_3)` es
satisfacible junto con `φ_1`, `φ_2` y la ejecutabilidad `exec_SEP`, mientras que `¬φ_3` vale.
-/
theorem F7RAM_modelo_3dias_satisfacible :
    satM M_SEP3 () phi0 ∧
    satM M_SEP3 () phi1 ∧
    satM M_SEP3 () phi2 ∧
    satM M_SEP3 () anuncio_RAM ∧
    satM M_SEP3 () exec_SEP ∧
    satM M_SEP3 () (.neg phi3) := by
  have hm1r : mask1 () .r := fun h => by cases h
  have hm1d2 : mask1 () .d2 := fun h => by cases h
  have hm1d3 : mask1 () .d3 := fun h => by cases h
  have hm2r : mask2 () .r := Or.inl rfl
  have hm2d3 : mask2 () .d3 := Or.inr rfl
  have hk1r : keepAlive M_SEP3 (todoVivo M_SEP3) (.neg p1) () .r := (keep_neg_p1_iff () .r).mpr hm1r
  have hk2r : keepAlive M_SEP3 mask1 (.neg p2) () .r := (keep_neg_p2_iff () .r).mpr hm2r
  -- φ_0
  have hphi0 : satM M_SEP3 () phi0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro C hC
      rcases chain_hit_leaf C hC with h1 | h2 | h3
      · exact ⟨.d1, h1, trivial, Or.inl ((atom_leaf_iff (todoVivo M_SEP3) trivial 1 .d1 (Or.inl rfl) trivial).mpr trivial)⟩
      · exact ⟨.d2, h2, trivial, Or.inr (fun C' hC' => ⟨.d2, hC'.1, beth3.le_refl .d2,
          Or.inl ((atom_leaf_iff (todoVivo M_SEP3) trivial 2 .d2 (Or.inr (Or.inl rfl)) trivial).mpr trivial)⟩)⟩
      · exact ⟨.d3, h3, trivial, Or.inr (fun C' hC' => ⟨.d3, hC'.1, beth3.le_refl .d3,
          Or.inr ((atom_leaf_iff (todoVivo M_SEP3) trivial 3 .d3 (Or.inr (Or.inr rfl)) trivial).mpr trivial)⟩)⟩
    · intro x _ _ ⟨h1, h2⟩
      cases x with
      | r  => exact not_atom_root (todoVivo M_SEP3) trivial 1 .d2 (Or.inr (Or.inl rfl)) trivial (fun h => h) h1
      | d1 => exact (atom_leaf_iff (todoVivo M_SEP3) trivial 2 .d1 (Or.inl rfl) trivial).mp h2
      | d2 => exact (atom_leaf_iff (todoVivo M_SEP3) trivial 1 .d2 (Or.inr (Or.inl rfl)) trivial).mp h1
      | d3 => exact (atom_leaf_iff (todoVivo M_SEP3) trivial 1 .d3 (Or.inr (Or.inr rfl)) trivial).mp h1
    · intro x _ _ ⟨h1, h3⟩
      cases x with
      | r  => exact not_atom_root (todoVivo M_SEP3) trivial 1 .d2 (Or.inr (Or.inl rfl)) trivial (fun h => h) h1
      | d1 => exact (atom_leaf_iff (todoVivo M_SEP3) trivial 3 .d1 (Or.inl rfl) trivial).mp h3
      | d2 => exact (atom_leaf_iff (todoVivo M_SEP3) trivial 1 .d2 (Or.inr (Or.inl rfl)) trivial).mp h1
      | d3 => exact (atom_leaf_iff (todoVivo M_SEP3) trivial 1 .d3 (Or.inr (Or.inr rfl)) trivial).mp h1
    · intro x _ _ ⟨h2, h3⟩
      cases x with
      | r  => exact not_atom_root (todoVivo M_SEP3) trivial 2 .d1 (Or.inl rfl) trivial (fun h => h) h2
      | d1 => exact (atom_leaf_iff (todoVivo M_SEP3) trivial 2 .d1 (Or.inl rfl) trivial).mp h2
      | d2 => exact (atom_leaf_iff (todoVivo M_SEP3) trivial 3 .d2 (Or.inr (Or.inl rfl)) trivial).mp h3
      | d3 => exact (atom_leaf_iff (todoVivo M_SEP3) trivial 2 .d3 (Or.inr (Or.inr rfl)) trivial).mp h2
  -- φ_1
  have hdia_p1 : satM M_SEP3 () (.diaA p1 .top) :=
    ⟨keep_intro trivial trivial (show le3 .r .d1 from trivial)
      ((atom_leaf_iff (todoVivo M_SEP3) trivial 1 .d1 (Or.inl rfl) trivial).mpr trivial), trivial⟩
  have hphi1 : satM M_SEP3 () phi1 := by
    refine ⟨hdia_p1, fun _ _ _ hK => ?_⟩
    exact (atom_leaf_iff (todoVivo M_SEP3) trivial 1 .d2 (Or.inr (Or.inl rfl)) trivial).mp
      (hK () trivial trivial .d2 trivial)
  -- φ_2
  have hdia_np1_p2 : satM M_SEP3 () (.diaA (.neg p1) (.diaA p2 .top)) := by
    refine ⟨hk1r, ?_⟩
    change forces M_SEP3 (.diaA p2 .top) (keepAlive M_SEP3 (todoVivo M_SEP3) (.neg p1)) () .r
    rw [forces_eq_of_alive_iff (.diaA p2 .top) keep_neg_p1_iff () .r]
    exact ⟨keep_intro hm1r hm1d2 (show le3 .r .d2 from trivial)
      ((atom_leaf_iff mask1 hm1r 2 .d2 (Or.inr (Or.inl rfl)) hm1d2).mpr trivial), trivial⟩
  have hphi2 : satM M_SEP3 () phi2 := by
    refine ⟨hdia_np1_p2, hk1r, ?_⟩
    change forces M_SEP3 (.neg (.know p2)) (keepAlive M_SEP3 (todoVivo M_SEP3) (.neg p1)) () .r
    rw [forces_eq_of_alive_iff (.neg (.know p2)) keep_neg_p1_iff () .r]
    intro _ _ _ hK
    exact (atom_leaf_iff mask1 hm1r 2 .d3 (Or.inr (Or.inr rfl)) hm1d3).mp
      (hK () trivial hm1r .d3 hm1d3)
  -- anuncio_RAM
  have hanuncio : satM M_SEP3 () anuncio_RAM :=
    ⟨hphi0, fun C hC => ⟨.r, hC.1, trivial, Or.inl hphi1⟩⟩
  -- exec_SEP
  have hdia_np1 : satM M_SEP3 () (.diaA (.neg p1) .top) := ⟨hk1r, trivial⟩
  have hdia_np1_np2 : satM M_SEP3 () (.diaA (.neg p1) (.diaA (.neg p2) .top)) := by
    refine ⟨hk1r, ?_⟩
    change forces M_SEP3 (.diaA (.neg p2) .top) (keepAlive M_SEP3 (todoVivo M_SEP3) (.neg p1)) () .r
    rw [forces_eq_of_alive_iff (.diaA (.neg p2) .top) keep_neg_p1_iff () .r]
    exact ⟨hk2r, trivial⟩
  have hdia_np1_np2_p3 : satM M_SEP3 () (.diaA (.neg p1) (.diaA (.neg p2) (.diaA p3 .top))) := by
    refine ⟨hk1r, ?_⟩
    change forces M_SEP3 (.diaA (.neg p2) (.diaA p3 .top)) (keepAlive M_SEP3 (todoVivo M_SEP3) (.neg p1)) () .r
    rw [forces_eq_of_alive_iff (.diaA (.neg p2) (.diaA p3 .top)) keep_neg_p1_iff () .r]
    refine ⟨hk2r, ?_⟩
    change forces M_SEP3 (.diaA p3 .top) (keepAlive M_SEP3 mask1 (.neg p2)) () .r
    rw [forces_eq_of_alive_iff (.diaA p3 .top) keep_neg_p2_iff () .r]
    exact ⟨keep_intro hm2r hm2d3 (show le3 .r .d3 from trivial)
      ((atom_leaf_iff mask2 hm2r 3 .d3 (Or.inr (Or.inr rfl)) hm2d3).mpr trivial), trivial⟩
  have hexec : satM M_SEP3 () exec_SEP :=
    ⟨hdia_p1, hdia_np1, hdia_np1_p2, hdia_np1_np2, hdia_np1_np2_p3⟩
  -- ¬φ_3: en M_SEP3 | ¬p_1 | ¬p_2 = {r, d3}, todo nodo vivo fuerza p_3 ⇒ K p_3 vale
  have hnot_phi3 : satM M_SEP3 () (.neg phi3) := by
    intro _ _ _ ⟨_, hroot1, hnegK⟩
    have hnegK' : forces M_SEP3 (.diaA (.neg p2) (.neg (.know p3))) mask1 () .r := by
      have h := hnegK
      change forces M_SEP3 (.diaA (.neg p2) (.neg (.know p3)))
        (keepAlive M_SEP3 (todoVivo M_SEP3) (.neg p1)) () .r at h
      exact (forces_eq_of_alive_iff (.diaA (.neg p2) (.neg (.know p3))) keep_neg_p1_iff () .r).mp h
    rcases hnegK' with ⟨_, hnk2⟩
    have hnk2' : forces M_SEP3 (.neg (.know p3)) mask2 () .r := by
      have h := hnk2
      change forces M_SEP3 (.neg (.know p3)) (keepAlive M_SEP3 mask1 (.neg p2)) () .r at h
      exact (forces_eq_of_alive_iff (.neg (.know p3)) keep_neg_p2_iff () .r).mp h
    apply hnk2' .r hm2r trivial
    intro _ _ _ y hy C hC
    have hd3_mem : C .d3 = true := hC.2.2 .d3 hm2d3 fun z hz => by
      rcases hC.2.1.1 z hz with rfl | rfl <;> exact Or.inl trivial
    refine ⟨.d3, hd3_mem, ?_, trivial⟩
    rcases hy with rfl | rfl <;> trivial
  exact ⟨hphi0, hphi1, hphi2, hanuncio, hexec, hnot_phi3⟩

/--
**Teorema 2 (constructivo, sin `Classical.choice`):**
en `M_SEP3` falla la bivalencia semántica para `p_1`, `p_2` y `p_3` (ni `⊨ p_i` ni `⊨ ¬p_i`),
pero la fórmula objeto `p_3 ∨ ¬p_3` SÍ es forzada en `r` gracias a la barra finita `{d1, d2, d3}`.
-/
theorem F7RAM_no_bivalencia_p3_y_LEM_finito :
    (¬ satM M_SEP3 () p1 ∧ ¬ satM M_SEP3 () (.neg p1)) ∧
    (¬ satM M_SEP3 () p2 ∧ ¬ satM M_SEP3 () (.neg p2)) ∧
    (¬ satM M_SEP3 () p3 ∧ ¬ satM M_SEP3 () (.neg p3)) ∧
    satM M_SEP3 () (.or p3 (.neg p3)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact not_atom_root (todoVivo M_SEP3) trivial 1 .d2 (Or.inr (Or.inl rfl)) trivial (fun h => h)
  · intro hn; exact hn .d1 trivial trivial ((atom_leaf_iff (todoVivo M_SEP3) trivial 1 .d1 (Or.inl rfl) trivial).mpr trivial)
  · exact not_atom_root (todoVivo M_SEP3) trivial 2 .d1 (Or.inl rfl) trivial (fun h => h)
  · intro hn; exact hn .d2 trivial trivial ((atom_leaf_iff (todoVivo M_SEP3) trivial 2 .d2 (Or.inr (Or.inl rfl)) trivial).mpr trivial)
  · exact not_atom_root (todoVivo M_SEP3) trivial 3 .d1 (Or.inl rfl) trivial (fun h => h)
  · intro hn; exact hn .d3 trivial trivial ((atom_leaf_iff (todoVivo M_SEP3) trivial 3 .d3 (Or.inr (Or.inr rfl)) trivial).mpr trivial)
  · intro C hC
    rcases chain_hit_leaf C hC with h1 | h2 | h3
    · exact ⟨.d1, h1, trivial, Or.inr (neg_atom_leaf (todoVivo M_SEP3) trivial 3 .d1 (Or.inl rfl) trivial (fun h => h))⟩
    · exact ⟨.d2, h2, trivial, Or.inr (neg_atom_leaf (todoVivo M_SEP3) trivial 3 .d2 (Or.inr (Or.inl rfl)) trivial (fun h => h))⟩
    · exact ⟨.d3, h3, trivial, Or.inl ((atom_leaf_iff (todoVivo M_SEP3) trivial 3 .d3 (Or.inr (Or.inr rfl)) trivial).mpr trivial)⟩

/-! ## 4. Árbol de Beth infinito: refuta incluso `p_3 ∨ ¬p_3` como fórmula objeto -/

/-- Árbol infinito: tronco `stem 0 ≤ stem 1 ≤ ...` con hoja `leaf n` donde vale `p_3`. -/
inductive NodeInf : Type where
  | stem : Nat → NodeInf
  | leaf : Nat → NodeInf
  deriving DecidableEq

def leInf : NodeInf → NodeInf → Prop
  | .stem m, .stem n => m ≤ n
  | .stem m, .leaf n => m ≤ n
  | .leaf m, .leaf n => m = n
  | .leaf _, .stem _ => False

def bethInf : BethModel where
  Node := NodeInf
  le := leInf
  le_refl := fun x => by cases x with | stem n => exact Nat.le_refl n | leaf _ => rfl
  le_trans := fun {x y z} hxy hyz => by
    cases x <;> cases y <;> cases z <;>
      first
      | exact Nat.le_trans hxy hyz
      | (subst hyz; exact hxy)
      | (subst hxy; exact hyz)
      | exact False.elim hxy
      | exact False.elim hyz
  root := .stem 0
  root_le := fun x => by cases x <;> exact Nat.zero_le _
  val := fun x p => match x, p with | .leaf _, 3 => True | _, _ => False
  val_mono := fun {x y p} hxy hv => by
    cases x <;> cases y <;>
      first | exact False.elim hv | (subst hxy; exact hv) | exact False.elim hxy

def M_inf : BethKripkeModel where
  World := Unit
  rel   := fun _ _ => True
  beth  := fun _ => bethInf

/-- Cadena infinita decidible formada exactamente por el tronco `{stem n}`. -/
def stemChain : NodeInf → Bool
  | .stem _ => true
  | .leaf _ => false

private theorem stemChain_max :
    isMaxChainOn (Θ := bethInf) (fun _ => True) (.stem 0) stemChain := by
  refine ⟨rfl, ⟨fun _ _ => trivial, ?_⟩, ?_⟩
  · intro x y hx hy
    cases x with
    | leaf _ => cases hx
    | stem m =>
      cases y with
      | leaf _ => cases hy
      | stem n =>
        by_cases h : m ≤ n
        · exact Or.inl h
        · exact Or.inr (Nat.le_of_not_le h)
  · intro z _ hz
    cases z with
    | stem _ => rfl
    | leaf k =>
      exfalso
      rcases hz (.stem (k + 1)) rfl with h | h
      · exact Nat.not_succ_le_self k h
      · exact h

/--
**Teorema 3 (constructivo, sin `Classical.choice`):**
en el árbol de Beth infinito `M_inf` (donde ningún nodo del tronco decide `p_3`),
falla incluso el tercero excluido en el lenguaje objeto: `⊭ p_3 ∨ ¬p_3`.
-/
theorem F7RAM_beth_infinito_refuta_LEM_objeto :
    ¬ satM M_inf () (.or p3 (.neg p3)) := by
  intro hb
  rcases hb stemChain stemChain_max with ⟨w, hwC, _, hor⟩
  cases w with
  | leaf _ => cases hwC
  | stem n =>
    rcases hor with hp3 | hnp3
    · rcases hp3 stemChain ⟨rfl, stemChain_max.2.1, stemChain_max.2.2⟩ with ⟨u, huC, _, huv⟩
      cases u with
      | leaf _ => cases huC
      | stem _ => exact huv
    · apply hnp3 (.leaf n) trivial (Nat.le_refl n)
      intro C hC
      exact ⟨.leaf n, hC.1, rfl, trivial⟩

/-! ## 5. Qué ocurre al reponer la lógica clásica (colapso de la salida constructiva) -/

/-- Un modelo Beth–Kripke es clásico si cada mundo tiene un único nodo (la raíz). -/
def esClasico (M : BethKripkeModel) : Prop :=
  ∀ s : M.World, ∀ x : (M.beth s).Node, x = (M.beth s).root

private theorem clasico_atom_iff {M : BethKripkeModel} (hcl : esClasico M)
    (alive : ∀ s : M.World, (M.beth s).Node → Prop) (s : M.World)
    (hroot : alive s (M.beth s).root) (p : Nat) :
    forces M (.atom p) alive s (M.beth s).root ↔ (M.beth s).val (M.beth s).root p := by
  constructor
  · intro hb
    let C : (M.beth s).Node → Bool := fun _ => true
    have hmax : isMaxChainOn (alive s) (M.beth s).root C := by
      refine ⟨rfl, ⟨fun x _ => by rwa [hcl s x], ?_⟩, fun _ _ _ => rfl⟩
      intro x y _ _
      rw [hcl s x, hcl s y]
      exact Or.inl ((M.beth s).le_refl _)
    rcases hb C hmax with ⟨β, _, _, hv⟩
    rwa [hcl s β] at hv
  · intro hv C hC
    exact ⟨(M.beth s).root, hC.1, (M.beth s).le_refl _, hv⟩

private theorem clasico_or_iff {M : BethKripkeModel} (hcl : esClasico M)
    (alive : ∀ s : M.World, (M.beth s).Node → Prop) (s : M.World)
    (hroot : alive s (M.beth s).root) (φ ψ : FormCEPAL) :
    forces M (.or φ ψ) alive s (M.beth s).root ↔
      forces M φ alive s (M.beth s).root ∨ forces M ψ alive s (M.beth s).root := by
  constructor
  · intro hb
    let C : (M.beth s).Node → Bool := fun _ => true
    have hmax : isMaxChainOn (alive s) (M.beth s).root C := by
      refine ⟨rfl, ⟨fun x _ => by rwa [hcl s x], ?_⟩, fun _ _ _ => rfl⟩
      intro x y _ _
      rw [hcl s x, hcl s y]
      exact Or.inl ((M.beth s).le_refl _)
    rcases hb C hmax with ⟨β, _, _, h⟩
    rw [hcl s β] at h
    exact h
  · intro h C hC
    exact ⟨(M.beth s).root, hC.1, (M.beth s).le_refl _, h⟩

private theorem clasico_neg_iff {M : BethKripkeModel} (hcl : esClasico M)
    (alive : ∀ s : M.World, (M.beth s).Node → Prop) (s : M.World)
    (hroot : alive s (M.beth s).root) (φ : FormCEPAL) :
    forces M (.neg φ) alive s (M.beth s).root ↔ ¬ forces M φ alive s (M.beth s).root := by
  constructor
  · intro hn hf
    exact hn (M.beth s).root hroot ((M.beth s).le_refl _) hf
  · intro hnf β _ _ hf
    rw [hcl s β] at hf
    exact hnf hf

private theorem clasico_keep_iff {M : BethKripkeModel} (hcl : esClasico M)
    (alive : ∀ s : M.World, (M.beth s).Node → Prop) (s : M.World) (φ : FormCEPAL) :
    keepAlive M alive φ s (M.beth s).root ↔
      alive s (M.beth s).root ∧ forces M φ alive s (M.beth s).root := by
  constructor
  · intro ⟨hr, hnn⟩
    refine ⟨hr, Classical.byContradiction fun hnf => ?_⟩
    exact hnn fun β _ _ hf => by rw [hcl s β] at hf; exact hnf hf
  · intro ⟨hr, hf⟩
    exact keep_intro hr hr ((M.beth s).le_refl _) hf

private theorem clasico_dia_top_iff {M : BethKripkeModel} (hcl : esClasico M)
    (alive : ∀ s : M.World, (M.beth s).Node → Prop) (s : M.World) (φ : FormCEPAL) :
    forces M (.diaA φ .top) alive s (M.beth s).root ↔
      alive s (M.beth s).root ∧ forces M φ alive s (M.beth s).root := by
  change (keepAlive M alive φ s (M.beth s).root ∧ True) ↔ _
  rw [and_true]
  exact clasico_keep_iff hcl alive s φ

/--
**Teorema 4:** en todo modelo clásico reflexivo de un solo mundo, `anuncio_RAM` es inconsistente.
-/
theorem F7RAM_clasico_1mundo_inconsistente (M : BethKripkeModel) (s : M.World)
    (hcl : esClasico M) (h1 : ∀ t : M.World, t = s) (hrefl : M.rel s s) :
    ¬ satM M s anuncio_RAM := by
  intro ⟨_, hdisj⟩
  let a0 := todoVivo M
  rcases (clasico_or_iff hcl a0 s trivial phi1 (.or phi2 phi3)).mp hdisj with h1f | h23
  · have hp1 : forces M p1 a0 s (M.beth s).root :=
      ((clasico_dia_top_iff hcl a0 s p1).mp h1f.1).2
    apply (clasico_neg_iff hcl a0 s trivial (.know p1)).mp h1f.2
    intro t _ _ β _
    have ht : t = s := h1 t
    subst ht
    rw [hcl t β]
    exact hp1
  · rcases (clasico_or_iff hcl a0 s trivial phi2 phi3).mp h23 with h2f | h3f
    · let a1 := keepAlive M a0 (.neg p1)
      have ha1r : a1 s (M.beth s).root := h2f.1.1
      have hp2 : forces M p2 a1 s (M.beth s).root :=
        ((clasico_dia_top_iff hcl a1 s p2).mp h2f.1.2).2
      apply (clasico_neg_iff hcl a1 s ha1r (.know p2)).mp h2f.2.2
      intro t _ _ β _
      have ht : t = s := h1 t
      subst ht
      rw [hcl t β]
      exact hp2
    · let a1 := keepAlive M a0 (.neg p1)
      let a2 := keepAlive M a1 (.neg p2)
      have ha2r : a2 s (M.beth s).root := h3f.1.2.1
      have hp3 : forces M p3 a2 s (M.beth s).root :=
        ((clasico_dia_top_iff hcl a2 s p3).mp h3f.1.2.2).2
      apply (clasico_neg_iff hcl a2 s ha2r (.know p3)).mp h3f.2.2.2
      intro t _ _ β _
      have ht : t = s := h1 t
      subst ht
      rw [hcl t β]
      exact hp3

/--
**Teorema 5:** en todo modelo clásico, la ejecutabilidad libre `⟨p_1⟩⊤ ∧ ⟨¬p_1⟩⊤` es imposible
(por tanto `exec_SEP` también lo es).
-/
theorem F7RAM_clasico_ejecutabilidad_imposible (M : BethKripkeModel) (s : M.World)
    (hcl : esClasico M) :
    ¬ satM M s (.and (.diaA p1 .top) (.diaA (.neg p1) .top)) ∧
    ¬ satM M s exec_SEP := by
  have h1 : ¬ satM M s (.and (.diaA p1 .top) (.diaA (.neg p1) .top)) := by
    intro ⟨hd1, hdnp1⟩
    have hp1 := ((clasico_dia_top_iff hcl (todoVivo M) s p1).mp hd1).2
    have hnp1 := ((clasico_dia_top_iff hcl (todoVivo M) s (.neg p1)).mp hdnp1).2
    exact (clasico_neg_iff hcl (todoVivo M) s trivial p1).mp hnp1 hp1
  exact ⟨h1, fun ⟨a, b, _⟩ => h1 ⟨a, b⟩⟩

/--
**Teorema 6:** en todo modelo clásico reflexivo y transitivo (S4/S5), si el alumno sabe que
el anuncio es verdadero (`K anuncio_RAM`), la inducción hacia atrás elimina sucesivamente
`p_3`, `p_2` y `p_1`, derivando contradicción con `φ_0`.
-/
theorem F7RAM_clasico_retroceso_K_colapso (M : BethKripkeModel) (s : M.World)
    (hcl : esClasico M)
    (hrefl : ∀ t, M.rel t t)
    (htrans : ∀ {t u v}, M.rel t u → M.rel u v → M.rel t v)
    (hKan : satM M s (.know anuncio_RAM)) :
    False := by
  let a0 := todoVivo M
  let a1 := keepAlive M a0 (.neg p1)
  let a2 := keepAlive M a1 (.neg p2)
  have han : ∀ t, M.rel s t → satM M t anuncio_RAM :=
    fun t hst => hKan t hst trivial (M.beth t).root trivial
  have hno3 : ∀ t, M.rel s t → ¬ (M.beth t).val (M.beth t).root 3 := by
    intro t hst hv3
    have ⟨⟨_, ⟨_, ⟨hn13, hn23⟩⟩⟩, hdisj⟩ := han t hst
    have hnp1 : ¬ (M.beth t).val (M.beth t).root 1 := fun hv1 =>
      (clasico_neg_iff hcl a0 t trivial (.and p1 p3)).mp hn13
        ⟨(clasico_atom_iff hcl a0 t trivial 1).mpr hv1,
         (clasico_atom_iff hcl a0 t trivial 3).mpr hv3⟩
    have hnp2 : ¬ (M.beth t).val (M.beth t).root 2 := fun hv2 =>
      (clasico_neg_iff hcl a0 t trivial (.and p2 p3)).mp hn23
        ⟨(clasico_atom_iff hcl a0 t trivial 2).mpr hv2,
         (clasico_atom_iff hcl a0 t trivial 3).mpr hv3⟩
    rcases (clasico_or_iff hcl a0 t trivial phi1 (.or phi2 phi3)).mp hdisj with h1f | h23
    · exact hnp1 ((clasico_atom_iff hcl a0 t trivial 1).mp ((clasico_dia_top_iff hcl a0 t p1).mp h1f.1).2)
    · rcases (clasico_or_iff hcl a0 t trivial phi2 phi3).mp h23 with h2f | h3f
      · have hpair := (clasico_dia_top_iff hcl a1 t p2).mp h2f.1.2
        exact hnp2 ((clasico_atom_iff hcl a1 t hpair.1 2).mp hpair.2)
      · have ha2t : a2 t (M.beth t).root := h3f.2.2.1
        apply (clasico_neg_iff hcl a2 t ha2t (.know p3)).mp h3f.2.2.2
        intro u htu hu2 β _
        have hsu : M.rel s u := htrans hst htu
        have h1u : a1 u (M.beth u).root := hu2.1
        have hnp1u : ¬ (M.beth u).val (M.beth u).root 1 := fun hv1u =>
          (clasico_neg_iff hcl a0 u trivial p1).mp ((clasico_keep_iff hcl a0 u (.neg p1)).mp h1u).2
            ((clasico_atom_iff hcl a0 u trivial 1).mpr hv1u)
        have hnp2u : ¬ (M.beth u).val (M.beth u).root 2 := fun hv2u =>
          (clasico_neg_iff hcl a1 u h1u p2).mp ((clasico_keep_iff hcl a1 u (.neg p2)).mp hu2).2
            ((clasico_atom_iff hcl a1 u h1u 2).mpr hv2u)
        have horu := (clasico_or_iff hcl a0 u trivial p1 (.or p2 p3)).mp (han u hsu).1.1
        have hv3u : (M.beth u).val (M.beth u).root 3 := by
          rcases horu with hp1u | hor23
          · exact False.elim (hnp1u ((clasico_atom_iff hcl a0 u trivial 1).mp hp1u))
          · rcases (clasico_or_iff hcl a0 u trivial p2 p3).mp hor23 with hp2u | hp3u
            · exact False.elim (hnp2u ((clasico_atom_iff hcl a0 u trivial 2).mp hp2u))
            · exact (clasico_atom_iff hcl a0 u trivial 3).mp hp3u
        rw [hcl u β]
        exact (clasico_atom_iff hcl a2 u hu2 3).mpr hv3u
  have hno2 : ∀ t, M.rel s t → ¬ (M.beth t).val (M.beth t).root 2 := by
    intro t hst hv2
    have ⟨⟨_, ⟨hn12, _⟩⟩, hdisj⟩ := han t hst
    have hnp1 : ¬ (M.beth t).val (M.beth t).root 1 := fun hv1 =>
      (clasico_neg_iff hcl a0 t trivial (.and p1 p2)).mp hn12
        ⟨(clasico_atom_iff hcl a0 t trivial 1).mpr hv1,
         (clasico_atom_iff hcl a0 t trivial 2).mpr hv2⟩
    rcases (clasico_or_iff hcl a0 t trivial phi1 (.or phi2 phi3)).mp hdisj with h1f | h23
    · exact hnp1 ((clasico_atom_iff hcl a0 t trivial 1).mp ((clasico_dia_top_iff hcl a0 t p1).mp h1f.1).2)
    · rcases (clasico_or_iff hcl a0 t trivial phi2 phi3).mp h23 with h2f | h3f
      · have ha1t : a1 t (M.beth t).root := h2f.2.1
        apply (clasico_neg_iff hcl a1 t ha1t (.know p2)).mp h2f.2.2
        intro u htu hu1 β _
        have hsu : M.rel s u := htrans hst htu
        have hnp1u : ¬ (M.beth u).val (M.beth u).root 1 := fun hv1u =>
          (clasico_neg_iff hcl a0 u trivial p1).mp ((clasico_keep_iff hcl a0 u (.neg p1)).mp hu1).2
            ((clasico_atom_iff hcl a0 u trivial 1).mpr hv1u)
        have hnp3u := hno3 u hsu
        have horu := (clasico_or_iff hcl a0 u trivial p1 (.or p2 p3)).mp (han u hsu).1.1
        have hv2u : (M.beth u).val (M.beth u).root 2 := by
          rcases horu with hp1u | hor23
          · exact False.elim (hnp1u ((clasico_atom_iff hcl a0 u trivial 1).mp hp1u))
          · rcases (clasico_or_iff hcl a0 u trivial p2 p3).mp hor23 with hp2u | hp3u
            · exact (clasico_atom_iff hcl a0 u trivial 2).mp hp2u
            · exact False.elim (hnp3u ((clasico_atom_iff hcl a0 u trivial 3).mp hp3u))
        rw [hcl u β]
        exact (clasico_atom_iff hcl a1 u hu1 2).mpr hv2u
      · have hpair := (clasico_dia_top_iff hcl a2 t p3).mp h3f.1.2.2
        exact hno3 t hst ((clasico_atom_iff hcl a2 t hpair.1 3).mp hpair.2)
  have hno1 : ∀ t, M.rel s t → ¬ (M.beth t).val (M.beth t).root 1 := by
    intro t hst _
    have ⟨_, hdisj⟩ := han t hst
    rcases (clasico_or_iff hcl a0 t trivial phi1 (.or phi2 phi3)).mp hdisj with h1f | h23
    · apply (clasico_neg_iff hcl a0 t trivial (.know p1)).mp h1f.2
      intro u htu _ β _
      have hsu : M.rel s u := htrans hst htu
      have horu := (clasico_or_iff hcl a0 u trivial p1 (.or p2 p3)).mp (han u hsu).1.1
      have hv1u : (M.beth u).val (M.beth u).root 1 := by
        rcases horu with hp1u | hor23
        · exact (clasico_atom_iff hcl a0 u trivial 1).mp hp1u
        · rcases (clasico_or_iff hcl a0 u trivial p2 p3).mp hor23 with hp2u | hp3u
          · exact False.elim (hno2 u hsu ((clasico_atom_iff hcl a0 u trivial 2).mp hp2u))
          · exact False.elim (hno3 u hsu ((clasico_atom_iff hcl a0 u trivial 3).mp hp3u))
      rw [hcl u β]
      exact (clasico_atom_iff hcl a0 u trivial 1).mpr hv1u
    · rcases (clasico_or_iff hcl a0 t trivial phi2 phi3).mp h23 with h2f | h3f
      · have hpair := (clasico_dia_top_iff hcl a1 t p2).mp h2f.1.2
        exact hno2 t hst ((clasico_atom_iff hcl a1 t hpair.1 2).mp hpair.2)
      · have hpair := (clasico_dia_top_iff hcl a2 t p3).mp h3f.1.2.2
        exact hno3 t hst ((clasico_atom_iff hcl a2 t hpair.1 3).mp hpair.2)
  have hors := (clasico_or_iff hcl a0 s trivial p1 (.or p2 p3)).mp (han s (hrefl s)).1.1
  rcases hors with hp1s | hor23
  · exact hno1 s (hrefl s) ((clasico_atom_iff hcl a0 s trivial 1).mp hp1s)
  · rcases (clasico_or_iff hcl a0 s trivial p2 p3).mp hor23 with hp2s | hp3s
    · exact hno2 s (hrefl s) ((clasico_atom_iff hcl a0 s trivial 2).mp hp2s)
    · exact hno3 s (hrefl s) ((clasico_atom_iff hcl a0 s trivial 3).mp hp3s)

/-! ## 6. Tautologías clásicas en posets/árboles de Beth finitos y `T`/`Cierre` (F5 Paso 0) -/

/-- Fragmento proposicional puro de `CEPAL` (sin `know`, `boxA` ni `diaA`). -/
def esProposicional : FormCEPAL → Prop
  | .atom _   => True
  | .top      => True
  | .bot      => True
  | .neg φ    => esProposicional φ
  | .and φ ψ  => esProposicional φ ∧ esProposicional ψ
  | .or φ ψ   => esProposicional φ ∧ esProposicional ψ
  | .imp φ ψ  => esProposicional φ ∧ esProposicional ψ
  | .know _   => False
  | .boxA _ _ => False
  | .diaA _ _ => False

/-- Evaluación booleana clásica estándar sobre el fragmento proposicional. -/
def evalBool (v : Nat → Bool) : FormCEPAL → Bool
  | .atom p   => v p
  | .top      => true
  | .bot      => false
  | .neg φ    => !evalBool v φ
  | .and φ ψ  => evalBool v φ && evalBool v ψ
  | .or φ ψ   => evalBool v φ || evalBool v ψ
  | .imp φ ψ  => !evalBool v φ || evalBool v ψ
  | .know _   => false
  | .boxA _ _ => false
  | .diaA _ _ => false

/-- Tautología clásica proposicional: fórmula proposicional verdadera bajo toda valuación booleana. -/
def esTautologiaClasica (φ : FormCEPAL) : Prop :=
  esProposicional φ ∧ ∀ v : Nat → Bool, evalBool v φ = true

/-- Nodo maximal (hoja) de un modelo de Beth. -/
def esHoja (Θ : BethModel) (l : Θ.Node) : Prop :=
  ∀ y, Θ.le l y → y = l

/-- Poset de Beth finito (antisimétrico y enumerado por una lista finita); cubre todo árbol finito. -/
def esPosetFinito (Θ : BethModel) : Prop :=
  (∀ x y, Θ.le x y → Θ.le y x → x = y) ∧ ∃ nodes : List Θ.Node, ∀ x, x ∈ nodes

/-- `beth3` (el árbol de 4 nodos de `M_SEP3`) es un poset finito. -/
theorem beth3_esPosetFinito : esPosetFinito beth3 := by
  refine ⟨?_, [Node3.r, Node3.d1, Node3.d2, Node3.d3], fun x => ?_⟩
  · intro x y hxy hyx
    change le3 x y at hxy; change le3 y x at hyx
    cases x <;> cases y <;> first | rfl | exact False.elim hxy | exact False.elim hyx
  · cases x
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

private noncomputable def addIfComp {Θ : BethModel} (C : Θ.Node → Bool) (z : Θ.Node) :
    Θ.Node → Bool :=
  haveI := Classical.propDecidable (∀ y, C y = true → Θ.le y z ∨ Θ.le z y)
  if ∀ y, C y = true → Θ.le y z ∨ Θ.le z y then
    fun x =>
      haveI := Classical.propDecidable (x = z)
      if x = z then true else C x
  else C

private theorem addIfComp_mono {Θ : BethModel} (C : Θ.Node → Bool) (z x : Θ.Node)
    (hx : C x = true) : addIfComp C z x = true := by
  unfold addIfComp
  by_cases h : ∀ y, C y = true → Θ.le y z ∨ Θ.le z y
  · rw [if_pos h]
    by_cases hxz : x = z
    · rw [if_pos hxz]
    · rw [if_neg hxz]; exact hx
  · rw [if_neg h]; exact hx

private theorem addIfComp_chain {Θ : BethModel} (C : Θ.Node → Bool) (z : Θ.Node)
    (hC : isChainOn (fun _ => True) C) : isChainOn (fun _ => True) (addIfComp C z) := by
  refine ⟨fun _ _ => trivial, ?_⟩
  intro x y hx hy
  unfold addIfComp at hx hy
  by_cases h : ∀ u, C u = true → Θ.le u z ∨ Θ.le z u
  · rw [if_pos h] at hx hy
    by_cases hxz : x = z <;> by_cases hyz : y = z
    · subst hxz; subst hyz; exact Or.inl (Θ.le_refl _)
    · rw [if_neg hyz] at hy
      subst hxz
      rcases h y hy with hyx | hxy
      · exact Or.inr hyx
      · exact Or.inl hxy
    · rw [if_neg hxz] at hx
      subst hyz
      exact h x hx
    · rw [if_neg hxz] at hx; rw [if_neg hyz] at hy
      exact hC.2 x y hx hy
  · rw [if_neg h] at hx hy
    exact hC.2 x y hx hy

private theorem addIfComp_self {Θ : BethModel} (C : Θ.Node → Bool) (z : Θ.Node)
    (h : ∀ y, C y = true → Θ.le y z ∨ Θ.le z y) : addIfComp C z z = true := by
  unfold addIfComp
  rw [if_pos h, if_pos rfl]

private noncomputable def extendChain {Θ : BethModel} (C : Θ.Node → Bool) :
    List Θ.Node → Θ.Node → Bool
  | []      => C
  | z :: zs => extendChain (addIfComp C z) zs

private theorem extendChain_mono {Θ : BethModel} (C : Θ.Node → Bool) (xs : List Θ.Node)
    (x : Θ.Node) (hx : C x = true) : extendChain C xs x = true := by
  induction xs generalizing C with
  | nil => exact hx
  | cons z zs ih => exact ih (addIfComp C z) (addIfComp_mono C z x hx)

private theorem extendChain_chain {Θ : BethModel} (C : Θ.Node → Bool) (xs : List Θ.Node)
    (hC : isChainOn (fun _ => True) C) : isChainOn (fun _ => True) (extendChain C xs) := by
  induction xs generalizing C with
  | nil => exact hC
  | cons z zs ih => exact ih (addIfComp C z) (addIfComp_chain C z hC)

private theorem extendChain_max_in {Θ : BethModel} (C : Θ.Node → Bool) (xs : List Θ.Node)
    (w : Θ.Node) (hw : w ∈ xs)
    (hcomp : ∀ y, extendChain C xs y = true → Θ.le y w ∨ Θ.le w y) :
    extendChain C xs w = true := by
  induction xs generalizing C with
  | nil => cases hw
  | cons z zs ih =>
    rcases List.mem_cons.mp hw with rfl | hmem
    · have hsub : ∀ y, C y = true → Θ.le y w ∨ Θ.le w y := fun y hy =>
        hcomp y (extendChain_mono (addIfComp C w) zs y (addIfComp_mono C w y hy))
      exact extendChain_mono (addIfComp C w) zs w (addIfComp_self C w hsub)
    · exact ih (addIfComp C z) hmem hcomp

private theorem exists_maxChain_extending_pair {Θ : BethModel}
    (nodes : List Θ.Node) (hmem : ∀ x, x ∈ nodes)
    {α β : Θ.Node} (hle : Θ.le α β) :
    ∃ C : Θ.Node → Bool, isMaxChainOn (fun _ => True) α C ∧ C β = true := by
  let C0 : Θ.Node → Bool := fun x =>
    @decide (x = α ∨ x = β) (Classical.propDecidable _)
  have hC0_iff : ∀ x, C0 x = true ↔ x = α ∨ x = β := fun x =>
    @decide_eq_true_iff (x = α ∨ x = β) (Classical.propDecidable _)
  have hC0_ch : isChainOn (fun _ => True) C0 := by
    refine ⟨fun _ _ => trivial, fun x y hx hy => ?_⟩
    rcases (hC0_iff x).mp hx with rfl | rfl <;> rcases (hC0_iff y).mp hy with rfl | rfl
    · exact Or.inl (Θ.le_refl _)
    · exact Or.inl hle
    · exact Or.inr hle
    · exact Or.inl (Θ.le_refl _)
  refine ⟨extendChain C0 nodes, ⟨?_, extendChain_chain C0 nodes hC0_ch, ?_⟩, ?_⟩
  · exact extendChain_mono C0 nodes α ((hC0_iff α).mpr (Or.inl rfl))
  · exact fun z _ hz => extendChain_max_in C0 nodes z (hmem z) hz
  · exact extendChain_mono C0 nodes β ((hC0_iff β).mpr (Or.inr rfl))

private theorem max_in_list_on_chain {Θ : BethModel}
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

private theorem maxChain_has_leaf {Θ : BethModel} (hfin : esPosetFinito Θ)
    {α : Θ.Node} {C : Θ.Node → Bool} (hC : isMaxChainOn (fun _ => True) α C) :
    ∃ l, C l = true ∧ Θ.le α l ∧ esHoja Θ l := by
  rcases hfin with ⟨hanti, nodes, hmem⟩
  rcases max_in_list_on_chain hanti C nodes α hC.1 with ⟨l, hCl, hαl, hmax⟩
  refine ⟨l, hCl, hαl, ?_⟩
  intro y hly
  have hCy : C y = true := hC.2.2 y trivial fun x hCx => by
    rcases hC.2.1.2 x l hCx hCl with hxl | hlx
    · exact Or.inl (Θ.le_trans hxl hly)
    · have hx_eq : x = l := hmax x (hmem x) hCx hlx
      subst hx_eq; exact Or.inl hly
  exact hmax y (hmem y) hCy hly

private theorem exists_leaf_ge {Θ : BethModel} (hfin : esPosetFinito Θ) (α : Θ.Node) :
    ∃ l, Θ.le α l ∧ esHoja Θ l := by
  rcases hfin with ⟨hanti, nodes, hmem⟩
  rcases exists_maxChain_extending_pair nodes hmem (Θ.le_refl α) with ⟨C, hC, _⟩
  rcases maxChain_has_leaf ⟨hanti, nodes, hmem⟩ hC with ⟨l, _, hαl, hleaf⟩
  exact ⟨l, hαl, hleaf⟩

private theorem forces_prop_iff_leaves (M : BethKripkeModel) (s : M.World)
    (hfin : esPosetFinito (M.beth s)) (φ : FormCEPAL) (hp : esProposicional φ) :
    ∀ α : (M.beth s).Node,
      forces M φ (todoVivo M) s α ↔
        ∀ l, esHoja (M.beth s) l → (M.beth s).le α l →
          evalBool (fun p => @Decidable.decide ((M.beth s).val l p) (Classical.propDecidable _)) φ = true := by
  let valAt (l : (M.beth s).Node) (p : Nat) : Bool :=
    @decide ((M.beth s).val l p) (Classical.propDecidable _)
  rcases hfin with ⟨hanti, nodes, hmem⟩
  have hfin' : esPosetFinito (M.beth s) := ⟨hanti, nodes, hmem⟩
  induction φ with
  | atom p =>
    intro α
    constructor
    · intro hb l hleaf hαl
      rcases exists_maxChain_extending_pair nodes hmem hαl with ⟨C, hC, hCl⟩
      rcases hb C hC with ⟨β, hCβ, _, hvalβ⟩
      have hβl : (M.beth s).le β l := by
        rcases hC.2.1.2 β l hCβ hCl with h | h
        · exact h
        · have heq := hleaf β h; subst heq; exact (M.beth s).le_refl β
      exact (@decide_eq_true_iff ((M.beth s).val l p) (Classical.propDecidable _)).mpr
        ((M.beth s).val_mono hβl hvalβ)
    · intro hall C hC
      rcases maxChain_has_leaf hfin' hC with ⟨l, hCl, hαl, hleaf⟩
      exact ⟨l, hCl, hαl,
        (@decide_eq_true_iff ((M.beth s).val l p) (Classical.propDecidable _)).mp (hall l hleaf hαl)⟩
  | top =>
    intro _; exact ⟨fun _ _ _ _ => rfl, fun _ => trivial⟩
  | bot =>
    intro α
    constructor
    · intro h; exact False.elim h
    · intro hall
      rcases exists_leaf_ge hfin' α with ⟨l, hαl, hleaf⟩
      have := hall l hleaf hαl
      cases this
  | neg φ ih =>
    intro α
    have ih' := ih hp
    constructor
    · intro hneg l hleaf hαl
      have hnf : ¬ forces M φ (todoVivo M) s l := hneg l trivial hαl
      have hnb : evalBool (valAt l) φ ≠ true := fun ht =>
        hnf ((ih' l).mpr fun l' hleaf' hll' => by rw [hleaf l' hll']; exact ht)
      change (!evalBool (valAt l) φ) = true
      cases h : evalBool (valAt l) φ <;> first | rfl | exact False.elim (hnb h)
    · intro hall β _ hαβ hf
      rcases exists_leaf_ge hfin' β with ⟨l, hβl, hleaf⟩
      have ht : evalBool (valAt l) φ = true := (ih' β).mp hf l hleaf hβl
      have hneg_l := hall l hleaf ((M.beth s).le_trans hαβ hβl)
      change (!evalBool (valAt l) φ) = true at hneg_l
      rw [ht] at hneg_l; cases hneg_l
  | and φ ψ ih1 ih2 =>
    intro α
    have h1 := ih1 hp.1
    have h2 := ih2 hp.2
    constructor
    · intro ⟨hf1, hf2⟩ l hleaf hαl
      change (evalBool (valAt l) φ && evalBool (valAt l) ψ) = true
      rw [(h1 α).mp hf1 l hleaf hαl, (h2 α).mp hf2 l hleaf hαl]; rfl
    · intro hall
      refine ⟨(h1 α).mpr fun l hleaf hαl => ?_, (h2 α).mpr fun l hleaf hαl => ?_⟩ <;>
      · have h := hall l hleaf hαl
        change (evalBool (valAt l) φ && evalBool (valAt l) ψ) = true at h
        cases hφ : evalBool (valAt l) φ <;> cases hψ : evalBool (valAt l) ψ <;>
          simp_all
  | or φ ψ ih1 ih2 =>
    intro α
    have h1 := ih1 hp.1
    have h2 := ih2 hp.2
    constructor
    · intro hb l hleaf hαl
      rcases exists_maxChain_extending_pair nodes hmem hαl with ⟨C, hC, hCl⟩
      rcases hb C hC with ⟨β, hCβ, _, hor⟩
      have hβl : (M.beth s).le β l := by
        rcases hC.2.1.2 β l hCβ hCl with h | h
        · exact h
        · have heq := hleaf β h; subst heq; exact (M.beth s).le_refl β
      change (evalBool (valAt l) φ || evalBool (valAt l) ψ) = true
      rcases hor with hf1 | hf2
      · rw [(h1 β).mp hf1 l hleaf hβl]; rfl
      · rw [(h2 β).mp hf2 l hleaf hβl]; simp
    · intro hall C hC
      rcases maxChain_has_leaf hfin' hC with ⟨l, hCl, hαl, hleaf⟩
      have h := hall l hleaf hαl
      change (evalBool (valAt l) φ || evalBool (valAt l) ψ) = true at h
      cases hφ : evalBool (valAt l) φ with
      | true =>
        exact ⟨l, hCl, hαl, Or.inl ((h1 l).mpr fun l' _ hll' => by rw [hleaf l' hll']; exact hφ)⟩
      | false =>
        have hψ : evalBool (valAt l) ψ = true := by simpa [hφ] using h
        exact ⟨l, hCl, hαl, Or.inr ((h2 l).mpr fun l' _ hll' => by rw [hleaf l' hll']; exact hψ)⟩
  | imp φ ψ ih1 ih2 =>
    intro α
    have h1 := ih1 hp.1
    have h2 := ih2 hp.2
    constructor
    · intro himp l hleaf hαl
      change (!evalBool (valAt l) φ || evalBool (valAt l) ψ) = true
      cases hφ : evalBool (valAt l) φ with
      | false => rfl
      | true =>
        have hf1 : forces M φ (todoVivo M) s l :=
          (h1 l).mpr fun l' _ hll' => by rw [hleaf l' hll']; exact hφ
        have hf2 : forces M ψ (todoVivo M) s l := himp l trivial hαl hf1
        rw [(h2 l).mp hf2 l hleaf ((M.beth s).le_refl l)]; rfl
    · intro hall β _ hαβ hf1
      refine (h2 β).mpr fun l hleaf hβl => ?_
      have hφ : evalBool (valAt l) φ = true := (h1 β).mp hf1 l hleaf hβl
      have h := hall l hleaf ((M.beth s).le_trans hαβ hβl)
      change (!evalBool (valAt l) φ || evalBool (valAt l) ψ) = true at h
      simpa [hφ] using h
  | know _ => exact False.elim hp
  | boxA _ _ => exact False.elim hp
  | diaA _ _ => exact False.elim hp

/--
**Teorema 7 (F5 Paso 0):** en **todo** poset (y en particular todo árbol) de Beth finito,
toda tautología clásica proposicional es forzada en todos los nodos (y por tanto en la raíz).
Por contraste, `F7RAM_beth_infinito_refuta_LEM_objeto` prueba que en árboles infinitos esto falla.
-/
theorem F7RAM_beth_finito_tautologias_clasicas (M : BethKripkeModel) (s : M.World)
    (hfin : esPosetFinito (M.beth s)) (φ : FormCEPAL) (htaut : esTautologiaClasica φ) :
    (∀ α : (M.beth s).Node, forces M φ (todoVivo M) s α) ∧ satM M s φ := by
  have hall : ∀ α : (M.beth s).Node, forces M φ (todoVivo M) s α := fun α =>
    (forces_prop_iff_leaves M s hfin φ htaut.1 α).mpr fun l _ _ =>
      htaut.2 (fun p => @Decidable.decide ((M.beth s).val l p) (Classical.propDecidable _))
  exact ⟨hall, hall (M.beth s).root⟩

/--
**Teorema 8 (constructivo, sin `Classical.choice`):**
en todo modelo Beth–Kripke reflexivo, el operador `K` satisface factividad `T` y `Cierre` deductivo.
-/
theorem F7RAM_T_y_Cierre_S5 (M : BethKripkeModel) (s : M.World)
    (hrefl : M.rel s s) (φ ψ : FormCEPAL) :
    (satM M s (.know φ) → satM M s φ) ∧
    (satM M s (.know (.imp φ ψ)) → satM M s (.know φ) → satM M s (.know ψ)) :=
  ⟨fun hK => hK s hrefl trivial (M.beth s).root trivial,
   fun hKimp hK t hst _ β _ =>
     hKimp t hst trivial β trivial β trivial ((M.beth t).le_refl β) (hK t hst trivial β trivial)⟩

end SurpriseExam.Familia7RAM
