/-!
# F4c — `F4-TOP`: Topología evidencial, derivada de Cantor y núcleo perfecto (`H4`)

Formalización en Lean 4 (sin Mathlib, sin tácticas de decisión nativa y sin axiomas extra).

## Texto que formaliza (ver `textos/citas.md`)

- Baltag, A., Bezhanishvili, N. y Fernández-Duque, D. (2022), *"The Topology of Surprise"*,
  *Proc. KR 2022* 19(1):33–42, DOI `10.24963/kr.2022/4`, §§2–5 (pp. 34–41: base fuerte y
  derivada §2.1, `0⊤` y `⊙⊤` §3, `Infinite Surprise` §4 pp. 39–40, `N` días discretos
  p. 40, y espacios sin puntos aislados §5) `[DIRECTA]`.

## Nota sobre `Infinite Surprise` (p. 39; precisión fechada `2026-12-22`)

Posible errata en la fórmula impresa de KR 2022 p. 39: la fórmula impresa da rango 2;
una variante da el rango 3 que enuncia el texto; la conclusión `d_∞ = ∅` no cambia.

- `F4TOP_infinite_surprise_rango3` formaliza esa variante (`ω² + 1 ↪ ℚ`:
  `{0} ∪ {1/(n+1)} ∪ {1/(n+1) − 1/((n+1)(n+2)(m+2))}`), con `d_1 = {0} ∪ {1/(n+1)}`,
  `d_2 = {0}`, `d_3 = ∅` (rango 3 y `d_∞ = ∅`).
- `F4TOP_A_KR_literal_rango2` formaliza la fórmula impresa (`{0} ∪ {1/n} ∪ {1/(n(n+1))}`),
  que coincide como conjunto con `{0} ∪ {1/k : k ∈ ℕ⁺}` y da rango 2 (`d_1 = {0}`,
  `d_2 = ∅`, `d_∞ = ∅`).
-/

namespace SurpriseExam.Familia4TOP

/-! ## 1. Base fuerte, derivada `d(A)` y núcleo perfecto `d_∞(A)` (§§2–3) -/

/-- Base topológica fuerte (Def. 2.1, KR 2022 p. 34): contiene `X` y cierra intersección binaria. -/
structure BaseFuerte (X : Type) where
  B         : (X → Prop) → Prop
  univ_mem  : B (fun _ => True)
  inter_mem : ∀ U V : X → Prop, B U → B V → B (fun x => U x ∧ V x)

/-- Derivada de Cantor `d(A)` respecto a la base fuerte `T` (p. 35): puntos límite de `A`. -/
def deriv {X : Type} (T : BaseFuerte X) (A : X → Prop) (x : X) : Prop :=
  ∀ U : X → Prop, T.B U → U x → ∃ y : X, U y ∧ A y ∧ y ≠ x

/-- Monotonía de la derivada: `A ⊆ C ⇒ d(A) ⊆ d(C)`. -/
theorem deriv_mono {X : Type} (T : BaseFuerte X) {A C : X → Prop}
    (hAC : ∀ x : X, A x → C x) : ∀ x : X, deriv T A x → deriv T C x := by
  intro x hx U hU hUx
  rcases hx U hU hUx with ⟨y, hUy, hAy, hne⟩
  exact ⟨y, hUy, hAC y hAy, hne⟩

/-- Secuencia descendente de Cantor–Bendixson en etapas finitas: `d^0(A) = A`, `d^{k+1}(A) = A ∩ d(d^k(A))`. -/
def dIter {X : Type} (T : BaseFuerte X) (A : X → Prop) : Nat → X → Prop
  | 0,     x => A x
  | k + 1, x => A x ∧ deriv T (dIter T A k) x

/-- Núcleo perfecto `d_∞(A) = νP.(A ∩ d(P))` (sin Mathlib, vía unión de post-puntos fijos). -/
def dInf {X : Type} (T : BaseFuerte X) (A : X → Prop) (x : X) : Prop :=
  ∃ P : X → Prop, (∀ y : X, P y → A y ∧ deriv T P y) ∧ P x

/--
**Caracterización de `d_∞(A)` como mayor punto fijo de `P ↦ A ∩ d(P)` (Def. p. 35):**
1. Punto fijo: `d_∞(A) = A ∩ d(d_∞(A))`.
2. Mayor post-punto fijo: todo `P ⊆ A ∩ d(P)` satisface `P ⊆ d_∞(A)`.
3. Incluido en toda etapa finita: `d_∞(A) ⊆ d^k(A)` para todo `k : Nat`.
-/
theorem F4TOP_dInf_punto_fijo_maximo {X : Type} (T : BaseFuerte X) (A : X → Prop) :
    (∀ x : X, dInf T A x ↔ A x ∧ deriv T (dInf T A) x) ∧
    (∀ P : X → Prop, (∀ y : X, P y → A y ∧ deriv T P y) → ∀ x : X, P x → dInf T A x) ∧
    (∀ k : Nat, ∀ x : X, dInf T A x → dIter T A k x) := by
  have hmax : ∀ P : X → Prop, (∀ y : X, P y → A y ∧ deriv T P y) →
      ∀ x : X, P x → dInf T A x :=
    fun P hP x hPx => ⟨P, hP, hPx⟩
  have hfix : ∀ x : X, dInf T A x ↔ A x ∧ deriv T (dInf T A) x := by
    intro x
    constructor
    · intro ⟨P, hP, hPx⟩
      have ⟨hAx, hder⟩ := hP x hPx
      exact ⟨hAx, deriv_mono T (fun y hPy => ⟨P, hP, hPy⟩) x hder⟩
    · intro h
      refine ⟨fun y => A y ∧ deriv T (dInf T A) y, ?_, h⟩
      intro y ⟨hAy, hdy⟩
      refine ⟨hAy, ?_⟩
      refine deriv_mono T (fun z hz => ?_) y hdy
      rcases hz with ⟨P, hP, hPz⟩
      exact ⟨(hP z hPz).1, deriv_mono T (fun w hPw => ⟨P, hP, hPw⟩) z (hP z hPz).2⟩
  refine ⟨hfix, hmax, ?_⟩
  intro k
  induction k with
  | zero =>
    intro x hx
    exact ((hfix x).mp hx).1
  | succ k ih =>
    intro x hx
    have ⟨hAx, hdx⟩ := (hfix x).mp hx
    exact ⟨hAx, deriv_mono T ih x hdx⟩

/-! ## 2. `N` días discretos (§§4–5, p. 40): `‖0⊤‖ = X \ {último}` y `d_∞(X) = ∅` -/

/-- Base fuerte de `N` días: `O_i = {x : i ≤ x}` (p. 40). -/
def baseDias (N : Nat) (hN : 0 < N) : BaseFuerte (Fin N) where
  B U := ∃ i : Fin N, U = (fun x => i.val ≤ x.val)
  univ_mem := ⟨⟨0, hN⟩, funext fun x => propext ⟨fun _ => Nat.zero_le _, fun _ => trivial⟩⟩
  inter_mem := by
    intro U V ⟨i, hi⟩ ⟨j, hj⟩
    subst hi; subst hj
    by_cases hij : i.val ≤ j.val
    · refine ⟨j, funext fun x => propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩⟩
    · refine ⟨i, funext fun x => propext ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, by omega⟩⟩⟩

/-- En `N` días discretos, `‖0⊤‖ = X \ {N − 1}` (`∀ N ≥ 1`, p. 40). -/
theorem F4TOP_N_dias_derivada (N : Nat) (hN : 0 < N) (x : Fin N) :
    deriv (baseDias N hN) (fun _ => True) x ↔ x.val < N - 1 := by
  constructor
  · intro hder
    by_cases hlt : x.val < N - 1
    · exact hlt
    · exfalso
      have hlast : x.val = N - 1 := by have := x.isLt; omega
      rcases hder (fun y => x.val ≤ y.val) ⟨x, rfl⟩ (Nat.le_refl _) with ⟨y, hxy, _, hne⟩
      have : y = x := Fin.ext (by have := y.isLt; omega)
      exact hne this
  · intro hlt U ⟨i, hi⟩ hUx
    subst hi
    refine ⟨⟨N - 1, by omega⟩, by change i.val ≤ N - 1; omega, trivial, ?_⟩
    intro heq
    have := congrArg Fin.val heq
    change N - 1 = x.val at this
    omega

/-- En `N` días discretos, la etapa `k` de Cantor–Bendixson es `{x : x + k < N}`. -/
theorem F4TOP_N_dias_iterada (N : Nat) (hN : 0 < N) (k : Nat) (x : Fin N) :
    dIter (baseDias N hN) (fun _ => True) k x ↔ x.val + k < N := by
  induction k generalizing x with
  | zero =>
    constructor
    · intro _; have := x.isLt; omega
    · intro _; trivial
  | succ k ih =>
    constructor
    · intro ⟨_, hder⟩
      rcases hder (fun y => x.val ≤ y.val) ⟨x, rfl⟩ (Nat.le_refl _) with ⟨y, hxy, hdy, hne⟩
      have hy : y.val + k < N := (ih y).mp hdy
      have hvalne : y.val ≠ x.val := fun heq => hne (Fin.ext heq)
      omega
    · intro hlt
      refine ⟨trivial, ?_⟩
      intro U ⟨i, hi⟩ hUx
      subst hi
      refine ⟨⟨x.val + 1, by omega⟩, by change i.val ≤ x.val + 1; omega,
              (ih ⟨x.val + 1, by omega⟩).mpr (by change (x.val + 1) + k < N; omega), ?_⟩
      intro heq
      have := congrArg Fin.val heq
      change x.val + 1 = x.val at this
      omega

/-- En `N` días discretos, el núcleo perfecto es vacío (`‖⊙⊤‖ = d_∞(X) = ∅`, `∀ N ≥ 1`). -/
theorem F4TOP_N_dias_nucleo_vacio (N : Nat) (hN : 0 < N) :
    ∀ x : Fin N, ¬ dInf (baseDias N hN) (fun _ => True) x := by
  intro x hx
  have hNstep := (F4TOP_dInf_punto_fijo_maximo (baseDias N hN) (fun _ => True)).2.2 N x hx
  have hbad := (F4TOP_N_dias_iterada N hN N x).mp hNstep
  omega

/-! ## 3. Espacios sin puntos aislados y ejemplos no paradójicos (§5) -/

/-- Espacio perfecto: ningún punto es aislado en `X`. -/
def sinAislados {X : Type} (T : BaseFuerte X) : Prop :=
  ∀ x : X, deriv T (fun _ => True) x

/-- **Teorema general (`H4`):** si `X` no tiene puntos aislados, `d_∞(X) = X`. -/
theorem F4TOP_sin_aislados_nucleo_total {X : Type} (T : BaseFuerte X)
    (hperf : sinAislados T) : ∀ x : X, dInf T (fun _ => True) x :=
  fun _ => ⟨fun _ => True, fun y _ => ⟨trivial, hperf y⟩, trivial⟩

/-- Ejemplo 1: bloque indiscreto de 2 puntos (no-`T_0`), `d_∞(X) = X`. -/
def baseIndiscreto2 : BaseFuerte (Fin 2) where
  B U := U = (fun _ => True)
  univ_mem := rfl
  inter_mem := by
    intro U V hU hV
    subst hU; subst hV
    exact funext fun _ => propext ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

theorem F4TOP_indiscreto_2_nucleo_total :
    ∀ x : Fin 2, dInf baseIndiscreto2 (fun _ => True) x := by
  apply F4TOP_sin_aislados_nucleo_total
  intro x U hU _
  subst hU
  match x with
  | ⟨0, _⟩ => exact ⟨1, trivial, trivial, fun h => by have := congrArg Fin.val h; change 1 = 0 at this; omega⟩
  | ⟨1, _⟩ => exact ⟨0, trivial, trivial, fun h => by have := congrArg Fin.val h; change 0 = 1 at this; omega⟩

/-- Ejemplo 2: topología cofinita sobre `Nat`, `d_∞(Nat) = Nat`. -/
def baseCofinitaNat : BaseFuerte Nat where
  B U := ∃ b : Nat, ∀ n : Nat, b ≤ n → U n
  univ_mem := ⟨0, fun _ _ => trivial⟩
  inter_mem := by
    intro U V ⟨b1, h1⟩ ⟨b2, h2⟩
    refine ⟨b1 + b2, fun n hn => ⟨h1 n (by omega), h2 n (by omega)⟩⟩

theorem F4TOP_cofinita_Nat_nucleo_total :
    ∀ x : Nat, dInf baseCofinitaNat (fun _ => True) x := by
  apply F4TOP_sin_aislados_nucleo_total
  intro x U ⟨b, hb⟩ _
  refine ⟨b + x + 1, hb _ (by omega), trivial, by omega⟩

/-! ## 4. Racionales `Q` e `Infinite Surprise` (rango 3, `d_∞ = ∅`, §§4–5, pp. 39–40) -/

/-- Racionales ligeros sin Mathlib (denominador estrictamente positivo). -/
structure Q where
  num  : Int
  den  : Nat
  hden : 0 < den

def Q.lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

private theorem Q.lt_irrefl (a : Q) : ¬ Q.lt a a :=
  Int.lt_irrefl _

private theorem Q.lt_asymm {a b : Q} (h : Q.lt a b) : ¬ Q.lt b a :=
  Int.lt_asymm h

private theorem Q.lt_trans {a b c : Q} (hab : Q.lt a b) (hbc : Q.lt b c) : Q.lt a c := by
  unfold Q.lt at *
  have hcp : (0 : Int) < (c.den : Int) := Int.natCast_pos.mpr c.hden
  have hap : (0 : Int) < (a.den : Int) := Int.natCast_pos.mpr a.hden
  have hbp : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr b.hden
  have h1 : (a.num * (b.den : Int)) * (c.den : Int) < (b.num * (a.den : Int)) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right hab hcp
  have h2 : (b.num * (c.den : Int)) * (a.den : Int) < (c.num * (b.den : Int)) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right hbc hap
  have hmid : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have h3 : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
    have hl : (a.num * (c.den : Int)) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    have hr : (c.num * (a.den : Int)) * (b.den : Int) = (c.num * (b.den : Int)) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
    rw [hl, hr]
    exact Int.lt_trans h1 (hmid ▸ h2)
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hbp)

def Q.max (a b : Q) : Q :=
  if a.num * (b.den : Int) < b.num * (a.den : Int) then b else a

def Q.min (a b : Q) : Q :=
  if a.num * (b.den : Int) < b.num * (a.den : Int) then a else b

private theorem Q.lt_max_iff (a b x : Q) :
    Q.lt (Q.max a b) x ↔ Q.lt a x ∧ Q.lt b x := by
  unfold Q.max
  by_cases h : a.num * (b.den : Int) < b.num * (a.den : Int)
  · simp only [h, ↓reduceIte]
    exact ⟨fun hbx => ⟨Q.lt_trans h hbx, hbx⟩, fun ⟨_, hbx⟩ => hbx⟩
  · simp only [h, ↓reduceIte]
    have hba : b.num * (a.den : Int) ≤ a.num * (b.den : Int) := Int.not_lt.mp h
    constructor
    · intro hax
      refine ⟨hax, ?_⟩
      unfold Q.lt at *
      have hap : (0 : Int) < (a.den : Int) := Int.natCast_pos.mpr a.hden
      have hbp : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr b.hden
      have hxp : (0 : Int) < (x.den : Int) := Int.natCast_pos.mpr x.hden
      have h1 : (b.num * (a.den : Int)) * (x.den : Int) ≤ (a.num * (b.den : Int)) * (x.den : Int) :=
        Int.mul_le_mul_of_nonneg_right hba (Int.le_of_lt hxp)
      have h2 : (a.num * (x.den : Int)) * (b.den : Int) < (x.num * (a.den : Int)) * (b.den : Int) :=
        Int.mul_lt_mul_of_pos_right hax hbp
      have hl : (b.num * (x.den : Int)) * (a.den : Int) = (b.num * (a.den : Int)) * (x.den : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (x.den : Int) (a.den : Int), ← Int.mul_assoc]
      have hm : (a.num * (b.den : Int)) * (x.den : Int) = (a.num * (x.den : Int)) * (b.den : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (x.den : Int), ← Int.mul_assoc]
      have hr : (x.num * (b.den : Int)) * (a.den : Int) = (x.num * (a.den : Int)) * (b.den : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
      have h3 : (b.num * (x.den : Int)) * (a.den : Int) < (x.num * (b.den : Int)) * (a.den : Int) := by
        rw [hl, hr]; exact Int.lt_of_le_of_lt h1 (hm ▸ h2)
      exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hap)
    · exact fun ⟨hax, _⟩ => hax

private theorem Q.min_lt_iff (a b x : Q) :
    Q.lt x (Q.min a b) ↔ Q.lt x a ∧ Q.lt x b := by
  unfold Q.min
  by_cases h : a.num * (b.den : Int) < b.num * (a.den : Int)
  · simp only [h, ↓reduceIte]
    exact ⟨fun hxa => ⟨hxa, Q.lt_trans hxa h⟩, fun ⟨hxa, _⟩ => hxa⟩
  · simp only [h, ↓reduceIte]
    have hba : b.num * (a.den : Int) ≤ a.num * (b.den : Int) := Int.not_lt.mp h
    constructor
    · intro hxb
      refine ⟨?_, hxb⟩
      unfold Q.lt at *
      have hap : (0 : Int) < (a.den : Int) := Int.natCast_pos.mpr a.hden
      have hbp : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr b.hden
      have hxp : (0 : Int) < (x.den : Int) := Int.natCast_pos.mpr x.hden
      have h1 : (x.num * (b.den : Int)) * (a.den : Int) < (b.num * (x.den : Int)) * (a.den : Int) :=
        Int.mul_lt_mul_of_pos_right hxb hap
      have h2 : (b.num * (a.den : Int)) * (x.den : Int) ≤ (a.num * (b.den : Int)) * (x.den : Int) :=
        Int.mul_le_mul_of_nonneg_right hba (Int.le_of_lt hxp)
      have hl : (x.num * (a.den : Int)) * (b.den : Int) = (x.num * (b.den : Int)) * (a.den : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
      have hm : (b.num * (x.den : Int)) * (a.den : Int) = (b.num * (a.den : Int)) * (x.den : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (x.den : Int) (a.den : Int), ← Int.mul_assoc]
      have hr : (a.num * (x.den : Int)) * (b.den : Int) = (a.num * (b.den : Int)) * (x.den : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (x.den : Int) (b.den : Int), ← Int.mul_assoc]
      have h3 : (x.num * (a.den : Int)) * (b.den : Int) < (a.num * (x.den : Int)) * (b.den : Int) := by
        rw [hl, hr]; exact Int.lt_of_lt_of_le (hm ▸ h1) h2
      exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hbp)
    · exact fun ⟨_, hxb⟩ => hxb

/-- Base fuerte generada por intervalos abiertos racionales `(a, b)` sobre un subconjunto de `Q`. -/
def baseIntervalosQ {X : Type} (f : X → Q) : BaseFuerte X where
  B U := U = (fun _ => True) ∨ ∃ a b : Q, U = (fun x => Q.lt a (f x) ∧ Q.lt (f x) b)
  univ_mem := Or.inl rfl
  inter_mem := by
    intro U V hU hV
    rcases hU with rfl | ⟨a1, b1, rfl⟩
    · rcases hV with rfl | ⟨a2, b2, rfl⟩
      · left; exact funext fun _ => propext ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
      · right; exact ⟨a2, b2, funext fun _ => propext ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩⟩
    · rcases hV with rfl | ⟨a2, b2, rfl⟩
      · right; exact ⟨a1, b1, funext fun _ => propext ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩⟩
      · right
        refine ⟨Q.max a1 a2, Q.min b1 b2, funext fun x => propext ?_⟩
        rw [Q.lt_max_iff, Q.min_lt_iff]
        exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1, h3⟩, h2, h4⟩, fun ⟨⟨h1, h3⟩, h2, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩

/-- Punto medio `(x + b) / 2` en `Q`. -/
def Q.mid (x b : Q) : Q where
  num  := x.num * (b.den : Int) + b.num * (x.den : Int)
  den  := 2 * x.den * b.den
  hden := Nat.mul_pos (Nat.mul_pos (by omega) x.hden) b.hden

/-- Ejemplo 3 (opcional): sobre `ℚ` con intervalos abiertos racionales, `d_∞(ℚ) = ℚ`. -/
theorem F4TOP_racionales_nucleo_total :
    ∀ x : Q, dInf (baseIntervalosQ id) (fun _ => True) x := by
  apply F4TOP_sin_aislados_nucleo_total
  intro x U hU hx
  rcases hU with rfl | ⟨a, b, rfl⟩
  · let y : Q := ⟨x.num + (x.den : Int), x.den, x.hden⟩
    refine ⟨y, trivial, trivial, ?_⟩
    intro hyx
    have : x.num + (x.den : Int) = x.num := congrArg Q.num hyx
    have : (0 : Int) < (x.den : Int) := Int.natCast_pos.mpr x.hden
    omega
  · have ⟨hax, hxb⟩ := hx
    let y : Q := Q.mid x b
    have hxy : Q.lt x y := by
      unfold Q.lt y Q.mid
      have hxp : (0 : Int) < (x.den : Int) := Int.natCast_pos.mpr x.hden
      have h1 : x.num * (b.den : Int) < b.num * (x.den : Int) := hxb
      have hcast : ((2 * x.den * b.den : Nat) : Int) = 2 * (x.den : Int) * (b.den : Int) := by
        push_cast; rfl
      rw [hcast]
      have hmul : (x.num * (b.den : Int) + x.num * (b.den : Int)) * (x.den : Int) <
          (x.num * (b.den : Int) + b.num * (x.den : Int)) * (x.den : Int) :=
        Int.mul_lt_mul_of_pos_right (Int.add_lt_add_left h1 _) hxp
      have heq : x.num * (2 * (x.den : Int) * (b.den : Int)) =
          (x.num * (b.den : Int) + x.num * (b.den : Int)) * (x.den : Int) := by
        have h2 : (2 : Int) * (x.den : Int) * (b.den : Int) =
            (b.den : Int) * (x.den : Int) + (b.den : Int) * (x.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (x.den : Int) (b.den : Int), Int.two_mul]
        rw [h2, Int.mul_add, ← Int.mul_assoc, Int.add_mul]
      rw [heq]; exact hmul
    have hyb : Q.lt y b := by
      unfold Q.lt y Q.mid
      have hbp : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr b.hden
      have h1 : x.num * (b.den : Int) < b.num * (x.den : Int) := hxb
      have hcast : ((2 * x.den * b.den : Nat) : Int) = 2 * (x.den : Int) * (b.den : Int) := by
        push_cast; rfl
      rw [hcast]
      have hmul : (x.num * (b.den : Int) + b.num * (x.den : Int)) * (b.den : Int) <
          (b.num * (x.den : Int) + b.num * (x.den : Int)) * (b.den : Int) :=
        Int.mul_lt_mul_of_pos_right (Int.add_lt_add_right h1 _) hbp
      have heq : b.num * (2 * (x.den : Int) * (b.den : Int)) =
          (b.num * (x.den : Int) + b.num * (x.den : Int)) * (b.den : Int) := by
        rw [Int.two_mul, Int.add_mul, Int.mul_add, ← Int.mul_assoc, Int.add_mul]
      rw [heq]; exact hmul
    refine ⟨y, ⟨Q.lt_trans hax hxy, hyb⟩, trivial, ?_⟩
    intro hyx
    rw [hyx] at hxy
    exact Q.lt_irrefl x hxy

/-- Puntos de `Infinite Surprise` con tipo de orden `ω² + 1` (rango 3 exacto, `d_∞ = ∅`). -/
inductive PtInf : Type where
  | zero : PtInf
  | inv  : Nat → PtInf
  | sub  : Nat → Nat → PtInf
  deriving DecidableEq

/-- Incrustación `PtInf ↪ Q`: `zero ↦ 0`, `inv n ↦ 1/(n+1)`, `sub n m ↦ 1/(n+1) − 1/((n+1)(n+2)(m+2))`. -/
def valPtInf : PtInf → Q
  | .zero    => ⟨0, 1, by omega⟩
  | .inv n   => ⟨1, n + 1, by omega⟩
  | .sub n m =>
      ⟨((n + 2) * (m + 2) - 1 : Nat), (n + 1) * (n + 2) * (m + 2),
       Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)⟩

private theorem ptInf_zero_lt_inv (n : Nat) : Q.lt (valPtInf .zero) (valPtInf (.inv n)) := by
  unfold Q.lt valPtInf; dsimp; omega

private theorem ptInf_inv_lt_inv {n k : Nat} (h : k < n) :
    Q.lt (valPtInf (.inv n)) (valPtInf (.inv k)) := by
  unfold Q.lt valPtInf; dsimp; omega

private theorem ptInf_inv_succ_lt_sub (n m : Nat) :
    Q.lt (valPtInf (.inv (n + 1))) (valPtInf (.sub n m)) := by
  unfold Q.lt valPtInf; dsimp
  have h1 : ((n + 2) * (m + 2) - 1 : Nat) ≥ (n + 1) * (m + 2) + 1 := by
    have : (n + 2) * (m + 2) = (n + 1) * (m + 2) + (m + 2) := Nat.succ_mul (n + 1) (m + 2)
    omega
  have h2 : (n + 1) * (n + 2) * (m + 2) < ((n + 2) * (m + 2) - 1) * (n + 2) := by
    have hmul : ((n + 1) * (m + 2)) * (n + 2) < ((n + 2) * (m + 2) - 1) * (n + 2) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have heq : (n + 1) * (n + 2) * (m + 2) = (n + 1) * (m + 2) * (n + 2) := by
      rw [Nat.mul_assoc, Nat.mul_comm (n + 2) (m + 2), ← Nat.mul_assoc]
    rw [heq]; exact hmul
  exact Int.ofNat_lt.mpr (by simpa [Nat.mul_assoc, Nat.one_mul] using h2)

private theorem ptInf_sub_lt_inv (n m : Nat) :
    Q.lt (valPtInf (.sub n m)) (valPtInf (.inv n)) := by
  unfold Q.lt valPtInf; dsimp
  have h1 : ((n + 2) * (m + 2) - 1 : Nat) < (n + 2) * (m + 2) := by
    have : 1 ≤ (n + 2) * (m + 2) := Nat.mul_pos (by omega) (by omega)
    omega
  have h2 : ((n + 2) * (m + 2) - 1) * (n + 1) < (n + 1) * (n + 2) * (m + 2) := by
    have hmul : ((n + 2) * (m + 2) - 1) * (n + 1) < ((n + 2) * (m + 2)) * (n + 1) :=
      Nat.mul_lt_mul_of_pos_right h1 (by omega)
    have heq : ((n + 2) * (m + 2)) * (n + 1) = (n + 1) * (n + 2) * (m + 2) := by
      rw [Nat.mul_comm, Nat.mul_assoc]
    rw [heq] at hmul; exact hmul
  exact Int.ofNat_lt.mpr (by simpa [Nat.one_mul] using h2)

private theorem ptInf_sub_mono_m (n : Nat) {m1 m2 : Nat} (h : m1 < m2) :
    Q.lt (valPtInf (.sub n m1)) (valPtInf (.sub n m2)) := by
  unfold Q.lt valPtInf; dsimp
  have hp1 : 0 < (n + 1) * (n + 2) := Nat.mul_pos (by omega) (by omega)
  have hge1 : 1 ≤ (n + 2) * (m1 + 2) := Nat.mul_pos (by omega) (by omega)
  have hge2 : 1 ≤ (n + 2) * (m2 + 2) := Nat.mul_pos (by omega) (by omega)
  have hlt_m : m1 + 2 < m2 + 2 := by omega
  -- ((n+2)(m1+2) - 1)(m2+2) < ((n+2)(m2+2) - 1)(m1+2) ⟺ m1+2 < m2+2
  have hcore : ((n + 2) * (m1 + 2) - 1) * (m2 + 2) < ((n + 2) * (m2 + 2) - 1) * (m1 + 2) := by
    have hl : ((n + 2) * (m1 + 2) - 1) * (m2 + 2) + (m2 + 2) = (n + 2) * (m1 + 2) * (m2 + 2) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hge1]
    have hr : ((n + 2) * (m2 + 2) - 1) * (m1 + 2) + (m1 + 2) = (n + 2) * (m1 + 2) * (m2 + 2) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hge2, Nat.mul_assoc, Nat.mul_comm (m2 + 2) (m1 + 2), ← Nat.mul_assoc]
    omega
  have hfull : ((n + 2) * (m1 + 2) - 1) * ((n + 1) * (n + 2) * (m2 + 2)) <
      ((n + 2) * (m2 + 2) - 1) * ((n + 1) * (n + 2) * (m1 + 2)) := by
    have heq1 : ((n + 2) * (m1 + 2) - 1) * ((n + 1) * (n + 2) * (m2 + 2)) =
        (((n + 2) * (m1 + 2) - 1) * (m2 + 2)) * ((n + 1) * (n + 2)) := by
      rw [Nat.mul_comm ((n + 1) * (n + 2)) (m2 + 2), ← Nat.mul_assoc]
    have heq2 : ((n + 2) * (m2 + 2) - 1) * ((n + 1) * (n + 2) * (m1 + 2)) =
        (((n + 2) * (m2 + 2) - 1) * (m1 + 2)) * ((n + 1) * (n + 2)) := by
      rw [Nat.mul_comm ((n + 1) * (n + 2)) (m1 + 2), ← Nat.mul_assoc]
    rw [heq1, heq2]
    exact Nat.mul_lt_mul_of_pos_right hcore hp1
  exact Int.ofNat_lt.mpr hfull

private theorem ptInf_inv_le_of_le {n k : Nat} (h : n ≤ k) :
    ∀ x : Q, Q.lt (valPtInf (.inv n)) x → Q.lt (valPtInf (.inv k)) x := by
  by_cases heq : n = k
  · subst heq; exact fun _ hx => hx
  · exact fun _ hx => Q.lt_trans (ptInf_inv_lt_inv (by omega)) hx

/-- Auxiliar: `zero` es punto límite de `{inv n}` en `baseIntervalosQ valPtInf`. -/
private theorem ptInf_zero_lim_inv :
    deriv (baseIntervalosQ valPtInf) (fun x => x = .zero ∨ ∃ n, x = .inv n) .zero := by
  intro U hU hU0
  rcases hU with rfl | ⟨a, b, rfl⟩
  · exact ⟨.inv 0, trivial, Or.inr ⟨0, rfl⟩, by decide⟩
  · have ⟨ha0, h0b⟩ := hU0
    have hbp : (0 : Int) < b.num := by
      unfold Q.lt valPtInf at h0b; dsimp at h0b; omega
    let n : Nat := b.den
    have hinb : Q.lt (valPtInf (.inv n)) b := by
      unfold Q.lt valPtInf; dsimp
      have h1 : (b.den : Int) < ((n + 1 : Nat) : Int) := by change (b.den : Int) < (b.den : Int) + 1; omega
      have h2 : (b.den : Int) * 1 ≤ ((n + 1 : Nat) : Int) * b.num := by
        have hle1 : (b.den : Int) ≤ ((n + 1 : Nat) : Int) := Int.le_of_lt h1
        have hle2 : (1 : Int) ≤ b.num := by omega
        calc (b.den : Int) * 1
            ≤ ((n + 1 : Nat) : Int) * 1 := Int.mul_le_mul_of_nonneg_right hle1 (by omega)
          _ ≤ ((n + 1 : Nat) : Int) * b.num := Int.mul_le_mul_of_nonneg_left hle2 (by omega)
      have hstrict : 1 * (b.den : Int) < b.num * ((n + 1 : Nat) : Int) := by
        have hstep : (b.den : Int) * 1 < ((n + 1 : Nat) : Int) * 1 := Int.mul_lt_mul_of_pos_right h1 (by omega)
        have hstep2 : ((n + 1 : Nat) : Int) * 1 ≤ ((n + 1 : Nat) : Int) * b.num :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        rw [Int.mul_comm 1 (b.den : Int), Int.mul_comm b.num ((n + 1 : Nat) : Int)]
        exact Int.lt_of_lt_of_le hstep hstep2
      exact hstrict
    exact ⟨.inv n, ⟨Q.lt_trans ha0 (ptInf_zero_lt_inv n), hinb⟩, Or.inr ⟨n, rfl⟩, by intro h; cases h⟩

/-- Auxiliar: `inv n` es punto límite de `{sub n m}` en `baseIntervalosQ valPtInf`. -/
private theorem ptInf_inv_lim_sub (n : Nat) :
    deriv (baseIntervalosQ valPtInf) (fun _ => True) (.inv n) := by
  intro U hU hUi
  rcases hU with rfl | ⟨a, b, rfl⟩
  · exact ⟨.sub n 0, trivial, trivial, by intro h; cases h⟩
  · have ⟨hai, hib⟩ := hUi
    let m : Nat := a.den
    have hasub : Q.lt a (valPtInf (.sub n m)) := by
      unfold Q.lt valPtInf at hai ⊢; dsimp at hai ⊢
      -- hai : a.num * (↑n + 1) < 1 * ↑a.den
      have hai' : a.num * ((n + 1 : Nat) : Int) < (a.den : Int) := by
        have h : a.num * ((n + 1 : Nat) : Int) < 1 * (a.den : Int) := by push_cast; exact hai
        rwa [Int.one_mul] at h
      have hgap : (1 : Int) ≤ (a.den : Int) - a.num * ((n + 1 : Nat) : Int) := by omega
      have hprod : (a.den : Int) < ((a.den : Int) - a.num * ((n + 1 : Nat) : Int)) * (((n + 2) * (m + 2) : Nat) : Int) := by
        have hbig : (a.den : Int) < (((n + 2) * (m + 2) : Nat) : Int) := by
          have h1 : m + 2 ≤ (n + 2) * (m + 2) := by
            have := Nat.mul_le_mul_right (m + 2) (show 1 ≤ n + 2 by omega)
            simpa using this
          have h2 : a.den < m + 2 := by change a.den < a.den + 2; omega
          exact Int.ofNat_lt.mpr (by omega)
        have hge : 1 * (((n + 2) * (m + 2) : Nat) : Int) ≤
            ((a.den : Int) - a.num * ((n + 1 : Nat) : Int)) * (((n + 2) * (m + 2) : Nat) : Int) :=
          Int.mul_le_mul_of_nonneg_right hgap (by omega)
        rw [Int.one_mul] at hge
        exact Int.lt_of_lt_of_le hbig hge
      have hge1 : 1 ≤ (n + 2) * (m + 2) := Nat.mul_pos (by omega) (by omega)
      have hcast_sub : (((n + 2) * (m + 2) - 1 : Nat) : Int) = (((n + 2) * (m + 2) : Nat) : Int) - 1 :=
        Int.ofNat_sub hge1
      have hgoal_cast : a.num * (((n + 1) * (n + 2) * (m + 2) : Nat) : Int) <
          (((n + 2) * (m + 2) - 1 : Nat) : Int) * (a.den : Int) := by
        rw [hcast_sub]
        have hcast_den : (((n + 1) * (n + 2) * (m + 2) : Nat) : Int) =
            ((n + 1 : Nat) : Int) * (((n + 2) * (m + 2) : Nat) : Int) := by
          rw [Int.natCast_mul, Int.natCast_mul, Int.mul_assoc, ← Int.natCast_mul]
        rw [hcast_den]
        have hrw1 : a.num * (((n + 1 : Nat) : Int) * (((n + 2) * (m + 2) : Nat) : Int)) =
            (a.num * ((n + 1 : Nat) : Int)) * (((n + 2) * (m + 2) : Nat) : Int) := by
          rw [← Int.mul_assoc]
        have hrw2 : ((((n + 2) * (m + 2) : Nat) : Int) - 1) * (a.den : Int) =
            (a.den : Int) * (((n + 2) * (m + 2) : Nat) : Int) - (a.den : Int) := by
          rw [Int.sub_mul, Int.one_mul, Int.mul_comm]
        rw [hrw1, hrw2]
        have hsub := Int.sub_mul (a.den : Int) (a.num * ((n + 1 : Nat) : Int)) (((n + 2) * (m + 2) : Nat) : Int)
        omega
      push_cast at hgoal_cast
      exact hgoal_cast
    exact ⟨.sub n m, ⟨hasub, Q.lt_trans (ptInf_sub_lt_inv n m) hib⟩, trivial, by intro h; cases h⟩

/--
**`Infinite Surprise` (Baltag et al. KR 2022, §4 pp. 39–40, rango 3 exacto, `d_∞ = ∅`):**
sobre `PtInf` (`ω² + 1 ↪ ℚ`), la primera derivada elimina todos los puntos `sub n m`
(dejando `{zero} ∪ {inv n}`), la segunda elimina todos los `inv n` (dejando `{zero}`),
la tercera vacía el espacio, y el núcleo perfecto `d_∞` es vacío.
-/
theorem F4TOP_infinite_surprise_rango3 :
    let T := baseIntervalosQ valPtInf
    (∀ x : PtInf, dIter T (fun _ => True) 1 x ↔ x = .zero ∨ ∃ n, x = .inv n) ∧
    (∀ x : PtInf, dIter T (fun _ => True) 2 x ↔ x = .zero) ∧
    (∀ x : PtInf, ¬ dIter T (fun _ => True) 3 x) ∧
    ((∃ x : PtInf, dIter T (fun _ => True) 0 x) ∧
     (∃ x : PtInf, dIter T (fun _ => True) 1 x) ∧
     (∃ x : PtInf, dIter T (fun _ => True) 2 x)) ∧
    (∀ x : PtInf, ¬ dInf T (fun _ => True) x) := by
  intro T
  have hd1 : ∀ x : PtInf, dIter T (fun _ => True) 1 x ↔ x = .zero ∨ ∃ n, x = .inv n := by
    intro x
    cases x with
    | zero =>
      exact ⟨fun _ => Or.inl rfl, fun _ => ⟨trivial, deriv_mono T (fun _ _ => trivial) .zero ptInf_zero_lim_inv⟩⟩
    | inv n =>
      exact ⟨fun _ => Or.inr ⟨n, rfl⟩, fun _ => ⟨trivial, ptInf_inv_lim_sub n⟩⟩
    | sub n m =>
      refine ⟨fun ⟨_, hder⟩ => ?_, fun h => by rcases h with h | ⟨_, h⟩ <;> cases h⟩
      let a : Q := match m with | 0 => valPtInf (.inv (n + 1)) | m' + 1 => valPtInf (.sub n m')
      let b : Q := valPtInf (.sub n (m + 1))
      have ha_lt : Q.lt a (valPtInf (.sub n m)) := by
        cases m with
        | zero => exact ptInf_inv_succ_lt_sub n 0
        | succ m' => exact ptInf_sub_mono_m n (Nat.lt_succ_self m')
      have hb_gt : Q.lt (valPtInf (.sub n m)) b := ptInf_sub_mono_m n (Nat.lt_succ_self m)
      have hU : T.B (fun y => Q.lt a (valPtInf y) ∧ Q.lt (valPtInf y) b) := Or.inr ⟨a, b, rfl⟩
      rcases hder _ hU ⟨ha_lt, hb_gt⟩ with ⟨y, ⟨hay, hyb⟩, _, hne⟩
      exfalso
      have hzero_le_a : Q.lt (valPtInf .zero) a := by
        cases m with
        | zero => exact ptInf_zero_lt_inv (n + 1)
        | succ m' => exact Q.lt_trans (ptInf_zero_lt_inv (n + 1)) (ptInf_inv_succ_lt_sub n m')
      have hinv_le_a : ∀ k, n + 1 ≤ k → Q.lt (valPtInf (.inv k)) a ∨ valPtInf (.inv k) = a := by
        intro k hk
        cases m with
        | zero =>
          by_cases heq : n + 1 = k
          · right; subst heq; rfl
          · left; exact ptInf_inv_lt_inv (by omega)
        | succ m' =>
          left
          have h1 : Q.lt (valPtInf (.inv (n + 1))) (valPtInf (.sub n m')) := ptInf_inv_succ_lt_sub n m'
          by_cases heq : n + 1 = k
          · subst heq; exact h1
          · exact Q.lt_trans (ptInf_inv_lt_inv (by omega)) h1
      cases y with
      | zero => exact Q.lt_asymm hzero_le_a hay
      | inv k =>
        by_cases hkn : k ≤ n
        · have hge : Q.lt (valPtInf (.sub n (m + 1))) (valPtInf (.inv k)) := by
            by_cases heq : k = n
            · subst heq; exact ptInf_sub_lt_inv k (m + 1)
            · exact Q.lt_trans (ptInf_sub_lt_inv n (m + 1)) (ptInf_inv_lt_inv (by omega))
          exact Q.lt_asymm hge hyb
        · rcases hinv_le_a k (by omega) with hlt | heq
          · exact Q.lt_asymm hlt hay
          · rw [heq] at hay; exact Q.lt_irrefl a hay
      | sub k j =>
        by_cases hlt : k < n
        · have h1 := Q.lt_trans (ptInf_sub_lt_inv n (m + 1)) (ptInf_inv_le_of_le (by omega) _ (ptInf_inv_succ_lt_sub k j))
          have hbad : Q.lt b (valPtInf (.sub k j)) := by
            have hk1 : k + 1 ≤ n := by omega
            have hs : Q.lt (valPtInf (.inv n)) (valPtInf (.sub k j)) := by
              by_cases heq : k + 1 = n
              · subst heq; exact ptInf_inv_succ_lt_sub k j
              · exact Q.lt_trans (ptInf_inv_lt_inv (by omega)) (ptInf_inv_succ_lt_sub k j)
            exact Q.lt_trans (ptInf_sub_lt_inv n (m + 1)) hs
          exact Q.lt_asymm hbad hyb
        · by_cases hgt : n < k
          · have hsub_lt : Q.lt (valPtInf (.sub k j)) (valPtInf (.inv (n + 1))) := by
              by_cases heq : k = n + 1
              · subst heq; exact ptInf_sub_lt_inv (n + 1) j
              · exact Q.lt_trans (ptInf_sub_lt_inv k j) (ptInf_inv_lt_inv (by omega))
            have hle_a : Q.lt (valPtInf (.sub k j)) a := by
              cases m with
              | zero => exact hsub_lt
              | succ m' => exact Q.lt_trans hsub_lt (ptInf_inv_succ_lt_sub n m')
            exact Q.lt_asymm hle_a hay
          · have heq : k = n := by omega
            subst heq
            have hjm : j < m + 1 := by
              by_cases h1 : j < m + 1
              · exact h1
              · by_cases h2 : j = m + 1
                · subst h2; exact False.elim (Q.lt_irrefl _ hyb)
                · exact False.elim (Q.lt_asymm (ptInf_sub_mono_m k (by omega)) hyb)
            cases m with
            | zero =>
              have : j = 0 := by omega
              subst this; exact hne rfl
            | succ m' =>
              have hgt_m : m' < j := by
                by_cases h1 : m' < j
                · exact h1
                · by_cases h2 : j = m'
                  · subst h2; exact False.elim (Q.lt_irrefl _ hay)
                  · exact False.elim (Q.lt_asymm (ptInf_sub_mono_m k (by omega)) hay)
              have : j = m' + 1 := by omega
              subst this; exact hne rfl
  have hd2 : ∀ x : PtInf, dIter T (fun _ => True) 2 x ↔ x = .zero := by
    intro x
    cases x with
    | zero =>
      exact ⟨fun _ => rfl, fun _ => ⟨trivial, deriv_mono T (fun y hy => (hd1 y).mpr hy) .zero ptInf_zero_lim_inv⟩⟩
    | inv n =>
      refine ⟨fun ⟨_, hder⟩ => ?_, fun h => by cases h⟩
      let a : Q := valPtInf (.inv (n + 1))
      let b : Q := match n with | 0 => ⟨2, 1, by omega⟩ | n' + 1 => valPtInf (.inv n')
      have ha_lt : Q.lt a (valPtInf (.inv n)) := ptInf_inv_lt_inv (Nat.lt_succ_self n)
      have hb_gt : Q.lt (valPtInf (.inv n)) b := by
        cases n with
        | zero => unfold Q.lt valPtInf b; dsimp; omega
        | succ n' => exact ptInf_inv_lt_inv (Nat.lt_succ_self n')
      rcases hder _ (Or.inr ⟨a, b, rfl⟩) ⟨ha_lt, hb_gt⟩ with ⟨y, ⟨hay, hyb⟩, hy1, hne⟩
      exfalso
      rcases (hd1 y).mp hy1 with rfl | ⟨k, rfl⟩
      · exact Q.lt_asymm (ptInf_zero_lt_inv (n + 1)) hay
      · by_cases hlt : k < n
        · cases n with
          | zero => omega
          | succ n' =>
            by_cases heq : k = n'
            · subst heq; exact Q.lt_irrefl _ hyb
            · exact Q.lt_asymm (ptInf_inv_lt_inv (by omega)) hyb
        · by_cases heq : k = n
          · subst heq; exact hne rfl
          · by_cases heq2 : k = n + 1
            · subst heq2; exact Q.lt_irrefl _ hay
            · exact Q.lt_asymm (ptInf_inv_lt_inv (by omega)) hay
    | sub n m =>
      refine ⟨fun ⟨_, hder⟩ => ?_, fun h => by cases h⟩
      have hd1_sub := deriv_mono T (fun y hy => (hd1 y).mp hy |> fun _ => trivial) (.sub n m) hder
      have hbad := (hd1 (.sub n m)).mp ⟨trivial, hd1_sub⟩
      rcases hbad with h | ⟨_, h⟩ <;> cases h
  have hd3 : ∀ x : PtInf, ¬ dIter T (fun _ => True) 3 x := by
    intro x ⟨_, hder⟩
    rcases hder (fun _ => True) (Or.inl rfl) trivial with ⟨y, _, hy2, hne⟩
    have hy0 : y = .zero := (hd2 y).mp hy2
    subst hy0
    -- Si x ≠ zero, basta aislar x de zero con un intervalo abierto positivo
    have hpos : Q.lt (valPtInf .zero) (valPtInf x) := by
      cases x with
      | zero => exact False.elim (hne rfl)
      | inv n => exact ptInf_zero_lt_inv n
      | sub n m => exact Q.lt_trans (ptInf_zero_lt_inv (n + 1)) (ptInf_inv_succ_lt_sub n m)
    let b : Q := ⟨2, 1, by omega⟩
    have hxb : Q.lt (valPtInf x) b := by
      cases x with
      | zero => exact False.elim (hne rfl)
      | inv n => unfold Q.lt valPtInf b; dsimp; omega
      | sub n m =>
        have h1 : Q.lt (valPtInf (.sub n m)) (valPtInf (.inv n)) := ptInf_sub_lt_inv n m
        have h2 : Q.lt (valPtInf (.inv n)) b := by unfold Q.lt valPtInf b; dsimp; omega
        exact Q.lt_trans h1 h2
    rcases hder _ (Or.inr ⟨valPtInf .zero, b, rfl⟩) ⟨hpos, hxb⟩ with ⟨z, ⟨hz0, _⟩, hz2, _⟩
    have hz_eq : z = .zero := (hd2 z).mp hz2
    subst hz_eq
    exact Q.lt_irrefl _ hz0
  refine ⟨hd1, hd2, hd3, ?_, ?_⟩
  · exact ⟨⟨.zero, trivial⟩, ⟨.zero, (hd1 .zero).mpr (Or.inl rfl)⟩, ⟨.zero, (hd2 .zero).mpr rfl⟩⟩
  · intro x hx
    exact hd3 x ((F4TOP_dInf_punto_fijo_maximo T (fun _ => True)).2.2 3 x hx)

/-- Conjunto literal impreso en KR 2022 p. 39: `{0} ∪ {1/n} ∪ {1/(n(n+1))} = {0} ∪ {1/k : k ∈ ℕ⁺}`. -/
inductive PtLit : Type where
  | zero : PtLit
  | inv  : Nat → PtLit
  deriving DecidableEq

def valPtLit : PtLit → Q
  | .zero  => ⟨0, 1, by omega⟩
  | .inv n => ⟨1, n + 1, by omega⟩

/--
Nota neutra sobre la fórmula impresa en KR 2022 p. 39 (`{0} ∪ {1/n} ∪ {1/(n(n+1))}`):
como `n(n+1) ∈ ℕ⁺`, coincide como conjunto con `PtLit = {0} ∪ {1/k : k ∈ ℕ⁺}`, cuya
derivada primera es `{0}` y cuya segunda derivada es `∅` (rango 2, `d_∞ = ∅`).
-/
theorem F4TOP_A_KR_literal_rango2 :
    let T := baseIntervalosQ valPtLit
    (∀ x : PtLit, dIter T (fun _ => True) 1 x ↔ x = .zero) ∧
    (∀ x : PtLit, ¬ dIter T (fun _ => True) 2 x) ∧
    (∀ x : PtLit, ¬ dInf T (fun _ => True) x) := by
  intro T
  have hd1 : ∀ x : PtLit, dIter T (fun _ => True) 1 x ↔ x = .zero := by
    intro x
    cases x with
    | zero =>
      refine ⟨fun _ => rfl, fun _ => ⟨trivial, ?_⟩⟩
      intro U hU hU0
      rcases hU with rfl | ⟨a, b, rfl⟩
      · exact ⟨.inv 0, trivial, trivial, by decide⟩
      · have ⟨ha0, h0b⟩ := hU0
        have hbp : (0 : Int) < b.num := by unfold Q.lt valPtLit at h0b; dsimp at h0b; omega
        let n : Nat := b.den
        have h0in : Q.lt (valPtLit .zero) (valPtLit (.inv n)) := by unfold Q.lt valPtLit; dsimp; omega
        have hinb : Q.lt (valPtLit (.inv n)) b := by
          unfold Q.lt valPtLit; dsimp
          have h1 : (b.den : Int) < (n : Int) + 1 := by change (b.den : Int) < (b.den : Int) + 1; omega
          have hstep : (b.den : Int) * 1 < ((n : Int) + 1) * 1 := Int.mul_lt_mul_of_pos_right h1 (by omega)
          have hstep2 : ((n : Int) + 1) * 1 ≤ ((n : Int) + 1) * b.num :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          rw [Int.mul_comm 1 (b.den : Int), Int.mul_comm b.num ((n : Int) + 1)]
          exact Int.lt_of_lt_of_le hstep hstep2
        exact ⟨.inv n, ⟨Q.lt_trans ha0 h0in, hinb⟩, trivial, by intro h; cases h⟩
    | inv n =>
      refine ⟨fun ⟨_, hder⟩ => ?_, fun h => by cases h⟩
      let a : Q := valPtLit (.inv (n + 1))
      let b : Q := match n with | 0 => ⟨2, 1, by omega⟩ | n' + 1 => valPtLit (.inv n')
      have ha_lt : Q.lt a (valPtLit (.inv n)) := by
        unfold Q.lt a valPtLit; dsimp; simp only [Int.one_mul]; omega
      have hb_gt : Q.lt (valPtLit (.inv n)) b := by
        cases n with
        | zero => unfold Q.lt b valPtLit; dsimp; omega
        | succ n' => unfold Q.lt b valPtLit; dsimp; simp only [Int.one_mul]; omega
      rcases hder _ (Or.inr ⟨a, b, rfl⟩) ⟨ha_lt, hb_gt⟩ with ⟨y, ⟨hay, hyb⟩, _, hne⟩
      exfalso
      cases y with
      | zero => unfold Q.lt a valPtLit at hay; dsimp at hay; simp only [Int.zero_mul] at hay; omega
      | inv k =>
        by_cases hlt : k < n
        · cases n with
          | zero => omega
          | succ n' =>
            unfold Q.lt b valPtLit at hyb; dsimp at hyb; simp only [Int.one_mul] at hyb; omega
        · by_cases heq : k = n
          · subst heq; exact hne rfl
          · unfold Q.lt a valPtLit at hay; dsimp at hay; simp only [Int.one_mul] at hay; omega
  have hd2 : ∀ x : PtLit, ¬ dIter T (fun _ => True) 2 x := by
    intro x ⟨_, hder⟩
    cases x with
    | zero =>
      rcases hder (fun _ => True) (Or.inl rfl) trivial with ⟨y, _, hy1, hne⟩
      exact hne ((hd1 y).mp hy1)
    | inv n =>
      have hpos : Q.lt (valPtLit .zero) (valPtLit (.inv n)) := by unfold Q.lt valPtLit; dsimp; omega
      let b : Q := ⟨2, 1, by omega⟩
      have hxb : Q.lt (valPtLit (.inv n)) b := by unfold Q.lt valPtLit b; dsimp; omega
      rcases hder _ (Or.inr ⟨valPtLit .zero, b, rfl⟩) ⟨hpos, hxb⟩ with ⟨z, ⟨hz0, _⟩, hz1, _⟩
      have hz_eq : z = .zero := (hd1 z).mp hz1
      subst hz_eq
      exact Q.lt_irrefl _ hz0
  refine ⟨hd1, hd2, ?_⟩
  intro x hx
  exact hd2 x ((F4TOP_dInf_punto_fijo_maximo T (fun _ => True)).2.2 2 x hx)

end SurpriseExam.Familia4TOP
