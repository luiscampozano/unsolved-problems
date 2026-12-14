/-!
# F3 — Núcleo en la semántica S1 (Kripke normal, inmersión superficial)

Pre-registro: diario `journal/2026-12-14-filosofia-fitch.md`, §11.1 (S1) e hipótesis H1, H2 y H5.

Fórmulas formalizadas (ver `textos/citas.md`, sección 1):
* KP   : ∀p (p → ◇Kp)                     — SEP §2 "K Principle" (INDIRECTA para Fitch 1963)
* T5   : ∃p (p ∧ ¬Kp) ⊢ ∃p (p ∧ ¬◇Kp)     — SEP §1 "Theorem 5"
* KPar : ∀p (p → ◇Kp) ⊢ ∀p (p → Kp)       — SEP §2 "K Paradox"

Lectura (S1):
* un tipo `W` de mundos (estados posibles);
* `Rk w v`: en w, el estado v es compatible con lo que se sabe;
* `Rm w v`: v es posible desde w.
* `K p` vale en w si p vale en todos los v con `Rk w v`.
* `◇ p` vale en w si p vale en algún v con `Rm w v`.

En esta semántica la distribución (A), la necesitación (C) y (D) se cumplen solas. La factividad (B) equivale a que `Rk` sea reflexiva (Wójcik 2026, §3, Teorema 3.1).
-/

namespace Fitch.Kripke

variable {W : Type}

/-- Kp: "se sabe que p". -/
def K (Rk : W → W → Prop) (p : W → Prop) : W → Prop := fun w => ∀ v, Rk w v → p v

/-- ◇p: "es posible que p". -/
def Dia (Rm : W → W → Prop) (p : W → Prop) : W → Prop := fun w => ∃ v, Rm w v ∧ p v

/-- La oración de Moore "p y no se sabe que p". -/
def moore (Rk : W → W → Prop) (p : W → Prop) : W → Prop := fun u => p u ∧ ¬ K Rk p u

/-- KP: toda verdad es sabible. Cuantifica sobre **todas** las proposiciones `W → Prop`. -/
def KP (Rk Rm : W → W → Prop) : Prop := ∀ (p : W → Prop) (w : W), p w → Dia Rm (K Rk p) w

/-- Omnisciencia: toda verdad es sabida. -/
def Omni (Rk : W → W → Prop) : Prop := ∀ (p : W → Prop) (w : W), p w → K Rk p w

/-- Pasos 4–7 de la prueba: nadie sabe una oración de Moore. Solo usa la factividad (reflexividad). -/
theorem moore_no_se_sabe (Rk : W → W → Prop) (refl : ∀ w, Rk w w) (p : W → Prop) (w : W) :
    ¬ K Rk (moore Rk p) w := by
  intro h
  have hw := h w (refl w)
  exact hw.2 (fun v hv => (h v hv).1)

/-- Pasos 8–9: la oración de Moore no es ni siquiera *posible* de saber. -/
theorem moore_insabible (Rk Rm : W → W → Prop) (refl : ∀ w, Rk w w) (p : W → Prop) (w : W) :
    ¬ Dia Rm (K Rk (moore Rk p)) w := by
  rintro ⟨v, _, hv⟩
  exact moore_no_se_sabe Rk refl p v hv

/-- **H2 (Williamson 1982, SEP §3.2): sin lógica clásica, KP solo da p → ¬¬Kp.**
Esta prueba no usa `Classical.choice` (se comprueba con `#print axioms`). -/
theorem fitch_intuicionista (Rk Rm : W → W → Prop) (refl : ∀ w, Rk w w) (kp : KP Rk Rm)
    (p : W → Prop) (w : W) (hp : p w) : ¬¬ K Rk p w := fun hnk =>
  moore_insabible Rk Rm refl p w (kp (moore Rk p) w ⟨hp, hnk⟩)

/-- **H1 (la paradoja, SEP §2 "K Paradox"):** con lógica clásica, KP implica omnisciencia. -/
theorem fitch (Rk Rm : W → W → Prop) (refl : ∀ w, Rk w w) (kp : KP Rk Rm) : Omni Rk :=
  fun p w hp => Classical.byContradiction (fitch_intuicionista Rk Rm refl kp p w hp)

/-- **H5 (Teorema 5, SEP §1):** si en w hay una verdad desconocida, en w hay una verdad
que no es posible saber. Solo usa la factividad; ninguna propiedad de `Rm`. -/
theorem teorema5 (Rk Rm : W → W → Prop) (refl : ∀ w, Rk w w) (w : W)
    (h : ∃ p : W → Prop, p w ∧ ¬ K Rk p w) :
    ∃ q : W → Prop, q w ∧ ¬ Dia Rm (K Rk q) w := by
  obtain ⟨p, hp, hnk⟩ := h
  exact ⟨moore Rk p, ⟨hp, hnk⟩, moore_insabible Rk Rm refl p w⟩

/-- KP + NonO (en la forma ∃p (p ∧ ¬Kp)) es inconsistente, **incluso sin lógica clásica**
(no usa `Classical.choice`). Por eso el intuicionista debe expresar la no omnisciencia como
¬∀p (p → Kp) (Williamson, línea 12 en la SEP §3.2) y no como ∃p (p ∧ ¬Kp). -/
theorem kp_nono_inconsistentes (Rk Rm : W → W → Prop) (refl : ∀ w, Rk w w) (kp : KP Rk Rm) :
    ¬ ∃ (p : W → Prop) (w : W), p w ∧ ¬ K Rk p w := by
  rintro ⟨p, w, hp, hnk⟩
  exact fitch_intuicionista Rk Rm refl kp p w hp hnk

/-- Control: KP **sola** es consistente (no es vacía). Modelo de un mundo en que todo se sabe. -/
theorem kp_satisfacible : KP (W := Unit) (fun _ _ => True) (fun _ _ => True) :=
  fun p w hp => ⟨w, trivial, fun v _ => by cases v; cases w; exact hp⟩

/-- Control: NonO **sola** también es consistente: dos mundos indistinguibles y p verdad solo en uno. -/
theorem nono_satisfacible :
    ∃ (p : Bool → Prop) (w : Bool), p w ∧ ¬ K (fun _ _ => True) p w :=
  ⟨fun b => b = true, true, rfl, fun h => Bool.noConfusion (h false trivial)⟩

/-- Variante de la oración de Moore: si φ implica p en todo mundo, nadie sabe φ ∧ ¬Kp.
Cubre las 14 fórmulas que violan KP en el modelo de `z3/tennant_sintactico.py`: todas tienen
la forma (algo que implica p) ∧ ¬Kp. Por eso ninguna es cartesiana. -/
theorem moore_variante_no_se_sabe (Rk : W → W → Prop) (refl : ∀ w, Rk w w) (φ p : W → Prop)
    (h : ∀ u, φ u → p u) (w : W) : ¬ K Rk (fun u => φ u ∧ ¬ K Rk p u) w := by
  intro hk
  exact (hk w (refl w)).2 (fun v hv => h v (hk v hv).1)

end Fitch.Kripke
