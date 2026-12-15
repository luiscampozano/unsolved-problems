# F1 — Texto que formaliza cada fórmula

Regla del proyecto: toda fórmula formalizada cita el texto que formaliza, con autor, obra y sección o página.

Luis no tiene acceso a los textos de pago (14-dic-2026). Por eso cada cita lleva una de dos marcas:
- **[DIRECTA]**: leí el texto original, en acceso abierto;
- **[INDIRECTA]**: leí la reconstrucción en la Stanford Encyclopedia of Philosophy (SEP). La fuente es: Brogaard, B. y Salerno, J., "Fitch's Paradox of Knowability", SEP, revisión sustantiva del 7-may-2025, <https://plato.stanford.edu/entries/fitch-paradox/>, consultada el 14-dic-2026.

Las citas indirectas son el punto débil de la fidelidad. Un filósofo con acceso al original debería cotejarlas.

## 1. Núcleo

| Código | Fórmula | Texto | Marca |
|---|---|---|---|
| KP | ∀p (p → ◇Kp) | SEP §2, "K Principle"; Fitch 1963, *JSL* 28:135–142, Teorema 5 (contrapuesto) | INDIRECTA (Fitch) |
| NonO | ∃p (p ∧ ¬Kp) | SEP §1–2 | INDIRECTA |
| T5 | ∃p (p ∧ ¬Kp) ⊢ ∃p (p ∧ ¬◇Kp) | SEP §1, "Theorem 5" | INDIRECTA |
| KParadox | ∀p (p → ◇Kp) ⊢ ∀p (p → Kp) | SEP §2, "K Paradox" | INDIRECTA |
| (A) | K(p ∧ q) ⊢ Kp ∧ Kq | SEP §2 | INDIRECTA |
| (B) | Kp ⊢ p | SEP §2 | INDIRECTA |
| (C) | si ⊢ p entonces ⊢ □p | SEP §2 | INDIRECTA |
| (D) | □¬p ⊢ ¬◇p | SEP §2 | INDIRECTA |
| Prueba | Pasos 1–11 del diario, §1.2 | SEP §2; Artemov y Protopopescu, "Intuitionistic Epistemic Logic", arXiv:1406.1582, §5, Proposición 3 (misma prueba en 5 pasos) | DIRECTA (A&P), INDIRECTA (SEP) |
| Fusión | Lógica TK ⊗ K: K factivo (relación epistémica reflexiva) y □ normal | Wójcik 2026, *LLP* 35:461–497, §3, Teorema 3.1 | DIRECTA |

## 2. Salidas (familias 2–4 del diario, §1.3)

| Código | Salida | Fórmula que se formalizará | Texto | Marca |
|---|---|---|---|---|
| S-INT | Intuicionista (Williamson 1982) | Se rechaza ¬¬p ⊢ p. La prueba solo da ∀p (p → ¬¬Kp). No omnisciencia como ¬∀p (p → Kp) | SEP §3.2 (línea 12) | INDIRECTA |
| S-UND | Indecisión (Percival 1990; réplica de Williamson) | Und: ∃p (¬Kp ∧ ¬K¬p); Percival (iii): ¬∃p (¬Kp ∧ ¬K¬p); Williamson (iv): ¬∀p (Kp ∨ K¬p) | SEP §3.4 | INDIRECTA |
| S-IEL | Lógica epistémica intuicionista (Artemov y Protopopescu) | IEL: lógica intuicionista + K(A→B)→(KA→KB) + A→KA + KA→¬¬A. Teoremas 1.2, 6–9 | arXiv:1406.1582, §3 (Def. 1–2) y §5 | DIRECTA |
| S-PAR | Paraconsistente (Beall 2000) | Kp ∧ ¬Kp puede ser verdadero para algún p (paradoja del conocedor) | SEP §3.5 | INDIRECTA |
| S-CART | Cartesiana (Tennant 1997, cap. 8) | TKP: p → ◇Kp, solo si p es cartesiana ("Kp no es demostrablemente inconsistente") | SEP §5.1 | INDIRECTA |
| S-BAS | Básica (Dummett 2001) | p ↔ ◇Kp, solo si p es básica; la verdad de los compuestos se define por inducción | SEP §5.2 | INDIRECTA |
| S-EDG | Actualidad (Edgington 1985) | EKP: Ap → ◇KAp, con A el operador "en lo actual" | SEP §4.1 | INDIRECTA |
| S-STA | Estable (Artemov y Protopopescu 2013; Wójcik 2026) | (SK) □φ → ◇Kφ (p. 481); (LSK) (φ ∧ ◇□φ) → ◇Kφ (p. 482); condición de marco de la Prop. 6.1(b): ∀x, y (x R□ y → ∃a (x R□ a ∧ ∀b (a R_K b → (y R□ b ∨ b = x)))) | Wójcik 2026, *LLP* 35, pp. 481–483, cotejado sobre la imagen del PDF | DIRECTA |
| S-FAN | Instanciación restringida (Fan 2026) | Sistema S′: la regla ∀E′ solo instancia con fórmulas "especiales", hechas de variables con ¬ y K. El dominio de proposiciones está cerrado bajo complemento relativo y bajo m_K, pero no bajo m_□ ni ∩ ni ∪. Contramodelo de 3 estados | Fan 2026, arXiv:2611.29149, §3 | DIRECTA |
| S-DIN | Dinámica (van Benthem 2004; Balbiani et al. 2008) | "Sabible" = "sabido después de algún anuncio público verdadero". La oración de Moore p ∧ ¬Kp se vuelve falsa al anunciarse | Balbiani et al. 2008, *RSL* 1:305–334, introducción (copia abierta en pure.uva.nl) | DIRECTA (introducción) |
| S-KVA | Falacia modal (Kvanvig 2006) | Kp se lee ∃x∃t Kxpt, no rígido | SEP §4.3 | INDIRECTA |

## 3. Paradojas de venganza (batería D6–D9)

| Código | Venganza | Fórmula | Texto | Marca |
|---|---|---|---|---|
| D6 | Contraejemplo de Williamson (2000) contra TKP | Conjunción p ∧ (Kp → En), con n rígido; líneas 1, 6 y 8 de la SEP | SEP §5.3 | INDIRECTA |
| D7 | Brogaard y Salerno (2002) | SKP: p ↔ ◇Kp + KK: □(Kp → KKp); usa Kp → KKp y ◇KKp → Kp | SEP §5.3 | INDIRECTA |
| D8 | Idealización (Florio y Murzi 2009) | (2) ∃φ (◇φ ∧ □∀x (Kxφ → Ix)); (3) ¬∃x Ix; (4) ¬◇K(q ∧ ¬∃x Ix); esquema general (5) | Florio y Murzi, post-print de Birkbeck (core.ac.uk/download/5606.pdf), §3. **La extracción del PDF deforma los símbolos modales: hay que cotejar la notación** | DIRECTA (notación por cotejar) |
| D9 | Humberstone (1985), varios agentes | De ∀p (p → (K_a p ∨ K_b p)) se sigue que algún agente lo sabe todo | Fan 2026, §2 (reconstrucción de Humberstone) | INDIRECTA (vía Fan) |

## Agregada en §27

| Clave | Texto | Página | Uso | Tipo |
|---|---|---|---|---|
| S-CART2 | Tennant, N. (2001). "Is every truth knowable? Reply to Williamson". *Ratio* 14(3), 263–280 (PDF abierto del autor, u.osu.edu) | p. 263: (◇KC) ∀ϕ([ϕ ∧ ¬(Kϕ ⊢ ⊥)] → ◇Kϕ); "unable to derive absurdity from it modulo any necessarily true propositions" | Lecturas 1 y 2 de `Fitch/TennantSintactico.lean` | DIRECTA |
