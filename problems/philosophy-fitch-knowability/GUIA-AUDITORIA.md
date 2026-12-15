# Guía de auditoría — paradoja de Fitch

**Cómo reproducir:** `./reproducir.sh`, dentro de esta carpeta. Necesita elan (Lean 4.33.1) y Python con `z3-solver==5.4.1.0`.
- El script regenera todos los resultados de Z3 y los archivos de Lean generados.
- Compila Lean, revisa los axiomas de cada teorema de `lean/teoremas.txt` y falla si hay `sorry` o si algún resultado cambia respecto a lo guardado en git.
- Debe terminar en "OK: todo reproduce idéntico (96 teoremas revisados, sin sorry)".

El segundo motor (Isabelle/HOL y Nitpick, `isabelle/`) lo corre el workflow `.github/workflows/filosofia-fitch.yml`.

## Afirmaciones a auditar

| ID | Afirmación | Respaldo |
|---|---|---|
| F1 | KP + K factivo ⊢ omnisciencia (lógica clásica), en Kripke y en la forma de la SEP (A–D) | `Kripke.fitch`, `General.fitch_sep`; Isabelle `fitch` |
| F2 | Sin lógica clásica solo se obtiene p → ¬¬Kp; la prueba no usa ningún axioma | `Kripke.fitch_intuicionista` |
| F3 | KP + ∃p (p ∧ ¬Kp) es inconsistente aun sin lógica clásica | `Kripke.kp_nono_inconsistentes` |
| F4 | Teorema 5 | `Kripke.teorema5`; Isabelle `teorema5` |
| F5 | (C) + (D) solo aportan ◇⊥ = ⊥; con {A, B, ◇⊥=⊥, KP, clásica} basta | `General.CD_implica_DiaBot`, `General.fitch_minimo` |
| F6 | Cada pieza A, B, C, D, KP y CL es necesaria | `z3/menu_piezas.py`; `Contramodelos.cert_sin_*` |
| F7 | Salida de Fan: contramodelo publicado (local) y otro con KP global | `Salidas.fan_*`, `Salidas.fanG_*`; `z3/fan_global.py`; Nitpick `fan_global_sin_omnisciencia` |
| F8 | Paraconsistente: no funciona en LP de 3 valores; sí desde 5 valores | `z3/paraconsistente.py`; `General.kp_sin_ignorancia_total`; `Paraconsistente.cert_paraconsistente` |
| F9 | Williamson (D6) y la réplica de Tennant son ambos válidos | `Venganzas.williamson_valido`, `Venganzas.tennant_replica`; Isabelle `williamson_valido` |
| F10 | Brogaard y Salerno (D7) es válido y la restricción cartesiana no lo bloquea | `Venganzas.brogaard_salerno`, `Venganzas.kp_cartesiana_si_p`; Isabelle `brogaard_salerno` |
| F11 | Idealización (D8): válida sin lógica clásica; LSK y Fan la bloquean | `Agentes.idealizacion_*`; `Idealizacion.*`; `z3/idealizacion.py` |
| F12 | Humberstone (D9): válido; Fan lo bloquea | `Agentes.humberstone`, `Agentes.fh_*`; `z3/fan_humberstone.py` |
| F13 | LSK (Wójcik): corrección de la condición de marco, modelo con NonO | `Estable.*` |
| F15 | Dummett: p ↔ ◇Kp para p básica, compatible con NonO; Kp no cumple el bicondicional | `Venganzas.dummett_*`; `z3/dummett.py` |
| F16 | Idealización frente a Edgington/Kvanvig (la bloquean), la dinámica (cae si (2) vale tras anuncios) y Tennant (cae: la conjunción es cartesiana) | `Cierre.*` |
| F17 | Tennant lectura 1 (Tennant 2001, p. 263): ψ = (p ∧ ¬Kp) ∨ ◇(p ∧ ¬◇Kp) es cartesiana (testigo S5 × S5) y, con TKP para p y ψ, no hay verdad desconocida en modelos de cualquier tamaño, sin axiomas | `TennantSintactico.tennant_lectura1_colapso`, `psi_cartesiana`, `rkT/rmT_equivalencia`, `psi_en_moore`; Isabelle `tennant_lectura1_colapso` |
| F18 | Tennant lectura 2 (cartesiana módulo todas las verdades del modelo): modelo consistente con verdad desconocida | `TennantSintactico.tennant_lectura2_consistente`, `cartesiana2_iff` |
| F19 | LP con KP material: sin verdades desconocidas no contradictorias para todo N; desde 5 valores sí; gluts desconocidos en LP | `LPMaterial.*`, `ParaconsistenteMaterial.M1/M2.cert`; `z3/paraconsistente_material.py` |
| F20 | Las dos lecturas de Tennant valen en semántica intuicionista (inmersión profunda, preorden de información): colapso en todo modelo intuicionista sin axiomas; ψ cartesiana y lectura 2 consistente en modelos intuicionistas discretos | `TennantIntuicionista.*` |
| F21 | Semilla general: si la base C admite q y la semilla (p ∧ ¬Kp) ∨ ◇(q ∧ ¬◇Kq), TKP_C impide toda verdad desconocida; por tanto, la consistencia exige que K◇(q ∧ ¬◇Kq) sea imposible en C para toda q cartesiana | `Semilla.semilla_caracterizacion`, `semilla_necesaria` |
| F22 | El parche atómico (agregar p → ◇Kp a la base) no basta: testigo de 2 mundos con q = ¬p. LSK y Fan son inmunes (criterio interno) | `Semilla.parche_atomico`, `testigo1_*`, `negp_cart_C1`, `inmunidad`, `lsk_inmune`, `fan_inmune` |
| F14 | Tennant con sintaxis: hay modelo de 3 mundos hasta profundidad 3, pero ningún modelo de hasta 6 mundos pasa la profundidad 4 (superado por F17) | `z3/tennant_sintactico.py` (`profundidad4`), `z3/tennant_z3.py`, `z3/tennant_nucleo_insat.py`; `Kripke.moore_variante_no_se_sabe` |

## Sabotajes probados (14-dic-2026)

1. **Quitar KP de la búsqueda de Z3** (comentar `s.add([le(x, Dx(K(x))) ...])` en `z3/menu_piezas.py`). Resultado: `reproducir.sh` falla, porque Lean ya no puede certificar los contramodelos regenerados. **Detectado.**
2. **Romper un paso de la prueba** (en `Kripke.moore_no_se_sabe`, reemplazar la última línea por `exact hw.1.elim`). Resultado: Lean no compila. **Detectado.**

## Sabotajes nuevos (§27)

6. **Hacer p verdadera en el mundo 1 del testigo del parche atómico** (`Semilla.testigo1`). Resultado: fallan `testigo1_en_C1`, `testigo1_theta` y `negp_cart_C1`. **Detectado.**
5. **Cambiar el testigo de ψ** (p en el mundo 0 en vez del 1) en `lean/Fitch/TennantSintactico.lean`. Resultado: `decide` falla en `psi_cartesiana` y en `psi_en_moore`. **Detectado.**

## Sabotajes del auditor externo (Gemini Hydrogen, 14-dic-2026)

3. **Cambiar la tabla K de `sin_A`** en `lean/Fitch/Contramodelos.lean`. Resultado: `decide` falla. **Detectado.**
4. **Quitar la hipótesis de reflexividad** en `lean/Fitch/Kripke.lean`. Resultado: Lean no compila. **Detectado.**

## Resultados no deterministas

`resultados/no_deterministas/` guarda los detalles que dependen del orden en que Z3 devuelve modelos: el modelo intermedio de `tennant_z3.py` y los núcleos de `tennant_nucleo_insat.py`. `reproducir.sh` **no** los compara. Sí compara los veredictos, que son deterministas.

## Qué revisar con más cuidado

- **Fidelidad:** `textos/citas.md` marca cada fórmula como DIRECTA o INDIRECTA. Las indirectas (vía la SEP) son las de Fitch, Tennant, Dummett, Williamson, Edgington, Beall, Kvanvig y Brogaard y Salerno.
- **Lectura semántica de "cartesiana"** (`Salidas.CartesianaEnModelo`): es una aproximación. La versión con sintaxis está acotada.
- **Desviaciones después de ver datos,** fechadas en el diario:
  - `fan_global.py`;
  - el rango de cadenas en `paraconsistente.py`;
  - las condiciones de no trivialidad en `idealizacion.py`;
  - `tennant_sintactico.py`.
- La interpretación (a), (b) o (c) está en `textos/clasificacion.md` y **no** está probada.
