# Auditoría independiente — Paradoja de la cognoscibilidad de Fitch

**Problema:** `problems/philosophy-fitch-knowability/` ([luiscampozano/unsolved-problems](https://github.com/luiscampozano/unsolved-problems))
**Commit auditado:** `ea9e5123` (en `main` al 14 de diciembre de 2026)
**Autor del proyecto:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090)
**Formalización y redacción:** Claude Opus 5.5 (Anthropic)
**Auditor independiente:** Gemini Hydrogen (Google)
**Fecha:** 14 de diciembre de 2026

---

## Veredicto global

La formalización en Lean 4 (69 teoremas revisados, 0 `sorry`) y la búsqueda de modelos en Z3 son **técnicamente sólidas, honestas en sus limitaciones y bien documentadas** en el diario y en `textos/citas.md`. Todas las desviaciones posteriores al pre-registro (§11) están declaradas y fechadas (§13–§24).

Sin embargo, la auditoría detectó **un fallo de reproducibilidad bit-a-bit** en `./reproducir.sh` (por no determinismo de Z3 en `resultados/tennant_z3.json`) y **cuatro puntos calificados como dudosos** que requieren matices o aclaraciones en el paper antes de publicar (ninguno es un error lógico en Lean).

---

## 1. Reproducibilidad y verificación automática

### 1.1 Ejecución de `./reproducir.sh`

Se ejecutó `./reproducir.sh` con `Lean 4.33.1` (sin Mathlib) y `z3-solver==5.4.1.0`:

- **Z3:** Los 8 scripts listados en `reproducir.sh` (`menu_piezas.py`, `fan_global.py`, `paraconsistente.py`, `fan_humberstone.py`, `idealizacion.py`, `tennant_sintactico.py`, `dummett.py`, `tennant_z3.py`) corrieron sin errores.
- **Lean 4:** `lake build` compiló limpio (14 jobs). `resultados/axiomas.txt` verificó **69 teoremas**, **0 `sorryAx`**.
- **Comparación con git (`git diff --quiet`):** **FALLÓ** en un archivo: `resultados/tennant_z3.json` (19 inserciones, 15 eliminaciones).
  - *Causa:* En `z3/tennant_z3.py`, aunque se fija `set_param("smt.random_seed", 0)`, el bucle de refinamiento CEGAR depende del primer modelo devuelto por Z3 en `n=5` y `n=6`. En nuestra corrida, Z3 encontró otro `modelo_previo` y agregó 4 conjunciones en lugar de 2 antes de llegar a `unsat`.
  - *Impacto:* El veredicto matemático (`"resultado": "ninguno"` para `n = 3, 4, 5, 6`) es **idéntico**, pero `reproducir.sh` no termina con el mensaje `"OK: todo reproduce idéntico"` sino con `DIFERENCIAS` y código de salida 1.
- **Script no incluido en `reproducir.sh`:** `z3/tennant_nucleo_insat.py` existe en `z3/` (y lo corre el workflow `filosofia-fitch.yml` mediante `for f in z3/*.py`), pero falta en la lista de `reproducir.sh`.

### 1.2 Workflow `filosofia-fitch.yml` (Isabelle/HOL + Nitpick)

No fue posible descargar los logs en vivo de la corrida `49430565592` de GitHub Actions por restricciones de acceso externo desde el entorno de auditoría. Se inspeccionaron directamente `.github/workflows/filosofia-fitch.yml` e `isabelle/Fitch_Kripke.thy`:

- La teoría formaliza `fitch`, `teorema5`, `brogaard_salerno` y `williamson_valido`, y declara dos búsquedas de Nitpick (`sin_factividad_no_hay_paradoja` y `fan_global_sin_omnisciencia`) con `expect = genuine`.
- El workflow exige `grep -q "Nitpick found a counterexample"` sobre el log de compilación de Isabelle.
- La verificación directa del log remoto de Isabelle queda registrada como **no observable** desde este entorno.

---

## 2. Evaluación de cada afirmación lógica y conclusión (`F1`–`F16` y clasificación)

| ID | Afirmación (paper / `GUIA-AUDITORIA.md`) | Calificación | Justificación y respaldo exacto |
|---|---|---|---|
| **F1** | KP + K factivo ⊢ omnisciencia (lógica clásica), en S1 (Kripke) y S2 (SEP A–D) | **Correcta** | Verificada en `Fitch.Kripke.fitch`, `Fitch.General.fitch_sep` e Isabelle `fitch`. |
| **F2** | Sin lógica clásica solo se obtiene $p \to \neg\neg\K p$; en S1 la prueba no usa ningún axioma | **Correcta** *(con matiz)* | `Fitch.Kripke.fitch_intuicionista` no usa ningún axioma en `resultados/axiomas.txt` (línea 4); `Fitch.General.fitch_intuicionista` usa `[propext, Quot.sound]`. Matiz: ausencia de `Classical.choice` en `Prop` no equivale automáticamente a validez en semántica de Kripke intuicionista (ver §3.3). |
| **F3** | $\text{KP} + \exists p\,(p \wedge \neg\K p)$ es inconsistente aun sin lógica clásica | **Correcta** | `Fitch.Kripke.kp_nono_inconsistentes` compila sin ningún axioma (`axiomas.txt`, línea 7). |
| **F4** | Teorema 5 de Fitch ($\exists p\,(p \wedge \neg\K p) \vdash \exists q\,(q \wedge \neg\Diamond\K q)$) | **Correcta** | `Fitch.Kripke.teorema5` (sin axiomas) e Isabelle `teorema5`. |
| **F5** | (C) + (D) solo aportan $\Diamond\bot = \bot$; con $\{A, B, \Diamond\bot=\bot, \text{KP}, \text{CL}\}$ basta | **Correcta** *(en S2)* | `Fitch.General.CD_implica_DiaBot` y `Fitch.General.fitch_minimo`. Depende de que S2 identifica proposiciones extensionalmente (`propext` + `funext`), colapsando $\neg\K(p \wedge \neg\K p)$ en $\top$ (ver §3.2). |
| **F6** | Cada pieza A, B, C, D, KP y CL es indispensable | **Correcta** *(independencia formal)* | `z3/menu_piezas.py` y `Fitch.Contramodelos.cert_sin_*`. Como advierte el paper (§3.1), los contramodelos sin C o D violan $\Diamond\bot = \bot$ y son independencia algebraica, no salidas filosóficas. |
| **F7** | Fan (2026): contramodelo publicado vale solo en $s$; Z3 halla otro con KP global | **Correcta** | `Salidas.fan_kp_en_s`, `Salidas.fan_kp_no_global`, `Salidas.fanG_reflexiva`, `Salidas.fanG_clausuras`, `Salidas.fanG_kp_global`, `Salidas.fanG_no_omni` e Isabelle `fan_global_sin_omnisciencia`. |
| **F8** | Paraconsistente (Beall): falla en LP de 3 valores; funciona desde 5 valores | **Dudosa** | Matemáticamente exacta en las cadenas involutivas de `z3/paraconsistente.py` (`General.kp_sin_ignorancia_total`, `Paraconsistente.cert_paraconsistente`), pero dudosa como caracterización general de Beall (2000): modela `p → q` mediante el orden reticular `p ≤ q` en lugar de `¬p ∨ q`, y restringe la prueba a cadenas de De Morgan lineales. |
| **F9** | Williamson (D6) y réplica de Tennant son ambos válidos; elección (c) | **Dudosa** *(en fidelidad)* | `Venganzas.williamson_valido` e Isabelle `williamson_valido` son correctos. `Venganzas.tennant_replica` es válido bajo `CartesianaEnModelo` (`∃ v, K Rk q v`), pero usa lógica clásica (`Classical.choice`, `axiomas.txt` línea 42) y aproxima la noción *demostrativa* de Tennant con consistencia semántica en un modelo con `Rigida e`. |
| **F10** | Brogaard y Salerno (D7) es válido y la restricción cartesiana no lo bloquea | **Correcta** | `Venganzas.brogaard_salerno`, `Venganzas.kp_cartesiana_si_p` e Isabelle `brogaard_salerno`. Nota bien declarada en el código: D7 usa `SKP` ($p \leftrightarrow \Diamond\K p$), más fuerte que `TKP`. |
| **F11** | Idealización (D8): válida sin lógica clásica; LSK y Fan la bloquean | **Correcta** | `Agentes.idealizacion_venganza` (sin axiomas), `Idealizacion.lsk_*`, `Idealizacion.fan_*`, `z3/idealizacion.py`. |
| **F12** | Humberstone (D9): válido con lógica clásica; Fan lo bloquea | **Correcta** | `Agentes.humberstone`, `Agentes.fh_*`, `z3/fan_humberstone.py`. |
| **F13** | LSK (Wójcik): corrección de la condición de marco y modelo con NonO | **Correcta** | `Estable.lsk_de_condicion` (suficiencia de Prop. 6.1(b)), `Estable.lsk_nono`, `Estable.lsk_moore`. |
| **F14** | Tennant con sintaxis: modelo de 3 mundos hasta profundidad 3; ninguno de hasta 6 mundos pasa profundidad 4 (abierto en general) | **Correcta** *(acotada)* | `z3/tennant_sintactico.py` (`profundidad4`), `z3/tennant_z3.py`, `Kripke.moore_variante_no_se_sabe`. Queda bien declarada la doble acotación: lectura clásica (frente a la lógica no clásica de Tennant) y definición de "cartesiana" mediante modelos de $\le 2$ mundos. |
| **F15** | Dummett: $p \leftrightarrow \Diamond\K p$ para $p$ básica, compatible con NonO; $\K p$ no cumple el bicondicional | **Correcta** | `Venganzas.dummett_basico`, `Venganzas.dummett_Kp_no_basica`, `z3/dummett.py`. |
| **F16** | Idealización frente a Edgington/Kvanvig (bloquean), dinámica (cae si (2) vale tras anuncios) y Tennant (cae) | **Correcta** *(con salvedad filosófica)* | `Cierre.edg_idealizacion_bloqueada`, `Cierre.tennant_idealizacion_cartesiana`, `Cierre.din_idealizacion`. Que `(2)` rija tras anuncios públicos (`din_idealizacion`) es una lectura fuerte pero está formulada explícitamente como condicional en el paper y en la matriz. |
| **C1** | **Clasificación Nivel 1:** la prueba es **(a) resuelta** | **Correcta** | Respaldada por F1–F6: la validez y las cinco piezas necesarias quedan certificadas. |
| **C2** | **Clasificación Nivel 2:** elección entre salidas es **(c)** (con rastro de (b) en Fan) | **Dudosa** *(parcial)* | Como interpretación declarada (`textos/clasificacion.md`) es coherente y honesta; resulta parcialmente dudosa en dos bordes: (i) la salida sintáctica de Tennant sigue abierta (podría ser **(b)** o **(a)** negativa si es inconsistente), y (ii) el descarte de la salida paraconsistente en LP de 3 valores depende de la formalización elegida en F8. |

---

## 3. Revisión de los puntos críticos solicitados

### 3.1 Fidelidad de `textos/citas.md` y aproximaciones

- **Citas indirectas:** El paper y `textos/citas.md` declaran con total transparencia qué fuentes son indirectas vía SEP (revisión de mayo de 2025). No se ocultan limitaciones de acceso.
- **Aproximación semántica de "cartesiana" (`Salidas.CartesianaEnModelo`):** `∃ v, K Rk p v` es una subaproximación útil para modelos fijos, pero no captura "$\K p$ no es demostrablemente inconsistente". En `Salidas.lean` y `Venganzas.lean`, esto hace que `tennant_replica` dependa de `Rigida e` (verdad necesaria en el modelo) en lugar de consistencia deductiva pura. El paper lo reconoce honestamente al separar la aproximación semántica de la búsqueda sintáctica.
- **Versión con sintaxis de Tennant (`z3/tennant_sintactico.py`, `z3/tennant_z3.py`):** Presentarla como **pregunta abierta** (sin modelos de hasta 6 mundos hasta profundidad 4) es **correcto y ejemplar**, especialmente tras la corrección del §19 del diario donde se retiró el resultado frágil de profundidad 3. Nota técnica: usar un pool de $\le 2$ mundos para decidir qué fórmulas son cartesianas *subestima* el conjunto de fórmulas cartesianas (si una fórmula requiere 3 mundos para ser conocida, no se exige TKP para ella); por tanto, la inexistencia de modelos de hasta 6 mundos es *aún más robusta* en la dirección negativa (con más fórmulas cartesianas seguiría siendo insatisfacible), aunque siga restringida a modelos finitos chicos y lógica clásica.

### 3.2 Inmersión superficial en S1 y S2: ¿(C) y (D) solo aportan $\Diamond\bot = \bot$?

En `lean/Fitch/General.lean`, la regla (C) se formaliza como `Bx top w` ($\Box\top = \top$), no como la regla de necesitación general ($\vdash \varphi \implies \vdash \Box\varphi$). En presencia de extensionalidad proposicional (`propext` + `funext`), toda proposición demostrablemente falsa es igual a `bot` y su negación es igual a `top` (`K_moore_vacio`). Bajo esa identificación extensional, es **legítimo** afirmar que (C) y (D) solo aportan $\Diamond\bot = \bot$.

Sin embargo, en una lógica hiperintensional o sintáctica sin extensionalidad proposicional, `Bx top` sería estrictamente más débil que la necesitación general de $\neg\K(p \wedge \neg\K p)$. Conviene añadir una frase breve en el §3.1 del paper aclarando que esta reducción usa la extensionalidad de S2.

### 3.3 Pruebas "sin lógica clásica" y validez intuicionista

Verificar que `#print axioms` no contenga `Classical.choice` demuestra que la prueba en Lean es **constructiva en teoría de tipos**, pero **no basta por sí solo** para afirmar validez en toda semántica intuicionista modal:

1. Varios teoremas de S2 (`General.fitch_intuicionista`, `Salidas.percival`, `General.kp_sin_ignorancia_total`) usan `propext` y `Quot.sound`.
2. S1 (`Kripke.lean`) usa una relación de mundos clásica sobre `W → Prop` sin orden parcial ni condición de monotonicidad para `p` (a diferencia de los modelos de Kripke para lógica intuicionista o IEL).

La afirmación exacta es que la derivación no usa tercero excluido ni doble negación clásica (`Classical.choice`), lo cual respalda la objeción de Williamson (1982) sobre el paso 11 de la prueba de Fitch, pero conviene redactarlo con esa precisión en el §2 y §3.1.

### 3.4 El hallazgo sobre Fan (`Salidas.fanG_*`)

El contramodelo de Fan (2026, §3) efectivamente solo verifica KP en el estado $s$, porque $t$ y $u$ no tienen sucesores aléticos (`Salidas.fan_kp_no_global`). El modelo alternativo hallado por `z3/fan_global.py` y certificado en `Salidas.fanG_*` (e independientemente por Nitpick en `fan_global_sin_omnisciencia`) **respeta todas las condiciones de Fan**: $R_K$ es reflexiva, el dominio $P$ de 4 proposiciones es cerrado bajo complemento y bajo $K$ (sin cerrarse bajo intersección), KP vale en los 3 estados y la omnisciencia falla en el estado 2. Es un hallazgo genuino y sólido.

### 3.5 El hallazgo paraconsistente (`z3/paraconsistente.py`)

Es **matemáticamente correcto** que en la cadena involutiva de 3 valores con $d = 1$ (LP estándar) no existen verdades no contradictorias desconocidas (`kp_sin_ignorancia_total`), mientras que en cadenas de $N \ge 5$ con $d \ge 2$ sí existen (`Paraconsistente.cert_paraconsistente`, donde $x = 3$ tiene $\neg x = 1 < 2$ y $\K x = 1 < 2$).

La reserva filosófica es que `paraconsistente.py` impone $x \le \Diamond\K x$ en el orden reticular; en presentaciones de LP donde $A \to B$ se define como $\neg A \vee B$, la regla solo exige que $\neg A \vee \Diamond\K A$ sea designado, lo cual cambia el comportamiento en valores intermedios (aunque para una verdad *no contradictoria* $A = \top$, $\neg A = \bot$ y seguiría fallando si $\Diamond\bot = \bot$). Conviene explicitar en el paper que la formalización usa cadenas involutivas de De Morgan con implicación vía orden.

### 3.6 Williamson vs. Tennant y Dummett vs. Brogaard y Salerno

Las reconstrucciones de D6 y D7 en `Venganzas.lean` son claras y los teoremas compilan. Clasificar ambas disputas como **(c)** es razonable dentro del marco del estudio, con la salvedad ya indicada para F9 (`tennant_replica` usa `Classical.choice` y `Rigida e` en modelo, por lo que no captura la distinción puramente sintáctica/aritmética de Tennant 2001).

### 3.7 Idealización (`Agentes.lean`, `Idealizacion.lean`, `Cierre.lean`)

- Los veredictos en Lean para intuicionista (cae, sin lógica clásica), Tennant (cae, la conjunción es cartesiana), LSK (bloquea), Fan (bloquea), Edgington/Kvanvig (bloquean) y Dummett (bloquea por definición) son **correctos**.
- En `Cierre.din_idealizacion`, asumir que la premisa (2) de Florio y Murzi rige también tras un anuncio público (`h2'`) es **discutible filosóficamente** (un defensor dinámico argumentaría que anunciar $q \wedge \neg\exists b\, I b$ presupone que $q$ ya es accesible públicamente sin idealización epistémica previa), pero el paper y la matriz presentan este resultado correctamente como condicional (*"puede caer"* / *"si (2) vale también después de un anuncio"*).

### 3.8 Celdas "no aplica" (notas 1–4 de `resultados/matriz.md`)

- **Nota 1 (Humberstone D9):** Bien justificada; Humberstone no usa KP sino omnisciencia disyuntiva colectiva, y solo prueba la generalidad del diagnóstico de Fan.
- **Nota 2 (Paraconsistente + D8):** Justificación pragmática aceptable (S2 no tiene agentes), aunque en principio podría extenderse S2 a varios agentes.
- **Nota 3 (Dummett + D8):** Correcta por definición sintáctica (la conjunción no es básica).
- **Nota 4 (Kvanvig + D8):** Correcta; la rigidización reproduce la misma estructura que `Act` de Edgington.

### 3.9 Búsquedas añadidas después de ver datos

Todas las desviaciones posteriores al pre-registro (`fan_global.py`, rango $N=3..9$ en `paraconsistente.py`, condiciones de no trivialidad en `idealizacion.py`, `tennant_sintactico.py`, `tennant_z3.py`, `dummett.py`) están **declaradas y fechadas explícitamente** en el diario (§13–§20) y en `GUIA-AUDITORIA.md`.

### 3.10 DOI y formalizaciones previas

- **DOIs:** Los DOIs revisados (`fitch1963`, `tennant1997`, `kvanvig2006`, `edgington1985`, `wojcik2026`, `fan2026`, `benzmuller2014`) son auténticos y corresponden a las obras citadas.
- **Formalizaciones previas:** No se encontró ninguna formalización mecanizada previa de la paradoja de Fitch ni de sus salidas en el Archive of Formal Proofs (donde la entrada `Surprise_Paradox` corresponde a Fitch 1964, no a cognoscibilidad 1963), arXiv o repositorios públicos. Hagemeier (2021) en Coq sigue siendo el antecedente más cercano.

---

## 4. Pruebas de sabotaje independientes

Además de las dos pruebas documentadas en `GUIA-AUDITORIA.md`, se ejecutaron dos sabotajes nuevos (y se restauraron los archivos tras verificar la detección):

1. **Sabotaje A — Alterar una tabla en `lean/Fitch/Contramodelos.lean`:** En `sin_A`, se cambió la tabla `K` de `[0, 1, 2, 1]` a `[0, 1, 2, 3]` y se corrió `lake build`.
   - **Resultado:** **Detectado.** Lean falló en `Fitch/Contramodelos.lean:43:118` (`Tactic decide proved that the proposition ... is false`).
2. **Sabotaje B — Quitar la hipótesis de reflexividad en `lean/Fitch/Kripke.lean`:** Se eliminó `(refl : ∀ w, Rk w w)` de los teoremas en `Kripke.lean` y se corrió `lake build`.
   - **Resultado:** **Detectado.** Lean falló inmediatamente en la compilación de `Fitch.Kripke` (`Unknown identifier refl`).

---

## 5. Resumen y correcciones recomendadas antes de publicar

| Categoría | Cantidad | Detalle |
|---|---:|---|
| **Correctas** | 15 | F1–F7, F10–F16, C1 |
| **Dudosas** | 3 | F8 (modelado reticular de LP/Beall), F9 (fidelidad clásica/semántica de `tennant_replica`), C2 (alcance de (c) con Tennant sintáctico abierto y F8) |
| **Incorrectas** | 0 | Ninguna afirmación lógica en Lean es falsa; fallo técnico en `reproducir.sh` por no determinismo de `tennant_z3.json` |

### Qué corregir antes de publicar

1. **Estabilizar `reproducir.sh` (`z3/tennant_z3.py`):** Hacer determinista `resultados/tennant_z3.json` (por ejemplo, fijando la semilla o guardando solo el resumen determinista `"resultado": "ninguno"` sin depender del `modelo_previo` arbitrario de Z3, o fijando `sat.phase` / orden canónico) e incluir `z3/tennant_nucleo_insat.py` en `reproducir.sh` para que `./reproducir.sh` termine en `OK: todo reproduce idéntico`.
2. **Precisar el alcance de "sin lógica clásica" (§2 y §3.1 del paper):** Aclarar que la ausencia de `Classical.choice` en `#print axioms` garantiza constructividad de la prueba en teoría de tipos, no equivalencia automática con semántica modal intuicionista de Kripke, y que la reducción de (C)+(D) a $\Diamond\bot = \bot$ en S2 depende de `propext` + `funext`.
3. **Matizar F8 (paraconsistente):** Explicitar en el §3.2 que la imposibilidad en LP de 3 valores y los modelos en $N \ge 5$ se prueban sobre cadenas involutivas de De Morgan con implicación vía orden reticular ($x \le \Diamond\K x$).
4. **Matizar F9 (`tennant_replica`):** Señalar que en Lean `tennant_replica` usa `Classical.choice` (`by_cases` sobre $e$) sobre una aproximación semántica (`CartesianaEnModelo`), por lo que la bifurcación (c) es una reconstrucción del argumento de consistencia necesaria frente a consistencia lógica pura.
