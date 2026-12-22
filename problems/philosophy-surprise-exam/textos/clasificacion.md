# F8 — Clasificación `(a)`, `(b)` o `(c)`: **INTERPRETACIÓN**, separada de lo probado

- **Fecha (Ecuador, UTC−5):** `2026-12-22`.
- **Base probada por máquina (NO se modifica aquí):** `lean/` (`177/177` teoremas en Lean 4 `v4.33.1`, sin `sorry`, sin `native_decide`, solo axiomas estándar), `z3/nucleo_mus.py` (`Z3 5.4.1`, `N = 1, 2, 3`), `isabelle/` (`12/12` piezas replicadas por Claude Code en Isabelle2026, `19` teoremas finales sin oráculos, `12` búsquedas Nitpick, corrida CI `#51109207129`, ver `review/f7_replica.md`) y `resultados/matriz_principal.{json,md}` (`16 × 11 = 176` casillas, `88 P / 25 FD / 26 F! / 37 FA`, `0` casillas `ARGUMENTO`; tras `H2`/`H4` en `F9b`).
- **Naturaleza de este documento:** **toda clasificación `(a)/(b)/(c)` es interpretación filosófica**, separada de lo que demuestran las máquinas. Ninguna frase de clasificación es un teorema; cada afirmación remite al teorema o dato exacto en que se apoya.
- **Regla de precisión heredada del aviso de F7:** cada vez que se enuncie el choque general se incluye explícitamente **`KK` en `w0, t = 0`**; cada vez que se enuncie el intercambio de `N = 1` se incluye explícitamente **factividad `T` en `w0, t = 0`**.

---

## 1. Nivel 1 (núcleo: `H1a`, `H1b`, `H2`) → **`(a)`**, resuelto por máquina

Aplicando literalmente `§11.5` (*"(a) si `H1a`, `H1b` y `H2` quedan decididas por máquina sin axiomas extra ni `sorry`, delimitando con precisión los MUS/MSS para todo `N ≥ 1`"*):

- **`H1a` y `H2` — Decididos para todo `N ≥ 1`:**
  - En Lean 4 (`Nucleo.lean`, `Contramodelos.lean`), con enumeración exhaustiva acotada de MUS/MSS en Z3 para `N = 1, 2, 3` (`z3/nucleo_mus.py`), y replicados en Isabelle/HOL (`P1_choque_general_T`, `P2_choque_general_D`, `P3_choque_n1_T`, `P3_choque_n1_ES`, `P3_choque_n1_D_KK`, `C1_sin_KK_no_hay_choque`, `NP1–NP5`, `NP7`).
  - **Hipótesis mínimas exactas (`N ≥ 1`):** `Obs_global` y `Ret_global`; **`T` (o `D`) y `KK` bastan únicamente locales en `w0, t = 0`**. Sin `KK` en `w0, t = 0`, el choque general con `T`, `Obs` y `Ret` **es falso para todo `N ≥ 2`** (`Contramodelos.cm_sin_KK`; Isabelle `C1_sin_KK_no_hay_choque`, Nitpick `NP1` con 3 mundos).
  - **Asimetría `N = 1`:** no hacen falta `Obs` ni `Ret` (tampoco `KK` en `choque_n1_T` ni en `choque_n1_ES`, solo en `choque_n1_D_KK` de Binkley 1968, p. 130).
  - **Refinamiento reportado respecto al pre-registro preliminar `§11.2`:** apareció un tercer MUS no anticipado (`{Cierre, E, S, K_Anuncio}` en `N = 1`, y `{Cierre, E, KK, K_Anuncio, Obs, Ret, S}` en `N ≥ 2`), y se comprobó que `KK` basta solo local en `w0, t = 0`.
- **`H1b` — Decidido para todo `N ≥ 1` (`[Claude]` en la conjetura de minimalidad `R1`):**
  - `Familia1.F1FB_H1b_minimo` (replicado en Isabelle `P6_H1b` + control de no trivialidad `C6_H1b_no_trivial`): para refutar `S_auto` bastan lógica clásica, lema diagonal y `R1`, **sin `K_Pr`, `4_Pr` ni `K-Anuncio`** (con contramodelos de minimalidad en Lean al quitar la diagonal o `R1`).
  - **Refinamiento reportado frente a `§11.2`:** el pre-registro esperaba necesitar `K_Pr` y `4_Pr`; en realidad basta solo `R1`. En comparación, Breitner (2016) formaliza `N = 2` dentro de la teoría `HF` de Paulson (`Gödel I`), no en un sistema `HBL` abstracto, y el `outline.pdf` oculta las demostraciones (`hproof`), mostrando solo aplicaciones de `PfP` sobre teoremas en los lemas 7–13; aquí se verifica explícitamente para todo `N ≥ 1` solo con `R1` y con contramodelos de minimalidad.

*Veredicto del Nivel 1:* **`(a)`** (la estructura lógica mínima del argumento queda cerrada por tres motores).

---

## 2. Nivel 2 (las 7 familias sobre las 11 pruebas congeladas en `matriz_principal`)

### 2.1 Advertencia metodológica central: **`(a)` y `(c)` se cumplen a la vez**

El texto congelado de `§11.5` (Nivel 2) dice literalmente:
- **`(a)`:** *"si una única familia consistente obtiene `PASA` en las 11 pruebas (o sin ningún `FALLO POR DISEÑO` ni `FALLO DESCUBIERTO`), o si todas las rivales resultan internamente inconsistentes."*
- **`(b)`:** *"si distinguir entre las familias sobrevivientes depende de un hecho empírico o matemático externo a la lógica misma."*
- **`(c)`:** *"si dos o más familias consistentes del cuerpo principal obtienen subconjuntos distintos e incomparables de `PASA` (separando sus `FALLO POR DISEÑO` de sus `FALLO DESCUBIERTO`), de modo que elegir una obliga a pagar un coste que otra evita."*

**Comprobación directa sobre `resultados/matriz_principal.json` (`16 × 11`):**
- Con **`F3-MIX`** incluida dentro de `F3` (`16` filas) y bajo **agregación existencial** (*una familia cumple si alguna variante consistente suya queda con `0 FD, 0 F!`*):
  - **`(a)` se cumple solo en la letra (NO como solución sustantiva):** **`F3`** es la única familia consistente sin fallos (exclusivamente por `F3-MIX`: `10 P / 0 FD / 0 F! / 1 FA`). Sin embargo, el diagnóstico posterior a la auditoría (`F9b`, [`resultados/diagnostico_sorpresa_trivial.md`](../resultados/diagnostico_sorpresa_trivial.md)) demostró en Lean 4 que en `m_F3KB_dos_niveles N` y `m_F3KB_derrota N` la cláusula de sorpresa `S_K` es automáticamente verdadera (`Anuncio_K w ↔ E_exacto w`; `DiagF9b_F3MIX_S_K_trivial`, `DiagF9b_F3MIX_anuncioK_es_E_exacto`). Como analogía de planta, es una alarma cuya señal nunca puede encenderse en ese banco de pruebas: cumple formalmente el requisito de "no dispararse", pero no pone a prueba la paradoja. **Por eso `F3-MIX` NO cuenta como solución sustantiva ni como un `"(a)"` real** (y por rigor se declara que el mismo fenómeno afecta a los testigos principales con mundo sin examen de `F2-Q`, `F2-B`, `F3-WS`, `F6-DZ` y a `m_chow_fuerte` de `F2-C`).
  - **`(c)` SE CUMPLE A LA VEZ:** **`15` de los `21` pares de familias consistentes distintas** contienen al menos un par de variantes estrictamente incomparables (**`34` pares de variantes en total = `29` entre familias distintas + `5` intra-familia**; los **`7`** pares LOO = **`5` entre familias distintas + `2` intra-familia** [`F2-Q vs F2-B`, `F2-Q vs F2-C`], todos anclados en `(F2-Q, C3) = F!`, **bajan a `0`** si esa casilla pasa a `FA` o `PASA`, dejando `32` [`27` interfam.] o `33` [`28` interfam.] pares totales y sin cambiar `15/21` familias). Además, **`3` pares de familias** (`F1 vs F6`, `F1 vs F7`, `F4 vs F6`) son incomparables en **todos** sus representantes consistentes; e incluso uniendo todos los `P` de cada familia contra sus fallos unánimes, **`F1` y `F7` siguen siendo estrictamente incomparables** (`F1` pasa `C4, C7` donde `F7` falla; `F7` pasa `C5` donde `F1` falla). Por eso **`(c)` se apoya en los `29` pares entre familias distintas (`34` totales) y en `15/21` pares de familias, NO en los `7` (`5` interfam.) pares LOO**.
- **Conclusión metodológica:** **el criterio congelado `§11.5` no era excluyente** (no estableció que `(a)` bloqueara `(c)`, no definió si una familia se agrega existencial o conjuntivamente, ni fijó si una reconstrucción propia que no encontramos en la literatura publicada cuenta como representante de una familia). **No elegimos en silencio la lectura que nos convenga:** a continuación se presentan los dos cortes completos y ambas agregaciones, manteniendo intacta la fila `F3-MIX` y su resultado literal.

---

### 2.2 Corte 1 — Solo soluciones publicadas (`15` filas en `matriz_principal`, sin `F3-MIX`)

| Cláusula de `§11.5` | Resultado en Corte 1 (`15` filas; `11` consistentes en `7` familias) |
|---|---|
| **`(a)`** — variante `11/11` | **No** (`0` variantes; en parte estructural por `C10b`, solo expresable en `F4-TOP`, que es `FA` en `C8` y `C10a`). |
| **`(a)`** — variante `0 FD, 0 F!` | **No** (`0` variantes, tanto con `F5-KK` [`INDIRECTA`] como sin ella [`14` filas]). |
| **`(a)`** — familia existencial | **No** (`0` familias; en `F3`, `F3-WS` tiene `1 FD, 2 F!` y `F3-BS` es inconsistente con `5 FD, 2 F!`). |
| **`(a)`** — familia conjuntiva | **No** (`0` familias, tanto sobre variantes consistentes como sobre todas). |
| **`(a)`** — todas las rivales inconsistentes | **No** (`11` variantes consistentes en `7` familias). |
| **`(b)`** — hecho externo a la lógica | **Parcial (no dominante):** qué escenario se modela importa (`C7`: futuro físicamente fijado; `C10a`: retención garantizada; `C10b`: topología evidencial sin puntos aislados), pero **incluso fijando el escenario** persisten elecciones puramente conceptuales/axiomáticas (p. ej., `F2-Q` vs `F4-PAL` vs `F5-KK` vs `F6-KR` vs `F6-DZ`). |
| **`(c)`** — familias consistentes incomparables | **Sí** (**`34` pares totales = `29` entre familias distintas + `5` intra-familia** [`F2-Q vs F2-B`, `F2-Q vs F2-C`, `F2-B vs F2-C`, `F4-PAL vs F4-TOP`, `F6-KR vs F6-DZ`]; **`15/21` pares de familias distintas**; `3` pares en todo representante consistente: `F1 vs F6`, `F1 vs F7`, `F4 vs F6`; `1` par incluso bajo unión de familia: `F1 vs F7`. Los `7` pares LOO = `5` interfam. + `2` intra-familia [`F2-Q vs F2-B`, `F2-Q vs F2-C`] dependen de `(F2-Q, C3) = F!` y **bajan a `0`** si esa casilla pasa a `FA` o `PASA`, dejando `32` [`27` interfam.] o `33` [`28` interfam.] pares totales y `15/21` familias sin cambios). |

- **Interpretación del Corte 1:** **`(c)`** (elección entre axiomas o definiciones igualmente coherentes con costes distintos e incomparables), con un componente secundario **`(b)`** sobre el tipo de escenario real (futuro abierto vs. sobre sellado, memoria fiable vs. falible, espacio finito vs. continuo). Esta interpretación se apoya en los **`29` pares entre familias distintas (`34` totales)** y en los **`15/21` pares de familias distintas** (y en los `3` pares unánimes / `F1 vs F7`), **no** en los `7` (`5` interfam.) pares LOO.
- **Alcance exacto de `(F2-Q, C3) = F!` y control `mQ2_F9b` (`H6`, `F9b`):** el `F!` de `(F2-Q, C3)` se mantiene porque respeta la regla congelada (`resultados/traduccion_operativa.md`, l. 58), que nombra explícitamente el modelo `m_F2Q N`. **No es una imposibilidad general de la variante `F2-Q`:** el modelo `mQ2_F9b` (`DiagnosticoF9b.DiagF9b_F2Q_mQ2_reduce`, `Fin 3`, `N = 2`, clases `{0, 2}` y `{1}` en `t = 0`) **sí prueba** que bajo `S5 + Obs + Ret` con `E ∧ S`, `¬K_0 Anuncio` y sorpresa no trivial (`¬S 1`), el operador `R 0` puede descartar un día (`¬R 0 0 1`); lo que **no prueba** es que pueda descartarse el mundo sin examen (`R 0 0 2` sigue valiendo) ni que el alumno sepa que habrá examen (`K_0 E` sigue fallando).
- **Salvedad de sensibilidad (F6, `matriz_v3`):** al sustituir cada variante publicada por su versión reforzada (`CARTERA SOLO '+'` sin `INDIRECTA`), los `7` pares LOO base (frágiles a `(F2-Q, C3)`, donde bajan a `0` si esa casilla no cuenta como fallo) caen a `2` (`F1-HM+ vs F4-TOP`, `F1-HM+ vs F7-RAM+`), y a `0` al quitar `F1-HM+` y `C5`; además, **si se descarta `C6` (`N = 1`)**, tanto `F6-DZ+` como `F6-KR+` quedan sin fallos (`0 FD, 0 F!`). Por tanto, la robustez numérica de `(c)` depende de exigir `C6` (`N = 1`) y de las versiones base frente a las `+`.

---

### 2.3 Corte 2 — Con `F3-MIX` incluida (`16` filas en `matriz_principal`)

| Agregación / Vara | `(a)` | `(c)` | Lectura |
|---|---|---|---|
| **Principal (`C4` sobre `K`, `traduccion_operativa.md` l. 71) — Familia existencial** | **Solo en la letra (`F3`, vía `F3-MIX`; NO sustantiva por `S_K` trivial)** | **Sí (`15/21` fam.; `34` var. = `29` interfam. + `5` intra; `7` LOO = `5` interfam. + `2` intra → `0` si `F2-Q/C3` es `FA`/`PASA`)** | **Colisión literal `(a)` + `(c)`** |
| **Principal (`C4` sobre `K`) — Familia conjuntiva** | **No** (`F3-WS`: `1 FD, 2 F!`; `F3-BS`: `5 FD, 2 F!`) | **Sí (`15/21` fam.; `34` var. = `29` interfam. + `5` intra; `7` LOO = `5` interfam. + `2` intra → `0` si `F2-Q/C3` es `FA`/`PASA`)** | Solo **`(c)`** |
| **Sensibilidad `v2` (`C4` sobre `B`, post-hoc Claude)** | **No** (`F3-MIX` cae a `C4 = FD`) | **Sí (`43` var.; `7` LOO = `5` interfam. + `2` intra → `0` si `F2-Q/C3` es `FA`/`PASA`)** | Solo **`(c)`** |
| **Sensibilidad `v3` (`CARTERA SOLO '+'` con `F3-KB+`)** | **Solo en la letra (`F3`, vía `F3-KB+`; NO sustantiva si usa `S_K` trivial)** | **Sí (`24` var., `2` LOO)** | Colisión literal `(a)` + `(c)` |

- **Costes de `F3-MIX` fuera de la batería `C1–C10b` (probados por máquina):**
  1. **Trivialidad de la sorpresa `S_K` en el modelo testigo (`F9b`, `H1`):** tanto en `m_F3KB_dos_niveles N` como en `m_F3KB_derrota N`, la sorpresa `S_K` nunca puede fallar y `Anuncio_K w ↔ E_exacto w` (`DiagnosticoF9b.DiagF9b_F3MIX_S_K_trivial`, `DiagF9b_F3MIX_anuncioK_es_E_exacto`). Cumple la letra de `§11.5 (a)`, pero **no cuenta como solución sustantiva de la paradoja** (ver [`resultados/diagnostico_sorpresa_trivial.md`](../resultados/diagnostico_sorpresa_trivial.md), que también documenta el mismo efecto en `m_F2Q N`, `m_semana N`, `m_chow_fuerte` y los días de `m_S5_R N`).
  2. La víspera del último día el alumno ya **cree** que el examen será mañana (`B_{N−1} E_{N−1}`, `Abogado.Abogado_F3KBplus_exploratorio_cree_ultimo`; Isabelle `P9_F3MIX_vispera`).
  3. Si la sorpresa se mide con creencia `B` en lugar de conocimiento `K`, **todo `ModeloPlaus` colapsa** (`Familia3.F3KB_colapso_RM_doxastico`, sin hipótesis `hD`; Isabelle `P10_F3BS_colapso`) y `m_BS_lineal N` obliga a `K ¬S_B` (`FidelidadF6b.F3BS_punto_fijo_lineal`, `F3BS_C8_colapso_doxastico`, `F3BS_C9_condicional_colapso`).
  4. A nivel de atribución: **en la literatura que pudimos consultar, no encontramos ningún autor publicado que proponga `F3-MIX`** (ver §4).
  5. **Mezcla de modelos testigo (`H7`, `F9b`):** en `matriz_principal`, `F3-MIX` usa `m_F3KB_dos_niveles N` para `C1–C6` y `C10a`, `Fin N` para `C7`, un modelo de 2 agentes para `C8` y `m_F3KB_derrota N` para `C9` (tabla completa `16 × 11` en [`resultados/testigos_por_casilla.md`](../resultados/testigos_por_casilla.md)). El teorema `DiagnosticoF9b.DiagF9b_F3MIX_derrota_C1_a_C5` confirma que `m_F3KB_derrota N` **sí pasa `C1–C5` y `C9` para todo `N ≥ 2`** (sin creer `E_{N−1}` en la víspera), pero **falla `C6` (`N = 1`)**, **falla `Ret_B`** y conserva `S_K` trivial.

---

### 2.4 Resultados **`(a)` negativos** dentro del mapa (refutados por máquina)

- `F1-KM-D3` (`F1KM_refuta_D3`), `F1-KM-D5` (`D5 + T + R1 ⊢ ⊥`, Lean `Bateria_F1KM_D5_C4_inconsistente` e Isabelle `P7_D5_T_R1`, con control `C7_D5_sin_T_consistente`) y `F1-FB` (`⊢ ¬S_auto` solo con clásica + diagonal + `R1`, Lean `F1FB_H1b_minimo` e Isabelle `P6_H1b`, `C6_H1b_no_trivial`).
- **`F3-BS`** (sorpresa medida con `B`): insatisfacible en todo `ModeloPlaus` (`F3KB_colapso_RM_doxastico`, Isabelle `P10_F3BS_colapso`) y punto fijo lineal con `K ¬S_B` (`F3BS_punto_fijo_lineal`), más colapsos en `C8` (`F3BS_C8_colapso_doxastico`, 0 axiomas) y `C9` (`F3BS_C9_condicional_colapso`).
- **Anuncio persistente en `PAL` monoagente sobre `N` días:** imposible (`Abogado.Abogado_F4PALplus_imposible_Ndias`; Isabelle `P12_PAL_no_persistente`, `NP12`).
- **`F4-TOP` restringida a la semana discreta de `N` días** (y todo espacio finito `T_0`): `d_∞ = ∅` (`F4TOP_N_dias_nucleo_vacio`, `Bateria_F4TOP_C6_C7_finito_T0_vacio`).
- **Intercambio estructural en `N = 1` con factividad `T` local (`T_w0_t0`):** en todo `Modelo W 1` con **`T_w0_t0`**, saber `E_exacto` implica `K_0 E_0 ∧ ¬S` (`Abogado.Abogado_intercambio_N1_KE_impide_S`; Isabelle `P11_intercambio_n1`, `NP8` confirma que sin `T` es falso). Mismo patrón en `F6-DZ+` (`Abogado_F6DZplus_N1_imposible`).
- **Premisa implícita en `F6-KR` hecha explícita (`[Claude]`, requiere revisión humana):** en Kritchman y Raz (2010, p. 7) el paso de `Con(T,S)` a `m ≠ N` presupone una premisa implícita (no un error suyo) que en nuestra formalización GL hacemos explícita (`F6KR_contramodelo_sin_hipotesis_extra`; Isabelle `P8_F6KR_contramodelo`, `NP9`).

---

## 3. Discusión central: ¿"sorpresa" significa *no saber* (`¬K`) o *no creer* (`¬B`)?

### 3.1 Mejor argumento a favor de *no saber* (`¬K`)
1. **Literalidad del enunciado:** el profesor suele decir *"no podrán **saber** (ni deducir con certeza) qué día será el examen"*, no *"no tendrán ninguna sospecha o creencia"*.
2. **Distinción epistemológica real:** el jueves por la noche el alumno puede *apostar* o *creer de modo revisable* que habrá examen el viernes (`B_{N−1} E_{N−1}`), sin poseer *conocimiento factivo* (`K_{N−1} E_{N−1}`) porque sigue siendo epistemológicamente posible que el profesor incumpla el anuncio (`wnone`).
3. **Consistencia en la tabla (con reserva de trivialidad):** bajo `¬K` para la sorpresa y `B` (`KD45`) para recibir el testimonio verbal, `F3-MIX` pasa las 10 pruebas expresables (`C1–C10a`), mantiene `K` como `S5 + Obs + Ret` clásico y evita el colapso doxástico. **Salvedad de `F9b` (`H1`):** en los modelos testigo empleados (`m_F3KB_dos_niveles N` y `m_F3KB_derrota N`), `S_K` es automáticamente verdadera (`Anuncio_K w ↔ E_exacto w`; `DiagF9b_F3MIX_S_K_trivial`), por lo que la consistencia en la tabla **no equivale por sí sola a una solución sustantiva** de la paradoja.

### 3.2 Mejor argumento a favor de *no creer* (`¬B`)
1. **Uso ordinario y psicológico de "sorpresa":** si el jueves por la noche ya *crees firmemente* que el examen es mañana, que ocurra el viernes es la confirmación de lo que esperabas, no una sorpresa (el coste `B_{N−1} E_{N−1}` de `F3-MIX` vacía la intuición cotidiana).
2. **Una sola vara (sin cambiar de operador):** resulta ad hoc usar creencia `B` para aceptar la promesa del profesor y cambiar a conocimiento factivo `K` justo cuando toca evaluar si esa promesa se cumple como sorpresa. Si se mantiene `B` para recibir y evaluar, el anuncio se autodestruye (`F3-BS`).
3. **Respaldo textual explícito en epistemología dinámica:** Baltag (2009, slide 47) define `surprise` usando `¬Bi` (*"still not BELIEVE"*), y Marcoci (2010, cap. 3, p. 42 n. 5 [p. 43 del PDF, re-verificada en F9b: *"believe is not a regular Kripke modality, but a modality defined in terms of the maximal worlds in a plausibility ordering. Compare to Gerbrandy who takes 'surprise' to be a K45 (Kripke) modality."*]; cap. 4, p. 51 [p. 52 del PDF, verificada también por el auditor Opus 5.5]) afirma explícitamente: *"surprise cannot be a (S5) knowledge-based phenomenon, but it has to be a belief based one"*.

### 3.3 ¿Es una pregunta de hecho, de matemática o de significado?
- **No es una pregunta de matemática:** la matemática ya cerró ambas opciones con pruebas verificadas (`F3-MIX` es consistente y pasa `C1–C10a` con el coste `B_{N−1} E_{N−1}` si la sorpresa es `¬K`; `F3-BS` colapsa a `K ¬S_B` en todo `ModeloPlaus` si la sorpresa es `¬B`).
- **No es puramente una pregunta de hecho (empírica):** hacer encuestas sobre cómo habla la gente muestra usos cotidianos de "sorpresa", pero no fija qué definición normativa debe regir la paradoja idealizada.
- **Es primariamente una pregunta de significado (elección definicional/conceptual):** decidir si "sorpresa" equivale a `¬K` o a `¬B` —y si es legítimo usar operadores distintos (`B` para recibir el anuncio, `K` para la sorpresa)— determina de golpe si sobrevive una construcción híbrida (`F3-MIX`) o si nos quedamos en un mapa de costes incomparables entre las soluciones publicadas (`(c)`).

---

## 4. Sobre la autoría de `F3-MIX`: **no encontramos** ningún autor publicado

> **Declaración exacta de alcance:** En la literatura que pudimos consultar hasta el `2026-12-22`, **no encontramos** ningún autor publicado que proponga `F3-MIX` (`B` de plausibilidad `KD45` para recibir el anuncio y `K` factivo `S5` para medir la sorpresa). Esto **no** demuestra que ningún artículo de pago o no revisado la defienda.

### Lista A — Obras revisadas directamente (`17` fuentes abiertas leídas)
1. Kaplan, D. y Montague, R. (1960), *"A Paradox Regained"* (completo, 12 pp.).
2. Binkley, R. (1968), *"The Surprise Examination in Modal Logic"* (pp. 127–135).
3. Wright, C. y Sudbury, A. (1977), *"The Paradox of the Unexpected Examination"* (completo, 18 pp.).
4. Sorensen, R. A. (1982), *"Recalcitrant Variations of the Prediction Paradox"* (completo, 8 pp.).
5. Halpern, J. Y. y Moses, Y. (1986), *"Taken by Surprise"* (pp. 281–302).
6. Chow, T. Y. (1998; v4 2011), *"The Surprise Examination or Unexpected Hanging Paradox"* (completo, 13 pp.).
7. Williams, J. N. (2007), *"The Surprise Exam Paradoxes: Disentangling Two Reductios"* (§§II, VIII, X).
8. Baltag, A. (2009), *"Surprise! Or How to Avoid Unexpected Exams"* (70 diapositivas, `rmi.tsu.ge`).
9. Kritchman, S. y Raz, R. (2010), *"The Surprise Examination Paradox and the Second Incompleteness Theorem"* (`arXiv:1011.4974`, completo, 8 pp.).
10. Marcoci, A. (2010), *The Surprise Examination Paradox in Dynamic Epistemic Logic* (MSc MoL-2010-18: cap. 1 pp. 1–19, cap. 3 pp. 37–45 y cap. 4 pp. 47–65, vía Wayback Machine).
11. Kripke, S. (2011), *"On Two Paradoxes of Knowledge"*, *Philosophical Troubles*, Vol. 1 (pp. 27–40, PDF abierto `ugphilclub`).
12. Ramezanian, R. (2013), *"A Constructive Epistemic Logic with Public Announcement"* (`arXiv:1302.0975v1`, §§1–3).
13. Breitner, J. (2016), *"Surprise Paradox"*, *AFP* (`outline.pdf` completo, 6 pp.).
14. Baltag, A., Bezhanishvili, N. y Fernández-Duque, D. (2022), *"The Topology of Surprise"*, *KR 2022* (pp. 33–40 + preprint UB 2025 §5 / ILLC PP-2022-06).
15. Dietzfelbinger, M. (2026), *"Dismantling the Surprise Test 'Paradox'"* (`arXiv:2601.19418v2`, §§1–4.2 + extractos §§5–6).
16. Sorensen, R. (2022, rev.), *"Epistemic Paradoxes"*, *SEP* (§§1–5.1).
17. Hemp, D. (s.f.), *"KK Principle"*, *IEP* (completo).

### Lista B — Obras relevantes que **NO** se pudieron leer directamente (`23` fuentes cerradas / sin copia abierta)
Baltag & Smets (LORI 2025, DOI `10.1007/978-981-95-2481-5_3`), Baltag & Smets (2010, NASSLLI), Gerbrandy (2007), Holliday (2016/2018), Sorensen (1988), Williamson (1992, 2000), McLelland & Chihara (1975), Chihara (1985), Immerman (2017), Olin (2003), Quine (1953), Shaw (1958), Fitch (1964), Ayer (1973), van Ditmarsch & Kooi (2006), Levy (2009), Franceschi (2005), Ardeshir & Ramezanian (2012), Vinogradova (2023), O'Connor (1948), Cohen (1950), Scriven (1951) y Weiss (1952). *(La tabla de qué afirmación depende de cada una está en `GUIA-AUDITORIA.md` §6.)*

---

## 5. Conclusión en 5 líneas (sin jerga lógica) y su punto más débil

1. Cuando el estudiante toma el anuncio como certeza absoluta y conserva esa certeza cada día con lógica estándar (y con la regla de "si lo sé, sé que lo sé"), la contradicción es real y demostrada por dos verificadores independientes: el anuncio se autodestruye.
2. Sin embargo, si el examen ocurre de verdad, ninguna de las quince soluciones publicadas que evaluamos supera las once pruebas a la vez: cada una paga un coste distinto (por ejemplo, aceptar que el anuncio no descarta días en el modelo estándar de Quine, perder conocimiento al acercarse el viernes o fallar en la versión de un solo día).
3. Solo una construcción híbrida propia que no encontramos en la literatura revisada (`F3-MIX`) queda sin fallos en la letra de la tabla, pero **no cuenta como solución sustantiva**: en el modelo usado la cláusula de sorpresa se cumple sola (no puede fallar), la víspera del último día el alumno ya cree que el examen será mañana y, si "sorpresa" significa "no creerlo", esa salida también se derrumba.
4. Por eso la paradoja no es un fallo de cálculo ni un misterio oculto del mundo, sino una bifurcación sobre qué reglas y definiciones estamos dispuestos a pagar —en especial, si "sorpresa" significa *no saber con certeza* o *no creer*—: **clasificación `(c)`** en el corte de soluciones publicadas (y colisión **solo literal** `(a)+(c)` bajo lectura existencial con `F3-MIX`, sin que `F3-MIX` cuente como un `(a)` real).
5. En términos simples, el computador sí resuelve qué se sigue de cada conjunto de reglas, pero no puede decidir por nosotros qué palabra o qué regla nos importa más conservar.

**Punto más débil de esta conclusión:** descansa en dos juicios externos a la máquina y en un límite de acceso bibliográfico: (i) que `F3-MIX` (que no encontramos en autores publicados y cuya sorpresa es trivial en su modelo testigo) quede fuera o sea penalizada por su coste en la víspera, (ii) que el caso límite de un solo día (`C6`) sea exigible a un problema semanal —pues al retirarlo en el abogado del diablo quedan **dos** versiones publicadas reforzadas sin fallos (`F6-DZ+` y `F6-KR+`)—, y (iii) que `23` obras relevantes (incluida Baltag & Smets LORI 2025) no pudieron leerse directamente por muro de pago.
