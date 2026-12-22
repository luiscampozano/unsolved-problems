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
  - **`(a)` se cumple solo en la letra (regla de equidad sobre las seis variantes con testigo trivial):** **`F3`** es la única familia consistente sin fallos (exclusivamente por `F3-MIX`: `10 P / 0 FD / 0 F! / 1 FA`). En el diagnóstico posterior a la auditoría (`F9b`, [`resultados/diagnostico_sorpresa_trivial.md`](../resultados/diagnostico_sorpresa_trivial.md)), Lean 4 probó que en `m_F3KB_dos_niveles N` y `m_F3KB_derrota N` la cláusula de sorpresa `S_K` nunca puede fallar (`Anuncio_K w ↔ E_exacto w`; `DiagF9b_F3MIX_S_K_trivial`, `DiagF9b_F3MIX_anuncioK_es_E_exacto`). **Ese mismo criterio no puede aplicarse solo contra `F3-MIX`:** el diagnóstico muestra la misma trivialidad en los modelos testigo principales de **seis variantes en total** (`F3-MIX`, `F2-Q`, `F2-B`, `F2-C`, `F3-WS` y `F6-DZ`). Esto es un **resultado estructural de esos modelos testigo**, no un defecto automático ni una afirmación sobre toda solución: *en estos modelos, dejar abierto «tal vez no haya examen» hace que la sorpresa salga gratis* (con causa distinta en `F2-C`, donde `m_chow_fuerte` opera con dos clases de equivalencia, y con un modelo alternativo `mQ2_F9b` en `F2-Q` donde `¬S 1` sí ocurre). Un defensor de Quine puede responder que dejar abierta esa posibilidad es justamente su solución, es decir, un rasgo y no un fallo. Si, por el contrario, se exige que la sorpresa pueda fallar en el testigo principal, el filtro descarta por igual a las seis variantes —no solo a `F3-MIX`— y deja `(a)` vacío (ver sensibilidad completa en §2.3). *(Por separado, `F3-MIX` mantiene costes propios ajenos a la trivialidad: `B_{N−1} E_{N−1}`, colapso bajo `F3-BS` y ningún autor publicado encontrado.)*
  - **`(c)` SE CUMPLE A LA VEZ:** **`15` de los `21` pares de familias consistentes distintas** contienen al menos un par de variantes estrictamente incomparables (**`34` pares de variantes en total = `29` entre familias distintas + `5` intra-familia**; los **`7`** pares LOO = **`5` entre familias distintas + `2` intra-familia** [`F2-Q vs F2-B`, `F2-Q vs F2-C`], todos anclados en `(F2-Q, C3) = F!`, **bajan a `0`** si esa casilla pasa a `FA` o `PASA`, dejando `32` [`27` interfam.] o `33` [`28` interfam.] pares totales y sin cambiar `15/21` familias). Además, **`3` pares de familias** (`F1 vs F6`, `F1 vs F7`, `F4 vs F6`) son incomparables en **todos** sus representantes consistentes; e incluso uniendo todos los `P` de cada familia contra sus fallos unánimes, **`F1` y `F7` siguen siendo estrictamente incomparables** (`F1` pasa `C4, C7` donde `F7` falla; `F7` pasa `C5` donde `F1` falla). Por eso **`(c)` se apoya en los `29` pares entre familias distintas (`34` totales) y en `15/21` pares de familias, NO en los `7` (`5` interfam.) pares LOO**. Además, si se excluyen por igual las **seis** variantes con testigo trivial, **`(c)` sobrevive pero más débil** (`6` consistentes, `7` pares incomparables, `0` LOO y `5` pares de familias; `4` pares si también sale `F4-TOP`, ver §2.3).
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

- **Interpretación del Corte 1:** **`(c)`** (elección entre axiomas o definiciones igualmente coherentes con costes distintos e incomparables), con un componente secundario **`(b)`** sobre el tipo de escenario real (futuro abierto vs. sobre sellado, memoria fiable vs. falible, espacio finito vs. continuo). Esta interpretación se apoya en los **`29` pares entre familias distintas (`34` totales)** y en los **`15/21` pares de familias distintas** (y en los `3` pares unánimes / `F1 vs F7`), **no** en los `7` (`5` interfam.) pares LOO. **Nota de equidad:** `F3-MIX` queda fuera del Corte 1 únicamente por atribución (*no encontramos* autor publicado), **no** por trivialidad de la sorpresa; cinco variantes publicadas presentes en este corte (`F2-Q`, `F2-B`, `F2-C`, `F3-WS` y `F6-DZ`) también tienen sorpresa trivial en su modelo testigo principal (y si se excluyen las seis por igual, quedan `6` consistentes, `7` pares incomparables, `0` LOO y `5` pares de familias; ver sensibilidad completa en §2.3).
- **Alcance exacto de `(F2-Q, C3) = F!` y control `mQ2_F9b` (`H6`, `F9b`):** el `F!` de `(F2-Q, C3)` se mantiene porque respeta la regla congelada (`resultados/traduccion_operativa.md`, l. 58), que nombra explícitamente el modelo `m_F2Q N`. **No es una imposibilidad general de la variante `F2-Q`:** el modelo `mQ2_F9b` (`DiagnosticoF9b.DiagF9b_F2Q_mQ2_reduce`, `Fin 3`, `N = 2`, clases `{0, 2}` y `{1}` en `t = 0`) **sí prueba** que bajo `S5 + Obs + Ret` con `E ∧ S`, `¬K_0 Anuncio` y sorpresa no trivial (`¬S 1`), el operador `R 0` puede descartar un día (`¬R 0 0 1`); lo que **no prueba** es que pueda descartarse el mundo sin examen (`R 0 0 2` sigue valiendo) ni que el alumno sepa que habrá examen (`K_0 E` sigue fallando).
- **Salvedad de sensibilidad (F6, `matriz_v3`):** al sustituir cada variante publicada por su versión reforzada (`CARTERA SOLO '+'` sin `INDIRECTA`), los `7` pares LOO base (`= 5` interfam. `+ 2` intra-familia; **→ `0`** si `(F2-Q, C3)` es `FA` o `PASA`) caen a `2` (`F1-HM+ vs F4-TOP`, `F1-HM+ vs F7-RAM+`), y a `0` al quitar `F1-HM+` y `C5`; además, **si se descarta `C6` (`N = 1`)**, tanto `F6-DZ+` como `F6-KR+` quedan sin fallos (`0 FD, 0 F!`). Por tanto, la robustez numérica de `(c)` depende de exigir `C6` (`N = 1`) y de las versiones base frente a las `+`.

---

### 2.3 Corte 2 — Con `F3-MIX` incluida (`16` filas en `matriz_principal`)

| Agregación / Vara | `(a)` | `(c)` | Lectura |
|---|---|---|---|
| **Principal (`C4` sobre `K`, `traduccion_operativa.md` l. 71) — Familia existencial** | **Solo en la letra (`F3`, vía `F3-MIX`; ver regla de equidad abajo)** | **Sí (`15/21` fam.; `34` var. = `29` interfam. + `5` intra; `7` LOO = `5` interfam. + `2` intra → `0` si `F2-Q/C3` es `FA`/`PASA`)** | **Colisión literal `(a)` + `(c)`** |
| **Principal (`C4` sobre `K`) — Familia conjuntiva** | **No** (`F3-WS`: `1 FD, 2 F!`; `F3-BS`: `5 FD, 2 F!`) | **Sí (`15/21` fam.; `34` var. = `29` interfam. + `5` intra; `7` LOO = `5` interfam. + `2` intra → `0` si `F2-Q/C3` es `FA`/`PASA`)** | Solo **`(c)`** |
| **Sensibilidad `v2` (`C4` sobre `B`, post-hoc Claude)** | **No** (`F3-MIX` cae a `C4 = FD`) | **Sí (`43` var.; `7` LOO = `5` interfam. + `2` intra → `0` si `F2-Q/C3` es `FA`/`PASA`)** | Solo **`(c)`** |
| **Sensibilidad `v3` (`CARTERA SOLO '+'` con `F3-KB+`)** | **Solo en la letra (`F3`, vía `F3-KB+`; misma regla si su testigo tiene `S_K` trivial)** | **Sí (`24` var., `2` LOO)** | Colisión literal `(a)` + `(c)` |

- **Costes propios de `F3-MIX` fuera de la batería `C1–C10b` (independientes de la trivialidad de la sorpresa, probados por máquina):**
  1. La víspera del último día el alumno ya **cree** que el examen será mañana (`B_{N−1} E_{N−1}`, `Abogado.Abogado_F3KBplus_exploratorio_cree_ultimo`; Isabelle `P9_F3MIX_vispera`).
  2. Si la sorpresa se mide con creencia `B` en lugar de conocimiento `K`, **todo `ModeloPlaus` colapsa** (`Familia3.F3KB_colapso_RM_doxastico`, sin hipótesis `hD`; Isabelle `P10_F3BS_colapso`) y `m_BS_lineal N` obliga a `K ¬S_B` (`FidelidadF6b.F3BS_punto_fijo_lineal`, `F3BS_C8_colapso_doxastico`, `F3BS_C9_condicional_colapso`).
  3. A nivel de atribución: **en la literatura que pudimos consultar, no encontramos ningún autor publicado que proponga `F3-MIX`** (ver §4).
  4. **Mezcla de modelos testigo (`H7`, `F9b`):** en `matriz_principal`, `F3-MIX` usa `m_F3KB_dos_niveles N` para `C1–C6` y `C10a`, `Fin N` para `C7`, un modelo de 2 agentes para `C8` y `m_F3KB_derrota N` para `C9` (tabla completa `16 × 11` en [`resultados/testigos_por_casilla.md`](../resultados/testigos_por_casilla.md)). El teorema `DiagnosticoF9b.DiagF9b_F3MIX_derrota_C1_a_C5` confirma que `m_F3KB_derrota N` **sí pasa `C1–C5` y `C9` para todo `N ≥ 2`** (sin creer `E_{N−1}` en la víspera), pero **falla `C6` (`N = 1`)**, **falla `Ret_B`** y conserva `S_K` trivial.

#### Regla de equidad y sensibilidad completa a la trivialidad de la sorpresa (`F9b`, `H1`)

- **Propiedad estructural compartida (no exclusiva de `F3-MIX`):** en [`resultados/diagnostico_sorpresa_trivial.md`](../resultados/diagnostico_sorpresa_trivial.md), la sorpresa no puede fallar en el modelo testigo principal de **seis variantes**: `F3-MIX` (`m_F3KB_dos_niveles N` y `m_F3KB_derrota N`, `DiagF9b_F3MIX_S_K_trivial`, `DiagF9b_F3MIX_anuncioK_es_E_exacto`), `F2-Q` (`m_F2Q N`, `DiagF9b_F2Q_S_trivial`), `F2-B` y `F3-WS` (`m_semana N`, `DiagF9b_m_semana_S_trivial`), `F6-DZ` (`m_S5_R N`, `DiagF9b_F6DZ_mS5R_S_trivial_en_dias`) y `F2-C` (`m_chow_fuerte`, `DiagF9b_m_chow_fuerte_S_trivial`). Por tanto, **no se aplica la exclusión por trivialidad solo a `F3-MIX`**: si se aplica como filtro, se aplica por igual a las seis.
- **Resultado estructural, no defecto automático:** *en estos modelos, dejar abierto «tal vez no haya examen» hace que la sorpresa salga gratis* (este mecanismo `wnone`/`none_run` opera en `F3-MIX`, `F2-Q`, `F2-B`, `F3-WS` y `F6-DZ`). **Respuesta del defensor de Quine:** mantener abierta la posibilidad de que no haya examen es precisamente lo que propone la solución de Quine; desde esa lectura, que la sorpresa quede garantizada es un rasgo buscado, no un fallo.
- **Alcance estricto (solo modelos testigo, nunca «toda solución»):** estos resultados conciernen únicamente a los modelos testigo usados aquí. En particular: (i) **`F2-Q` tiene otro modelo**, `mQ2_F9b` (`DiagnosticoF9b.DiagF9b_F2Q_mQ2_reduce`), donde la sorpresa **sí falla** (`¬S 1`, aunque `R 0 0 2` sigue valiendo y `K_0 E` sigue fallando); (ii) **en `F2-C` (`m_chow_fuerte`, `Fin 3`, `S5`) la causa es distinta**: dos clases de equivalencia hacen que ambas cláusulas de sorpresa valgan en `{0, 1, 2}` sin depender de accesibilidad persistente a `wnone` (`AnuncioChow` solo falla en `2` por `¬(P1 ∨ P2)`); y (iii) en `F2-B`, `F3-WS`, `F3-MIX` y `F6-DZ`, los testigos sin mundo sin examen (baraja `C7` sobre `Fin N` / `m_S5_D N`) sí permiten que la sorpresa falle.
- **Sensibilidad completa (`review/claude_checks/sensibilidad_trivialidad.py`):**

| Corte | Consistentes | Pares incomparables | LOO | Pares de familias | `sin fallos` |
|---|---:|---:|---:|---:|---|
| Base (`16` filas) | `12` | `34` (`29` interfam. + `5` intra) | `7` (`5` interfam. + `2` intra; → `0` si `F2-Q/C3` es `FA`/`PASA`) | `15/21` | `['F3-MIX']` |
| Sin las `6` triviales (`F3-MIX, F2-Q, F2-B, F2-C, F3-WS, F6-DZ`) | `6` | `7` | `0` | `5` | `[]` |
| Tampoco `F4-TOP` *(mixta: trivial en `C1–C2` sin puntos aislados; no trivial en `C3/C5` y `N` días)* | `5` | `4` | `0` | `4` | `[]` |
| Tampoco `F6-KR` *(mixta: trivial en `{0, 1}` de `V_KR_bloqueo`; no trivial en clase `GL` con refuerzo)* | `4` | `2` | `0` | `2` | `[]` |

Sin las seis variantes con testigo trivial, la lectura **`(c)` sobrevive, aunque más débil** (`6` consistentes, `7` pares incomparables, `0` LOO y `5` pares de familias, con `sin fallos = []`).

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
3. **Consistencia en la tabla (con reserva de trivialidad aplicada por igual):** bajo `¬K` para la sorpresa y `B` (`KD45`) para recibir el testimonio verbal, `F3-MIX` pasa las 10 pruebas expresables (`C1–C10a`), mantiene `K` como `S5 + Obs + Ret` clásico y evita el colapso doxástico. **Salvedad de `F9b` (`H1`, regla de equidad):** en los modelos testigo empleados (`m_F3KB_dos_niveles N` y `m_F3KB_derrota N`), `S_K` nunca puede fallar (`Anuncio_K w ↔ E_exacto w`; `DiagF9b_F3MIX_S_K_trivial`). Ese rasgo **no es exclusivo de `F3-MIX`**: afecta del mismo modo a los testigos principales de `F2-Q`, `F2-B`, `F2-C`, `F3-WS` y `F6-DZ`, y es un resultado estructural de esos modelos (*en estos modelos, dejar abierto «tal vez no haya examen» hace que la sorpresa salga gratis*, salvo `F2-C` en `m_chow_fuerte`, donde actúan dos clases de equivalencia; además `F2-Q` admite `mQ2_F9b` con `¬S 1`). Un defensor de Quine puede ver en ello el objetivo mismo de su salida; si se descarta como filtro, descarta por igual a las seis variantes (ver §2.3).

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
3. Solo una construcción híbrida propia que no encontramos en la literatura revisada (`F3-MIX`) queda sin fallos en la letra de la tabla. En su modelo testigo la sorpresa sale gratis —*en estos modelos, dejar abierto «tal vez no haya examen» hace que la sorpresa salga gratis*—, pero ese rasgo **no es exclusivo de `F3-MIX`**: lo comparten los modelos testigo de cinco soluciones publicadas (`F2-Q`, `F2-B`, `F3-WS`, `F6-DZ` y, por otra causa en su modelo, `F2-C`). No es un defecto automático (un defensor de Quine puede responder que dejar abierta esa posibilidad es justo su solución) ni vale para todo modelo posible (por ejemplo, `F2-Q` tiene otro modelo donde la sorpresa sí falla). Aparte de ese rasgo compartido, `F3-MIX` sí tiene costes propios: no encontramos un autor que la publique, la víspera del último día el alumno ya cree que el examen será mañana y, si "sorpresa" significa "no creerlo", esa salida se derrumba.
4. Por eso la paradoja no es un fallo de cálculo ni un misterio oculto del mundo, sino una bifurcación sobre qué reglas y definiciones estamos dispuestos a pagar —en especial, si "sorpresa" significa *no saber con certeza* o *no creer*—: **clasificación `(c)`** en el corte de soluciones publicadas, colisión **solo literal** `(a)+(c)` bajo lectura existencial con `F3-MIX`, y todavía **`(c)` (aunque más débil)** si se apartan por igual las seis variantes con testigo trivial (`6` consistentes, `7` pares incomparables, `0` que resistan quitar una prueba y `5` pares de familias; `4` pares si también sale `F4-TOP` y `2` si además sale `F6-KR`).
5. En términos simples, el computador sí resuelve qué se sigue de cada conjunto de reglas, pero no puede decidir por nosotros qué palabra o qué regla nos importa más conservar.

**Punto más débil de esta conclusión:** descansa en juicios externos a la máquina y en un límite de acceso bibliográfico: (i) cómo tratar la sorpresa trivial de los modelos testigo (si se usa para descartar `F3-MIX`, hay que descartar por igual a `F2-Q`, `F2-B`, `F2-C`, `F3-WS` y `F6-DZ`, donde `(c)` sobrevive más débil con `7` pares, `0` LOO y `5` pares de familias —`4` si además sale `F4-TOP`, `2` si también sale `F6-KR`—, frente a la respuesta quineana de que dejar abierto que no haya examen es la solución misma; y aparte quedan los costes propios de `F3-MIX`: no encontramos autor publicado y cree el examen en la víspera), (ii) que el caso límite de un solo día (`C6`) sea exigible a un problema semanal —pues al retirarlo en el abogado del diablo quedan **dos** versiones publicadas reforzadas sin fallos (`F6-DZ+` y `F6-KR+`)—, y (iii) que `23` obras relevantes (incluida Baltag & Smets LORI 2025) no pudieron leerse directamente por muro de pago.
