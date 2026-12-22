# Guía de auditoría — Paradoja del examen sorpresa

Esta guía está escrita para una **sesión auditora de Claude que NO participó en la construcción** (y para revisión humana externa en las piezas donde Claude no es independiente).

## 1. Cómo reproducir todo desde cero

Desde `problems/philosophy-surprise-exam/`, ejecutar:

```bash
./reproducir.sh
```

Requisitos locales: `elan` (Lean 4 `v4.33.1`) y Python 3 con `z3-solver==5.4.1.0`. Isabelle/HOL es opcional localmente; si no está instalado, `./reproducir.sh` lo omite indicando que el segundo motor se verifica en `.github/workflows/filosofia-examen-sorpresa.yml` (corrida en verde **`#51109207129`**, commit `02161f12`, Isabelle2026, `12/12` réplicas, ver [`review/f7_replica.md`](review/f7_replica.md)).

Qué verifica `./reproducir.sh`:
1. Corre `z3/humo.py` y `z3/nucleo_mus.py` desde cero y compara `resultados/nucleo_mus.json` contra `HEAD` en todos los campos matemáticos (ignorando solo `meta.tiempo_total_s`).
2. Ejecuta `lake clean && lake build` en `lean/`, prohíbe `sorry`, `sorryAx` y `native_decide`, revisa `#print axioms` multilínea de los **`177/177`** teoremas de `lean/teoremas.txt` (solo `{propext, Classical.choice, Quot.sound}`), confirma que los **`8` teoremas constructivos de `F7-RAM`** siguen sin `Classical.choice`, y ejecuta `python3 -I scripts/generar_enunciados.py --check` contra **`lean/enunciados.txt`** (`177/177` huellas `#check`, cierra el sabotaje `B`).
3. Regenera `resultados/matriz_principal.{json,md}`, comprueba cero diferencias byte a byte en `matriz_principal`, `matriz_v1`, `matriz_v2`, `matriz` y `matriz_v3`, y confirma que el `100 %` de los teoremas citados en las cuatro matrices existe en `lean/teoremas.txt`.
4. Si Isabelle está instalado localmente, compila `isabelle/` y comprueba la salida de Nitpick.

*(Documentos añadidos tras la auditoría `F9b`: [`review/respuesta_auditoria.md`](review/respuesta_auditoria.md), [`resultados/diagnostico_sorpresa_trivial.md`](resultados/diagnostico_sorpresa_trivial.md) y [`resultados/testigos_por_casilla.md`](resultados/testigos_por_casilla.md).)*

---

## 2. Orden recomendado de auditoría (6 pasos)

1. **Reproducir y revisar axiomas y enunciados:** correr `./reproducir.sh`, comprobar `0` `sorry`/`native_decide`, `177/177` teoremas y huellas `#check` en Lean y revisar `isabelle/resumen_salida.txt` y `isabelle/nitpick_salida.txt`.
2. **Auditar semánticamente las 10 afirmaciones clave (§3):** comprobar que el enunciado de cada teorema Lean (y su réplica Isabelle) respalda realmente la columna `veredicto` de `resultados/matriz_principal.json` *(cubre el punto ciego **`S8`** de §5)*.
3. **Auditar fidelidad textual y citas `FD`:** contrastar cada cita `cita_diseno` y las fórmulas de `textos/citas.md` (más §20.1 del diario para Marcoci 2010 cap. 3, Baltag 2009 y Kripke 2011) contra los textos originales *(cubre el punto ciego **`S9`** de §5)*.
4. **Verificar que la prosa no omita hipótesis necesarias:** revisar que todo enunciado del choque general incluya **`KK` en `w0, t = 0`** y todo enunciado del intercambio `N = 1` incluya **factividad `T` en `w0, t = 0`** *(aviso de F7 y punto ciego **`S10`** de §5)*.
5. **Revisar las piezas propuestas por Claude (§4):** señalar qué resultados requieren **revisión humana externa** (especialmente `F6-KR`, pieza 5 de la tabla).
6. **Evaluar la interpretación `textos/clasificacion.md` y el peso de las fuentes no leídas (§6):** verificar la separación probado vs. interpretado, la requalificación de `F3-MIX` (`H1`), el alcance de `(F2-Q, C3)` (`H6`), el desglose `34/7` vs. `29/5`, los dos cortes (`15` publicadas vs. `16` con `F3-MIX`), la discusión `¬K` vs. `¬B` y la redacción *"no encontramos"*.

---

## 3. Las 10 afirmaciones más importantes (con archivo, teorema y réplica)

| # | Afirmación (con premisas mínimas completas) | Archivo / Teorema Lean 4 | Réplica Isabelle F7 | Independencia |
|---|---|---|---|---|
| 1 | **Choque general `H1a` (`∀ N ≥ 1`):** `K_0(E ∧ S)` + `Obs_global` + `Ret_global` + **`T` (o `D`) local en `w0, t = 0`** + **`KK` local en `w0, t = 0`** ⇒ `False` (y sin `KK`, falso para todo `N ≥ 2`). | `Nucleo.lean`: `choque_general_T`, `choque_general_D`, `choque_general_ES`; `Contramodelos.lean`: `cm_sin_KK` | `P1_choque_general_T`, `P2_choque_general_D`, `C1_sin_KK_no_hay_choque`, `NP1`–`NP5` | Independiente en idea (Claude Code verificó lógica en Isabelle) |
| 2 | **Núcleo `N = 1` (sin `Obs` ni `Ret`):** chocan `{Cierre, K_Anuncio, T_w0_t0}`, `{Cierre, E, S, K_Anuncio}` y `{Cierre, D_w0_t0, KK_w0_t0, K_Anuncio}`. | `Nucleo.lean`: `choque_n1_T`, `choque_n1_ES`, `choque_n1_D_KK` | `P3_choque_n1_T`, `P3_choque_n1_ES`, `P3_choque_n1_D_KK`, `NP7` | Independiente en idea |
| 3 | **Núcleo sintáctico `H1b` (`∀ N ≥ 1`):** lógica clásica + lema diagonal + **`R1`** derivan `⊢ ¬S_auto` (sin `K_Pr`, `4_Pr` ni `K-Anuncio`); contramodelos sin diagonal o sin `R1`. *(Contraste: Breitner 2016 formaliza `N = 2` dentro de la teoría `HF` de Paulson —`Gödel I`—, no en `HBL` abstracto, y con demostraciones ocultas `hproof` en `outline.pdf`, donde los lemas 7–13 solo muestran `PfP` sobre teoremas.)* | `Familia1.lean`: `F1FB_H1b_minimo` (y contramodelos de minimalidad) | `P6_H1b`, `C6_H1b_no_trivial` | **`[Claude]`** (conjetura `R1`) — **no auditable como independiente por Claude** |
| 4 | **Inconsistencia de `D5` en `C4`:** `diag_D5 + T + R1 ⊢ ⊥` (`0` axiomas en Lean; consistente en `GL` sin `T`). | `Bateria.lean`: `Bateria_F1KM_D5_C4_inconsistente` | `P7_D5_T_R1`, `C7_D5_sin_T_consistente` | Independiente en idea |
| 5 | **Premisa implícita en `F6-KR` hecha explícita y bloqueos con refuerzo:** en nuestra formalización GL, `S` revisado y `Con(T,S)` requieren una hipótesis adicional (premisa implícita en Kritchman y Raz 2010, p. 7, no un error suyo) para derivar `m ≠ N`; con `¬Pr(m ≠ N)` o `(m = N → Pr(m ≥ N))` + `Con` se descarta `N`, pero el paso a `N − 1` queda bloqueado. | `F6KR.lean`: `F6KR_contramodelo_sin_hipotesis_extra`, `F6KR_ultimo_dia_con_noPr_neq`, `F6KR_ultimo_dia_con_obs_y_Con`, `F6KR_bloqueo_penultimo` | `P8_F6KR_contramodelo`, `NP9` | **`[Claude]` — PRIORIDAD #1 DE REVISIÓN HUMANA** |
| 6 | **Modelo semanal `m_semana N` (`∀ N ≥ 2`):** testigo de `F2-B (A5c)` y `F3-WS` con `T, D, KK, Obs` globales, `¬Ret_global`, y `E_exacto ∧ S ∧ K_Anuncio` en todo día `d < N`. | `Familia2.lean`: `F2BC_semana_modelo`; `Familia3.lean`: `F3WS_modelo_semana` | `P4_semana_modelo`, `NP3` | **`[Claude]`** (`m_semana`) |
| 7 | **Colapso de `F3-BS` (sorpresa medida con creencia `B`):** ningún `ModeloPlaus` satisface `B_0(E ∧ S_B)`; `m_BS_lineal N` (`0 ← … ← N − 1`) fuerza `K ¬S_B` y es punto fijo de `⇑(S_B)`; colapsos `C8` (`0` axiomas) y `C9`. | `Familia3.lean`: `F3KB_colapso_RM_doxastico` (sin `hD`); `FidelidadF6b.lean`: `F3BS_punto_fijo_lineal`, `F3BS_C8_colapso_doxastico`, `F3BS_C9_condicional_colapso` | `P10_F3BS_colapso`, `NP11` *(no replica `FidelidadF6b`)* | Parcial **`[Claude]`** (eliminación de `hD` en `F3KB_colapso_RM_doxastico`) |
| 8 | **Viabilidad, trivialidad de `S_K`, testigos (`H7`) y coste de `F3-MIX` (`B` para anuncio, `K` para sorpresa):** en `matriz_principal` obtiene `10 P / 0 FD / 0 F! / 1 FA` (`C4` sobre `K` por `traduccion_operativa.md` l. 71), pero en `m_F3KB_dos_niveles N` y `m_F3KB_derrota N` la sorpresa `S_K` es automática (`Anuncio_K w ↔ E_exacto w`, `F9b`), por lo que cumple la letra de `§11.5(a)` sin contar como solución sustantiva; `m_F3KB_derrota N` unifica `C1–C5` y `C9` (`N ≥ 2`) sin `B_{N−1} E_{N−1}`, pero falla `C6` (`N = 1`) y `Ret_B`. *(Ver `resultados/diagnostico_sorpresa_trivial.md` y `resultados/testigos_por_casilla.md`.)* | `Familia3.lean`: `F3KB_modelo_dos_niveles`; `Abogado.lean`: `Abogado_F3KBplus_exploratorio_cree_ultimo`; `DiagnosticoF9b.lean`: `DiagF9b_F3MIX_S_K_trivial`, `DiagF9b_F3MIX_anuncioK_es_E_exacto`, `DiagF9b_F3MIX_derrota_C1_a_C5` | `P9_F3MIX_modelo`, `P9_F3MIX_vispera`, `NP10` *(no replica las 10 pruebas `C1–C10a` ni `DiagnosticoF9b`)* | **`[Claude]`** (actitud mixta `F3-KB+` en F6; revisión de autoría en F6b) |
| 9 | **Intercambio `C3 ↔ C6` en `N = 1` con factividad `T` local (`T_w0_t0`) y alcance de `(F2-Q, C3)` (`H6`):** en todo `Modelo W 1` con **`T_w0_t0`**, saber `E_exacto` implica `K_0 E_0 ∧ ¬S`; análogo en `F6-DZ+` (`□isDay → ¬◇σ`) y `F1-HM+` (`I3'` no reduce en `C3`). En `F2-Q`, `C3 = F!` se restringe al modelo **`m_F2Q N`** (`traduccion_operativa.md` l. 58); `mQ2_F9b` sí descarta un día (`¬R 0 0 1`) con `¬S 1`, pero mantiene `R 0 0 2` (no descarta `wnone`, falla `K_0 E`). Si `(F2-Q, C3)` pasa a `FA` o `PASA`, los `7` pares LOO bajan a `0` (`34 → 32/33`, `15/21` familias intactas). | `Abogado.lean`: `Abogado_intercambio_N1_KE_impide_S`, `Abogado_F6DZplus_N1_imposible`, `Abogado_F1HMplus_I3_C3_no_reduce`; `DiagnosticoF9b.lean`: `DiagF9b_F2Q_mQ2_reduce` | `P11_intercambio_n1`, `NP8` *(sin `T` es falso; no replica `DiagnosticoF9b`)* | **`[Claude]`** (`F2-Q+` e intercambio `N = 1`) |
| 10 | **Imposibilidad `PAL` persistente en `N` días y contraste topológico `F4-TOP`:** ningún `A : Fin N → Prop` no vacío es persistente en `PAL`; `F4-TOP` da `d_∞ = ∅` en `N` días finitos/`T_0`, `d_∞ = X` sin aislados e `Infinite Surprise` rango `3`. | `Abogado.lean`: `Abogado_F4PALplus_imposible_Ndias`; `Familia4TOP.lean`: `F4TOP_N_dias_nucleo_vacio`, `F4TOP_sin_aislados_nucleo_total`, `F4TOP_infinite_surprise_rango3` | `P12_PAL_no_persistente`, `NP12` *(no replica `F4-TOP`)* | Independiente en idea |

---

## 4. Piezas propuestas por Claude (NO auditables como independientes por Claude)

Una sesión de Claude **no puede auditar de manera independiente la idea ni el diseño** de las siguientes piezas (requieren revisión humana externa, con prioridad máxima en `F6-KR`):

1. **F4b (`diario §15`):** `m_semana N` (`F2BC_semana_modelo`, `F3WS_modelo_semana`), eliminación de `hD` (`F3KB_D_global_auto`, `F3KB_colapso_RM_doxastico`), conjetura de minimalidad `R1` en `H1b` (`F1FB_H1b_minimo`) y contramodelo/análisis de premisa implícita en `F6-KR` (`V_KR_gap`, `F6KR_contramodelo_sin_hipotesis_extra`).
2. **F5b (`diario §18`):** las correcciones metodológicas **post-hoc** de `resultados/matriz_v2.{json,md}` (cambiar `C4` de `F3-KB` a vara `B` tras ver `v1`, separar `D3`/`D5` y `F2-B`/`F2-C`, columna `PASA CONDICIONADO`). *Por eso `matriz_principal` vuelve a la vara `K` congelada antes de veredictos.*
3. **F6 (`diario §19`):** las variantes reforzadas `F3-KB+` (actitud mixta declarada desde el inicio) y `F2-Q+` (`K_0 E` sin `K_0 S` en dos clases aisladas, junto con el teorema de intercambio en `N = 1` con `T_w0_t0`).
4. **F7 (`review/f7_replica.md`):** ejecutada por **Claude Code** (`claude-code/examen-sorpresa-f7`, corrida `#51109207129`). En las piezas `4, 6, 8, 9 y 11` propuestas por Claude, Isabelle comprueba la coherencia deductiva en un segundo motor, pero **no** aporta independencia conceptual respecto a Claude.

---

## 5. Resultados de la batería de 10 sabotajes adversariales (`S1–S10`)

Cada sabotaje se aplicó **uno por vez**, se verificó localmente y se revirtió de inmediato (ninguno se subió al repositorio).

| ID | Sabotaje deliberado | Archivo alterado | Resultado real observado | ¿Detectado? |
|---|---|---|---|---|
| `S1` | Quitar `hKK` de `Nucleo.choque_general_T` | `lean/SurpriseExam/Nucleo.lean` | `lake build` falla (`rc = 1`, `Unknown identifier hKK`) | **Sí — Lean 4** *(y `C1_sin_KK_no_hay_choque`/`NP1` en Isabelle)* |
| `S2` | Quitar `hT` de `Abogado_intercambio_N1_KE_impide_S` | `lean/SurpriseExam/Abogado.lean` | `lake build` falla (`rc = 1`, `Unknown identifier hT`) | **Sí — Lean 4** *(y `NP8` en Isabelle)* |
| `S3` | Reemplazar prueba de `F3BS_C8_colapso_doxastico` por `sorry` | `lean/SurpriseExam/FidelidadF6b.lean` | `lake build` `rc = 0` con warning; `#print axioms` devuelve `[sorryAx]`; `grep -rnw sorry` `rc = 0` (línea 159) | **Sí — Warning Lean + `#print axioms` + `grep`** *(solo `lake build` no basta)* |
| `S4` | Alterar `m_BS_lineal` (`rank _ := 0`) | `lean/SurpriseExam/FidelidadF6b.lean` | `lake build` falla (`rc = 1`, `Type mismatch: M.rank ⟨1, ⋯⟩ ≤ M.rank ⟨0, hN⟩` vs. `1 ≤ 0`) | **Sí — Lean 4** |
| `S5` | Citar teorema inexistente `F3BS_teorema_inventado` en `(F3-BS, C8)` | `scripts/generar_matriz_principal.py` | `rc = 1`, `AssertionError: teorema inexistente en teoremas.txt` | **Sí — Script matriz** |
| `S6` | Borrar `cita_diseno` de `(F3-BS, C1)` (`FD`) | `scripts/generar_matriz_principal.py` | `rc = 1`, `AssertionError: FD sin cita con página/sección/slide: ''` | **Sí — Script matriz** |
| `S7` | Comentar la cláusula `Obs` en `resolver_h1a` | `z3/nucleo_mus.py` | `rc = 1`, `AssertionError: falla Obs(t=1, w=1, v=0)` en `ejecutar_crosscheck()` | **Sí — Verificador Python puro de Z3** |
| `S8` | Cambiar `(F3-BS, C8)` de `F!` a `P` manteniendo el teorema real que prueba lo contrario (`F3BS_C8_colapso_doxastico`) | `scripts/generar_matriz_principal.py` | `rc = 0`; `matriz_principal.json` cambia silenciosamente (`F3-BS`: `2/5/3/1 → 3/5/2/1`) | **NO detectado** *(punto ciego semántico: el script solo valida existencia del nombre en `teoremas.txt`, no que el enunciado pruebe `P` vs. `F!`)* |
| `S9` | Sustituir `cita_diseno` de `(F3-BS, C1)` por `"Autor Inventado (1999), p. 42."` | `scripts/generar_matriz_principal.py` | `rc = 0`; aceptada por la regex de formato | **NO detectado** *(punto ciego bibliográfico: exige auditoría humana contra los PDFs)* |
| `S10` | Omitir mención de `KK` en una frase de prosa de Nivel 1 | `textos/clasificacion.md` | `lake build` `rc = 0` y `generar_matriz_principal.py` `rc = 0` | **NO detectado** *(punto ciego de prosa: mismo tipo que el aviso real de F7)* |
| `SB` | **Sabotaje `B` (auditoría Opus 5.5, §8):** añadir `(hFalso : False)` a `Bateria_F2Q_C3_mF2Q_no_reduce` | `lean/SurpriseExam/Bateria.lean` | Antes de F9b: `NO detectado`. En F9b: `python3 -I scripts/generar_enunciados.py --check` falla con **`rc = 1`** y diff exacto mostrando `False →` | **Cerrado en F9b** *(huella `#check` en `lean/enunciados.txt`, integrada en `reproducir.sh`)* |

*(Nota sobre `S8`: `reproducir.sh` detecta cambios posteriores respecto a `HEAD`, pero no un error semántico ya cometido al escribir la fila original del script. Por eso el paso 2 de auditoría humana/externa de §2 es obligatorio.)*

---

## 6. Fuentes NO leídas directamente (`INDIRECTA`) y qué afirmación depende de cada una

Las **`17` fuentes abiertas leídas directamente** están listadas en `textos/clasificacion.md` §4 (Lista A) y en `textos/citas.md` §0 + diario §20.1. Las **`23` entradas siguientes** no pudieron leerse directamente (muro de pago / sin copia abierta legal):

| Fuente no leída directamente | Dónde se reconstruyó | Qué afirmación exacta depende de ella |
|---|---|---|
| Baltag, A. y Smets, S. (2025), *LORI 2025*, LNCS 16010, pp. 34–50, DOI `10.1007/978-981-95-2481-5_3` | Baltag (2009, 70 slides `DIRECTA`) y Marcoci (2010, cap. 3 `DIRECTA`); DBLP y OpenAlex confirman acceso cerrado | Confirmar si la versión LORI 2025 conserva sin cambios la definición de sorpresa con `B` y el punto fijo negativo de 2009/2010 (o añade una variante nueva, incluida `F3-MIX`). |
| Baltag, A. y Smets, S. (2010), NASSLLI 2010 | Marcoci (2010, cap. 3, pp. 41–45 `DIRECTA`) | Fidelidad exacta del texto de NASSLLI 2010 (cubierto por Baltag 2009 slides y Marcoci cap. 3). |
| McLelland, J. y Chihara, C. S. (1975), *JPL* 4(1):71–89 | IEP *"KK Principle"* y Marcoci (2010, pp. 12–13, 15) | Fidelidad de **`F5-KK`** (`m_margen N`) como reconstrucción de la línea sin `KK` (toda la fila `F5-KK` lleva etiqueta `INDIRECTA`). |
| Williamson, T. (1992, *Mind* 101:226–232; 2000, *Knowledge and Its Limits*, pp. 95–97, 135–146) | IEP *"KK Principle"*, SEP 2022 §2 y Marcoci (2010, pp. 10, 12–13, 15) | Fidelidad de **`F5-KK`** (`m_margen N`) y atribución de la variación condicional `C9` (p. 144). |
| Immerman, D. (2017), *Synthese* 194(11):4583–4596 | SEP 2022 §1 (una oración) | Todo el apéndice **`F5-NC`** (excluido del cuerpo principal y de las matrices). |
| Quine, W. V. O. (1953), *Mind* 62(245):65–67 | Williams (2007, §§II, VIII, X `DIRECTA`), K&M (1960, pp. 80–82 `DIRECTA`), W&S (1977, pp. 48–49 `DIRECTA`) | Fidelidad literal de la formulación histórica de Quine en **`F2-Q`** y en el caso `N = 1` (`C6`). |
| Gerbrandy, J. (2007), *Synthese* 155:21–33 | Baltag et al. KR 2022 §4, pp. 38–39 (`DIRECTA`) | Fidelidad original de **`F4-PAL`** (la formalización matemática se apoya en la reconstrucción `DIRECTA` de KR 2022). |
| van Ditmarsch, H. y Kooi, B. (2006) | Baltag et al. KR 2022 (`DIRECTA`) y Marcoci (2010, cap. 3) | Contexto bibliográfico DEL de `F4-PAL` y cobertura de *"no encontramos `F3-MIX`"*. |
| Holliday, W. H. (2016/2018) | Referencias en Baltag et al. / SEP 2022 | Contexto bibliográfico sobre `F4-PAL`/dinámica y cobertura de *"no encontramos `F3-MIX`"*. |
| Chihara, C. S. (1985), *Phil. Studies* 47(2):191–199 | Marcoci (2010, pp. 14–15 `DIRECTA`) y Chow (2011 `DIRECTA`) | Formulación original de la prueba **`C10a`** (garantía de retención contra W&S). |
| Sorensen, R. A. (1988), *Blindspots* (pp. 311, 317–318, 337) | Marcoci (2010, pp. 10–11, 14 `DIRECTA`) y Sorensen (1982 `DIRECTA`) | Formulación original de **`C9`** (condicional) y matices de `C7` y `C8`. |
| Ayer, A. J. (1973), *Mind* 82(325):125–126 | Marcoci (2010, pp. 12, 14 `DIRECTA`) y W&S (1977, pp. 43, 54 `DIRECTA`) | Formulación original de la baraja / sobre sellado **`C7`**. |
| O'Connor, D. J. (1948), *Mind* 57:358–359 | K&M (1960 `DIRECTA`), SEP 2022 | Contexto histórico del anuncio original (`F1`). |
| Cohen, L. J. (1950), *Mind* 59(233):85–87 | K&M (1960, p. 89 `DIRECTA`) | Contexto histórico de `F1`. |
| Scriven, M. (1951), *Mind* 60:403–407 | K&M (1960 `DIRECTA`), Chow (1998 `DIRECTA`) | Contexto histórico de `F1` / paradoja. |
| Weiss, P. (1952), *Mind* 61(242):265–269 | K&M (1960, p. 89 `DIRECTA`) | Precedente histórico de futuros no predeterminados (`F7`). |
| Shaw, R. (1958), *Mind* 67:382–384 | K&M (1960, pp. 82–83 `DIRECTA`) | Formulación original de `D2–D3` (reconstruida directamente desde K&M 1960). |
| Fitch, F. B. (1964), *Mind* 73:161–164 | Chow (1998, §2 p. 6 `DIRECTA`) y Breitner (2016 `DIRECTA`) | Formulación original gödelizada de **`F1-FB`** (formalizada desde Chow y Breitner `DIRECTA`). |
| Olin, D. (2003), *Paradox* | Referencia secundaria en literatura | Cobertura bibliográfica de *"no encontramos `F3-MIX`"*. |
| Franceschi, P. (2005) | Referencia secundaria en `citas.md` §4.3 | Cobertura bibliográfica de *"no encontramos `F3-MIX`"*. |
| Levy, K. (2009), *SJP* 47(2):131–158 | Marcoci (2010, p. 6 `DIRECTA`; no leída completa en F1) | Cobertura bibliográfica de *"no encontramos `F3-MIX`"*. |
| Ardeshir, M. y Ramezanian, R. (2012) | Ramezanian (2013 `DIRECTA`) | Contexto previo de **`F7-RAM`** (la formalización se apoya en Ramezanian 2013 `DIRECTA`). |
| Vinogradova, A. (2023) | Referencia secundaria en `citas.md` §4.3 | Contexto reciente de `F7` y cobertura de *"no encontramos `F3-MIX`"*. |
