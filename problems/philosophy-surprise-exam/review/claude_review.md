# Auditoría independiente — Paradoja del examen sorpresa

- **Auditor:** Claude Opus 5.5 (`claude-opus-5-5`), sesión nueva de Claude.
- **Rama de trabajo:** `claude/auditoria-examen-sorpresa`, creada desde el commit auditado `5f3a6f870a22bd0c1a854aa15991843d80146796` (rama `antigravity/examen-sorpresa`).
- **Inicio:** 2026-12-22, 15:10 (Ecuador, UTC−5).
- **Independencia:** no consulté la memoria del proyecto ni otros chats sobre este trabajo. Juzgo solo por los archivos del commit.

---

## 1. Juicio a ciegas (escrito ANTES de abrir `matriz_principal` y `textos/clasificacion.md`)

**Material leído:** §11 del diario, `resultados/traduccion_operativa.md`, `textos/citas.md`, las definiciones de `Nucleo.lean` y la lista de definiciones de `Familia2/3/5`, `FidelidadF6b` y `F6KR`.

**Convenciones:**
- P = PASA
- FD = FALLO POR DISEÑO
- F! = FALLO DESCUBIERTO
- FA = FUERA DE ALCANCE

| Casilla | Mi veredicto a ciegas | Razón (antes de ver la matriz) |
|---|---|---|
| F1-HM / C5 | **FD** | Halpern y Moses declaran que la versión iterada `I5'` no tiene solución. La sorpresa de `I4'` no sobrevive a reanunciarla, y es un precio que ellos mismos admiten. |
| F2-Q / C3 | **F!** | Si el alumno no sabe el anuncio (`¬K_0 Anuncio`), `R_0` debería conservar las alternativas de Quine, incluido "sin examen". El anuncio no reduce nada, y Quine/Williams no declaran renunciar a que informe. |
| F2-B / C8 | **F!** | El mecanismo de Binkley con `A5c` bloquea la anticipación entre días. En la versión sincrónica sin tiempo no hay nada que bloquear, y Chow muestra `¬K_a K_b (‡)` en `KT`. No es un precio declarado. |
| F2-C / C7 | **P** | El análisis de Chow (el anuncio es satisfacible, pero `K_aK_b` falla) no depende de un mundo sin examen. Fijar `E` de antemano no debería romperlo. |
| F3-WS / C10a | **FD** | Wright y Sudbury rechazan explícitamente la retención `d(iv)`. `C10a` evalúa justo `Ret_global`, así que es un precio declarado. |
| F3-MIX / C4 | **P** | La traducción operativa (`M1-Plaus`) evalúa `C4` sobre `K` (S5: LEM, `T`, cierre); `B` en KD45 solo se anota. |
| F3-MIX / C9 | **P** | Con la creencia `B` recibiendo el anuncio condicional, debería haber un testigo (`m_F3KB_derrota`). |
| F3-BS / C3 | **FD** | Si la sorpresa se mide con `B`, `B_0(E ∧ S_B)` es insatisfacible (punto fijo negativo de Baltag y Smets). No hay estado consistente que reciba el anuncio, y esta familia declara esa autoderrota mooreana. Dudo entre FD y F!. |
| F4-TOP / C1 | **P** | La traducción pide no vacuidad de `⊙⊤` en *alguna* topología evidencial permitida (por ejemplo, sin puntos aislados, `d_∞ = X`). En `N` días finitos sería vacío. |
| F5-KK / C6 | **F!** | En `N = 1` el choque usa solo `T` y cierre, sin `KK` (`choque_n1_T`). Rechazar `KK` no salva el caso de un día, y esa familia no lo declara. |
| F6-KR / C3 | **P (condicionado)** | Solo con la hipótesis adicional (`¬Pr(m≠N)` u `Obs` + `Con`) se descarta el último día y se conservan los demás. Sin ella, la brecha impide la reducción. |
| F7-RAM / C4 | **FD** | La lógica constructiva rechaza el tercero excluido por diseño (es el ejemplo de §11.2, H6). |

*(Este bloque se comprometió en git antes de abrir la matriz; ver la sección 2 para la comparación.)*

---

## 0. Ficha

- **Fecha:** 2026-12-22 (Ecuador, UTC−5).
- **Modelo:** Claude Opus 5.5 (`claude-opus-5-5`).
- **Commit auditado:** `5f3a6f870a22bd0c1a854aa15991843d80146796` (rama `antigravity/examen-sorpresa`).
- **Juicio a ciegas comprometido en:** `a299a96f` (antes de abrir la matriz).
- **Scripts propios:** `review/claude_checks/`.
  - `enunciados.py`: extrae el enunciado Lean de cada teorema citado por casilla.
  - `TrivialidadF3MIX.lean`: dos teoremas nuevos que compilan contra el proyecto.
  - `recalculo_pares.py`: recálculo independiente de los pares incomparables.
- **Lo que NO pude comprobar:**
  1. **La réplica Isabelle (F7).** No tengo Isabelle aquí. La corrida CI `#51109207129` la cito como afirmación del constructor, sin verificar.
  2. **Kripke 2011 (pp. 27–40).** No descargué el PDF, así que la cita queda como "no se pudo abrir".
  3. **Binkley 1968, Halpern y Moses p. 284 (`I1`), Williams 2007 y las 23 fuentes de la Lista B.** No las abrí, o son de pago.
  4. **Breitner 2016.** Solo vi el `outline.pdf`, con las demostraciones ocultas (`hproof`).

---

## 2. Veredicto global: **CORRECTO CON OBSERVACIONES**

**Lo que se sostiene:**
- La base mecánica es sólida. `./reproducir.sh` termina con rc = 0 en 57 s y da 168/168 teoremas sin `sorry`, sin `native_decide` y solo con axiomas estándar.
- Mi grep independiente no encuentra `axiom`, `opaque`, `unsafe`, `admit` ni `implemented_by`.
- El núcleo lógico (Nivel 1) está bien demostrado y sus hipótesis mínimas son correctas.

**Lo que no se sostiene tal como está escrito:**
- **La lectura "(a)" vía `F3-MIX`.** La "sorpresa" de `F3-MIX` es trivial: la demostré vacua en Lean (hallazgo H1).
- **Varias casillas de la matriz.** Usan varas distintas para casos equivalentes (H2–H6).
- La conclusión "(c)" sobre las soluciones publicadas sobrevive, pero sus cifras exactas (34 / 7 / 15 de 21) dependen de esas casillas.

No es INCORRECTO porque ningún teorema es falso y el corte de soluciones publicadas no depende de `F3-MIX`. Pero H1 debe corregirse antes del paper.

---

## 3. Las 10 afirmaciones de la guía

| # | Afirmación | Juicio | Razón / mi prueba | ¿Independiente? |
|---|---|---|---|---|
| 1 | Choque general `H1a` con `T` (o `D`) y `KK` locales; sin `KK`, falso para `N ≥ 2` | **Correcta** | Leí `choque_general_T`: sus hipótesis son exactamente `K_Anuncio`, `Obs_global`, `Ret_global`, `KK_w0_t0` y `T_w0_t0`. `cm_sin_KK` da un modelo de 3 mundos con todo lo demás y `¬KK_w0_t0`. Repetí el sabotaje S1 (quitar `hKK`) y la compilación falla. | Sí |
| 2 | Núcleo `N = 1` sin `Obs` ni `Ret` | **Correcta** | Leí los enunciados con `enunciados.py`; compilan y usan solo axiomas estándar. | Sí |
| 3 | `H1b`: clásica + diagonal + `R1` ⊢ ¬S_auto | Correcta en Lean | Compila. Coincide con Breitner 2016 (lemas 8–13, que solo usan `PfP` de teoremas; las demostraciones no se ven en el outline). | **NO INDEPENDIENTE** |
| 4 | `D5 + T + R1 ⊢ ⊥` | **Correcta** | El enunciado concuerda; 0 axiomas. | Sí |
| 5 | Brecha `F6-KR` | Correcta como hecho formal; **dudosa como crítica a K&R** | K&R p. 7 afirman que el argumento sigue "iff T+S es inconsistente". Eso supone implícitamente que el jueves por la noche los alumnos tienen `m ≥ 5` como teorema (la frase "the students will know"). La "brecha" es una premisa implícita de K&R, no un error suyo. | **NO INDEPENDIENTE** |
| 6 | `m_semana N` | Correcta (compila, enunciado coherente) | — | **NO INDEPENDIENTE** |
| 7 | Colapso de `F3-BS` | **Correcta** | Los enunciados concuerdan. Reproduce el "punto fijo negativo" de Baltag 2009, slides 61–62. | Sí, salvo la eliminación de `hD` (NO INDEPENDIENTE) |
| 8 | `F3-MIX`: 10 P / 0 FD / 0 F! / 1 FA y su coste en la víspera | **Dudosa** | Los teoremas son verdaderos, pero los PASA descansan sobre una sorpresa vacua. Probé `S_K_trivial` y `anuncioK_es_E_exacto` (ver H1). | **NO INDEPENDIENTE** (F3-KB+) |
| 9 | Intercambio `N = 1` con `T` local | Correcta | Enunciado con `T_w0_t0` explícito. | **NO INDEPENDIENTE** |
| 10 | PAL no persistente; `F4-TOP` con `d_∞` | **Correcta** | Además confirmé contra el PDF la errata de KR 2022, p. 39 (ver la sección 6). | Sí |

---

## 4. Hallazgos (por severidad)

### H1 — ALTA: en `F3-MIX` la sorpresa medida con `K` se cumple sola

- **Archivos:**
  - `lean/SurpriseExam/Familia3.lean`: `ModeloPlaus`, `R_K` y `m_F3KB_dos_niveles` (l. ~200–210);
  - `resultados/matriz_principal.json`, fila `F3-MIX`;
  - `textos/clasificacion.md` §2.1, §2.3, §3.1 y §5.3.
- **Qué pasa:**
  - En todo `ModeloPlaus`, `R_K t` solo distingue por los días ya observados (`j < t`).
  - Si existe un mundo sin examen (`wnone`), ese mundo es siempre `R_K d`-accesible desde cualquier mundo con examen el día `d`.
  - Por tanto, `¬K_d E_d` vale siempre y `S_K` es verdadera en todo mundo con a lo sumo un examen.
  - Lo demostré en `review/claude_checks/TrivialidadF3MIX.lean`, que compila contra el proyecto:
    - `S_K_trivial`: `S_K w` para todo `w` con unicidad, si existe un mundo sin examen;
    - `anuncioK_es_E_exacto`: en `m_F3KB_dos_niveles N`, `Anuncio_K w ↔ E_exacto w`.
- **Por qué importa:**
  - `B_0(Anuncio_K)` equivale a "creo que habrá exactamente un examen". La "sorpresa" no restringe nada.
  - Los 10 PASA de `F3-MIX` (C1, C2, C5, C6…) no muestran que la paradoja se disuelva. Muestran que, si la sorpresa no puede fallar, no hay paradoja.
  - De ahí salen la "colisión (a)+(c)", `sin_fallos=['F3-MIX']` y la frase de §5.3: "evita todos los fallos de la tabla".
  - El coste `B_{N−1} E_{N−1}` ya está declarado, pero el texto lo presenta como un precio oculto. Es la manifestación del vacío.
- **Corrección propuesta:**
  - Declarar en `clasificacion.md` y en la matriz que `S_K` es trivialmente verdadera en todo `ModeloPlaus` con mundo sin examen.
  - Retirar `F3-MIX` como testigo de "(a)", o añadir una prueba que exija que la sorpresa no sea tautológica en el modelo testigo (por ejemplo, que exista algún mundo del modelo donde `S` falle).

### H2 — MEDIA: `F3-WS / C10a` debería ser FD

- **Archivo:** `scripts/generar_matriz_principal.py` (fila F3-WS, C10a), con `cita_diseno` vacía.
- **Qué pasa:** Wright y Sudbury (1977, p. 53 del PDF) dicen que "the invalid d(iv) is indeed the crux". `d(iv)` es la retención, y `C10a` impone justo `Ret_global`.
- **Por qué importa:** según la rúbrica, un precio declarado por los autores es FD, no F!. El cambio altera la cuenta F!/FD y posiblemente pares.
- **Corrección:** FD, con esa cita.

### H3 — MEDIA: `F2-B / C10a` cita un teorema con `T`, pero Binkley usa `D`

- **Archivo:** fila F2-B, C10a, que cita `Familia3.F3WS_coste_chihara_C10a` (asume `T_global`).
- **Qué pasa:** el sistema de Binkley es KD4 (A1 = `D`, no `T`). La misma fila, en `C6`, sí usa la versión `D + KK`.
- **Corrección:** citar un teorema con `D` (`Nucleo.choque_general_D` + `Ret_global`) o volver a probarlo.

### H4 — MEDIA: `F3-BS / C10a` cuenta dos veces el colapso de `C1`

- **Qué pasa:** el F! se apoya en `F3KB_colapso_RM_doxastico`, que es el mismo fallo de diseño de `C1`.
- **Por qué importa:** la enmienda `d04e67ff` cambió el alcance de `F4-PAL / C10a` precisamente "evitando duplicar el fallo de C5". La vara no es la misma para las dos filas.
- **Corrección:** FA o FD por herencia, con una nota, igual que en F4-PAL.

### H5 — MEDIA: `F3-BS / C3` = PASA con un anuncio que no se cree, frente a FD en filas análogas

- **Qué pasa:**
  - En `m_BS_lineal`, el alumno aprende `K ¬S_B`: el anuncio no sobrevive.
  - Las filas `F1` con anuncio autorrefutado reciben FD en `C3`. La propia nota de la casilla admite que podría ser FD.
  - Además, la fila `F3-BS` se creó en F6b con reglas que `traduccion_operativa` no congeló (la regla M1-Plaus de C3 nombra `m_F3KB_dos_niveles`).
- **Corrección:** una sola regla para C3 ("el anuncio reduce y sobrevive"). Declarar la evaluación de `F3-BS` como posterior al congelamiento.

### H6 — MEDIA: `F2-Q / C3` = F! se apoya en un solo modelo

- **Qué pasa:** `Bateria_F2Q_C3_mF2Q_no_reduce` solo dice que en `m_F2Q`, `R 0` es universal. No es una imposibilidad para la variante: otro modelo de Quine podría reducir.
- **Por qué importa:** la rúbrica pide imposibilidad o contramodelo para la variante. Además, los 7 pares que resisten "quitar una prueba" están todos anclados en `F2-Q`, así que la robustez de "(c)" cuelga de esta casilla.
- **Corrección:** probar que ningún modelo con `¬K_0 E` reduce sin perder el anuncio, o rebajar el veredicto a "condicionado al modelo de Quine".

### H7 — MEDIA: modelos testigo distintos por prueba

- **Qué pasa:** en `F3-MIX`, C9 usa `m_F3KB_derrota` y C1–C5 usan `m_F3KB_dos_niveles`. Los testigos de C9 se cambiaron después de que fallaran los originales. Está declarado (enmienda `d04e67ff`, antes del commit de la matriz), así que no es fraude, pero el perfil de una variante no corresponde a un único agente.
- **Corrección:**
  - Declararlo en `clasificacion.md`.
  - Idealmente, exigir un mismo modelo para C1–C9, o mostrar que `m_F3KB_derrota` también pasa C1–C5.

### H8 — BAJA

- **`F1-HM / C5` = F!:** Halpern y Moses muestran que `I5'` no tiene solución (lo comprobé en pp. 293–294). Es un límite que ellos declaran, así que debería ser FD.
- **`F6-KR / C4` = FD:** K&R nunca rechazan `T` explícitamente. "GL + T ⊢ ⊥" es un hecho de la lógica de probabilidad, no un precio declarado. La nota lo admite; FA es defendible.
- **`F4-TOP / C6–C7` = F!:** KR 2022 dicen que `⊙⊤` es vacío en espacios finitos dispersos, así que sería FD. Además, `C1` pasa con espacios no dispersos y `C6/C7` usan espacios finitos: hay dos modelos.
- **`F7-RAM / C4` = FD:** en el modelo finito de 3 días de Ramezanian vale el tercero excluido (`F7RAM_no_bivalencia...` muestra `p3 ∨ ¬p3`). El FD descansa en la clase general (el árbol infinito). Es defendible si se declara.

### H9 — BAJA: precisión del texto

- **`clasificacion.md` §1: "como ya había hecho Breitner 2016 para N = 2" (con solo `R1`).** El outline de Breitner muestra que la prueba trabaja dentro de la teoría HF de Paulson (Gödel I), no en un sistema HBL abstracto. Que use solo `R1` no se ve en el outline (demostraciones ocultas). Conviene suavizar la frase o citar los lemas 8–13.
- **§3.2 cita Marcoci "cap. 3, p. 42 n. 5; cap. 4, p. 51".** La frase "surprise cannot be a (S5) knowledge-based phenomenon…" está en la p. 51 impresa (p. 52 del PDF) y **coincide**. La nota de la p. 42 no la verifiqué.
- **La regla de precisión (KK en el choque general, T en `N = 1`) se cumple** en §1 y §2.4. La conclusión en lenguaje llano (§5.1) dice "si lo sé, sé que lo sé", que es KK. Bien.
- **Las variantes "+" y `F3-MIX` están marcadas como reconstrucciones propias** ("construcción híbrida propia que no encontramos en la literatura revisada"). Bien.

---

## 5. Juicio a ciegas frente a la matriz

| Casilla | Yo (a ciegas) | Matriz | Explicación |
|---|---|---|---|
| F1-HM / C5 | FD | F! | Discrepancia. Sostengo FD (H8): H&M declaran que `I5'` no tiene solución. |
| F2-Q / C3 | F! | F! | Coincide, pero el respaldo es débil (H6). |
| F2-B / C8 | F! | F! | Coincide. |
| F2-C / C7 | P | F! | Discrepancia. Al leer `Bateria_F2C_C7_baraja_imposible`, sin mundo sin examen y con `a` reflexiva, `¬Ka AnuncioChow`. Como C1–C5 usan `m_chow_fuerte`, que necesita `Ka AnuncioChow`, **acepto el F! de la matriz**: mi juicio a ciegas estaba mal. |
| F3-WS / C10a | FD | F! | Discrepancia. Sostengo FD (H2), con la cita de W&S. |
| F3-MIX / C4 | P | P | Coincide (por la regla congelada l. 71). |
| F3-MIX / C9 | P | P | Coincide, pero con otro modelo testigo (H7). |
| F3-BS / C3 | FD | P | Discrepancia. Sostengo FD o, al menos, una vara única (H5). |
| F4-TOP / C1 | P | P | Coincide. |
| F5-KK / C6 | F! | F! | Coincide. |
| F6-KR / C3 | P condicionado | P* condicionado | Coincide. |
| F7-RAM / C4 | FD | FD | Coincide. |

Resultado: **8 de 12 coinciden**. De las 4 discrepancias, en 1 me equivoqué yo (F2-C/C7) y en 3 sostengo que la matriz debería cambiar.

---

## 6. Citas comprobadas contra el original

| # | Cita en el trabajo | Fuente abierta | Resultado |
|---|---|---|---|
| 1 | Baltag 2009, slide 47: sorpresa de Gerbrandy con `¬B` ("still not BELIEVE") | `rmi.tsu.ge/tolo5/Abstracts/Surprise.pdf` | **Coincide.** Baltag mide la sorpresa con creencia `B`. |
| 2 | Baltag 2009, slide 48: `K(⋁ i) ⇒ ¬B surprise` (mooreana) | ídem | **Coincide.** |
| 3 | Baltag 2009, slides 60–62 y 65: mejora radical iterada, punto fijo negativo; slide 70: "lesson" | ídem | **Coincide** (apoya `F3BS_punto_fijo_lineal`). |
| 4 | Marcoci 2010, p. 51: "surprise cannot be a (S5) knowledge-based phenomenon…" | ILLC eprints, MoL-2010-18 | **Coincide** (p. 51 impresa = p. 52 del PDF). |
| 5 | Kritchman y Raz, p. 6: S original; "provability ≠ knowledge" | arXiv:1011.4974 | **Coincide.** |
| 6 | Kritchman y Raz, p. 7: S revisado, `Con(T,S) → m ≠ 5`, no se puede continuar | ídem | **Coincide** (lo de la brecha: ver la afirmación 5, NO INDEPENDIENTE). |
| 7 | Kritchman y Raz, p. 4: condiciones HBL (cita de diseño de F6-KR/C4) | ídem | **Coincide** (HBL en p. 4). No dicen nada que rechace `T`, lo que apoya H8. |
| 8 | KR 2022, p. 39: `A = {0} ∪ {1/n} ∪ {1/n(n+1)}` da rango 2, no 3 (errata) | KR 2022, PDF p. 7 = p. 39 impresa | **Coincide.** Como `1/(n(n+1)) → 0`, todos los puntos ≠ 0 son aislados: `d(A) = {0}`, rango 2. El texto argumenta dos etapas. La errata es real. |
| 9 | Halpern y Moses 1986: `I3'` vacuo, `I4'` descarta solo el último día, `I5'` sin solución (pp. 292–294) | cs.cornell.edu (PDF) | **Coincide.** |
| 10 | Chow 1998, p. 8: `(‡)` y `KaKb(‡)` con KD/KI/KE | arXiv:math/9903160v4 | **Coincide.** |
| 11 | Wright y Sudbury 1977: `d(iv)` (retención) es la premisa inválida | fitelson.org (PDF) | **Coincide**, y respalda H2 (debería ser FD). |
| 12 | Breitner 2016: N = 2 con lema diagonal, solo `R1` | AFP `outline.pdf` | **Coincide parcialmente.** Lemas 7–13 de Fitch con `PfP`, pero las demostraciones están ocultas y es la teoría HF de Paulson, no HBL abstracto (H9). |
| 13 | Kripke 2011, pp. 27–40 | — | **No se pudo abrir.** |
| 14 | Binkley 1968, pp. 129–134 | — | **No se pudo abrir** (de pago). |

**Búsqueda independiente de algo como `F3-MIX`:**
- En las fuentes que abrí, ninguna propone recibir el anuncio con `B` y medir la sorpresa con `K`.
- Baltag (slide 47) y Marcoci (p. 51) defienden lo contrario: sorpresa con creencia.
- No pude revisar Baltag y Smets (LORI 2025), que es de pago. Coincido con el texto en que "no encontramos" es lo máximo que se puede afirmar.

---

## 7. Conclusión (`clasificacion.md`)

- **Recálculo propio** (`review/claude_checks/recalculo_pares.py`, definición escrita sin leer el generador):
  - con 16 filas: 12 variantes consistentes, **34 pares** incomparables, **7** que resisten quitar una prueba y **15 de 21** pares de familias;
  - con 15 filas (sin `F3-MIX`): las mismas cifras.
  - **Coinciden** con las del texto.
  - Matiz: 5 de los 34 pares y 2 de los 7 son entre variantes **de la misma familia**. Contando solo familias distintas quedan 29 y 5, todos anclados en `F2-Q`. El texto debería decir qué cuenta.
- **¿Sale "(c)" de los datos?** Para las soluciones publicadas, sí, pero con la fragilidad que el propio texto admite (cae a 2 al usar versiones "+", y sin `C6` hay variantes sin fallos). Además, H2–H6 mueven casillas que alimentan esas cifras. Hay que recalcular tras corregirlas.
- **¿Y la coincidencia (a)+(c) con `F3-MIX`?** No sale de los datos tal como se presenta: el "(a)" descansa en una sorpresa vacua (H1).
- **Frases que dicen más de lo probado:**
  - §5.3, "`F3-MIX` evita todos los fallos de la tabla", sin advertir que su sorpresa no puede fallar.
  - §3.1(3), "rescate formal coherente", por lo mismo.
  - §1, la frase sobre Breitner (H9).

---

## 8. Sabotajes (ninguno subido)

| # | Sabotaje | ¿Lo detecta algo? |
|---|---|---|
| A (propio) | `m_F3KB_dos_niveles`: `rank w := 0` (todo igual de plausible) | **Sí:** Lean falla (`simp made no progress`, Familia3 l. 255, 263, 284). |
| B (propio) | Añadir la hipótesis `(hFalso : False)` a `Bateria_F2Q_C3_mF2Q_no_reduce` (teorema citado en una casilla F!; queda vacuo) | **NO.** `reproducir.sh` da rc = 0, 168/168 OK y la matriz es idéntica. Nada vigila que el enunciado de un teorema citado no cambie. |
| C (propio) | En `(F3-BS, C8)`, citar un teorema real pero ajeno (`Nucleo.choque_general_T`) | **Solo por la comparación con HEAD:** el generador lo acepta, y `reproducir.sh` falla únicamente porque el JSON difiere del commit. Si el error estuviera ya comprometido, no se detectaría. |
| S1 (repetido) | Quitar `hKK` de `choque_general_T` | **Sí:** `Unknown identifier hKK`. Lo que dice la guía es cierto. |
| S8 (repetido) | `(F3-BS, C8)`: F! → P | El generador lo acepta (totales 89/24/27/36). `reproducir.sh` falla solo por la comparación con HEAD. Lo que dice la guía es cierto. |

**Propuesta:** guardar en el repo una huella del enunciado (`#check`) de cada teorema citado y compararla en `reproducir.sh`. Eso cerraría el sabotaje B.

---

## 9. Para un lógico humano

1. **H1:** ¿es aceptable una noción de sorpresa que es trivialmente verdadera en el modelo? ¿Cuenta `F3-MIX` como solución?
2. **La brecha `F6-KR`:** ¿premisa implícita de K&R o error suyo?
3. **`F2-Q / C3`:** ¿qué es exactamente la "reducción" en Quine?
4. **La rúbrica FD/F!** en H2, H4, H5 y H8: ¿cuándo cuenta como "declarado"?
5. **Si `C6` (`N = 1`) es exigible** a un problema semanal.

---

## 10. Antes del paper

**Obligatorio:**
- H1: declarar la trivialidad de `S_K` y retirar o requalificar "(a)".
- H2, H3, H4, H5 y H6: corregir o justificar, y luego regenerar la matriz y recalcular 34 / 7 / 15.
- H7: declarar los modelos testigo distintos.
- Aclarar si los pares cuentan variantes de la misma familia.
- Ajustar las frases de §3.1(3) y §5.3.

**Opcional:**
- H8 (casillas discutibles) y H9 (Breitner, Marcoci p. 42).
- Huella de enunciados en `reproducir.sh` (sabotaje B).
- Volver a verificar Kripke 2011 y Binkley 1968 con un PDF.
