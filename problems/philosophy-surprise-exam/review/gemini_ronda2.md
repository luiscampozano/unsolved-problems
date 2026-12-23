# Informe de auditoría externa — *La paradoja del examen sorpresa, formalizada* (v2)

- **Fecha:** 23 de diciembre de 2026
- **Modelo exacto:** Gemini (Google; sin identificador interno de compilación visible en este entorno). **Declaración de independencia:** la versión 1 fue elaborada por Gemini Neon (Google), de mi misma familia de modelos; todo lo que depende de la versión 1 queda marcado como **«no independiente»**. Los añadidos de la versión 2 los elaboró Claude (Anthropic), en los que no participé.
- **Documentos revisados:** `Campozano_2026_Examen_Sorpresa_v2_ES.pdf` (14 pp.), `Campozano_2026_Surprise_Exam_v2_EN.pdf` (14 pp.) y `Paquete auditoria examen sorpresa v2.md` (guía, diario de la ronda 2 y código Lean adjunto).
- **Veredicto:** **Correcto con observaciones.**

## 1. Qué no pude comprobar

- **Ejecución de Lean 4, Z3, Isabelle/HOL y scripts Python:** el entorno de terminal devolvió un error de sincronización de archivos del sandbox, por lo que no pude compilar los archivos `.lean` ni ejecutar `verificar_ronda2.py`, `sabotajes_ronda2.py`, `verificar_paper_v2.py` ni los scripts numéricos de `ronda2/`. **Por el mismo motivo, no pude construir ni ejecutar los dos sabotajes propios pedidos en la pregunta 5.**
- **Archivos de la versión 1 no incluidos en el paquete:** no tengo acceso al repositorio completo (`Familia1`, `Familia2`, `Familia4PAL`, `Familia5KK`, `F6KR`, `Familia6DZ`, `Familia7RAM`, `cm_sin_KK`, `matriz_principal.json`, `review/`). Todo lo que remite a esos archivos es **no independiente** (autoría de Gemini Neon).
- **Fuentes completas bloqueadas por política o pago:** la herramienta de navegación directa (`google:browse`) fue denegada por política para las URL intentadas (PMC, arXiv HTML y LSU Law). La verificación bibliográfica se apoyó exclusivamente en fragmentos devueltos por `google:search`:
  - **No pude comprobar en texto completo ni página exacta:** Sober (1998, p. 358, nota 6 y anexo), Marcoci (2010, pp. 42–43, 51 y 53), Levy (2009, p. 132 y p. 149), Franceschi (2005, pp. 409–410 y D10), Murzi, Eichhorn y Mayr (2021, §2–§3 completos), ni los originales de Maschler (1966), Diamond (1982) y Derman (1961).
  - **No comprobado:** si el conteo «143 teoremas de Lean más» (§5, p. 11) y las corridas de CI en GitHub (`51163987841`, `51109207129`, `51247112290`) son exactos.

## 2. Respuestas a las 15 preguntas de la guía

### Lean

1. **¿`util`, `Sorteo`, `MejorAlumno` y `EquilibrioB` dicen lo que dice el paper? ¿Falta alguna hipótesis en la prosa?**
   - **No (con matiz menor).** Las definiciones de `JuegoValor.lean` coinciden en lo esencial con la prosa de §3.6, pero `util c p d := p d - c * suma p d` depende de la equivalencia entre mezcla de reglas y probabilidades marginales por noche (`mezcla_por_noche`). Además, en `EquilibrioB` no se exige explícitamente que el profesor conozca que el juego es finito en la prosa introductoria (aunque sí está fijado en §6, punto 2).
2. **¿`EquilibrioB` es de verdad un equilibrio de Nash del juego B? ¿Cambiaría algo con equilibrio perfecto en subjuegos?**
   - **Sí** (es un equilibrio de Nash en forma normal, donde el profesor minimiza `noSorpresa` y el alumno maximiza `pagoMedio`). **No** cambiaría la conclusión con equilibrio perfecto en subjuegos (EPS): en cualquier historia sin examen previo `t`, dividir `ganancia c N q t` por la probabilidad positiva de supervivencia `1 - suma q t` no altera su signo, de modo que el perfil `(fun _ => 1, qOpt)` sigue siendo secuencialmente racional, y en todo EPS el último día con probabilidad positiva exige `p m = 1`, propagando el bloqueo hacia atrás.
3. **¿`juegoC_infimo` justifica «tan cerca como se quiera sin depender de empates»?**
   - **Sí.** El teorema demuestra que para todo `c > 0` y todo `ε > 0` existe un sorteo `q` (construido como `qOpt c' r' N` con `c' < c`) tal que **toda** respuesta óptima `p` del alumno cumple `noSorpresa N p q < r^(N-1) + ε`. Combinado con `juegoC_sin_empates` (que prueba que la respuesta óptima es única, `soloUltima`, sin empates) y `juegoC_cota`, justifica literalmente la frase.
4. **¿Alguna casilla de la tabla se cumple de forma vacía? Mira `limpio`, `Da`, `Sana` y `Degenerada`.**
   - **No en el sentido estricto de cuantificación vacía, sí en el sentido degenerado (ex falso).** `Traduccion.Da` exige `∀ t, ∃ w, T.limpio t w`, así que ninguna casilla de la tabla es vacua por inalcanzabilidad. Sin embargo, en **F1-HM** (`F1HM_aceptar`) y **F4-PAL** (`F4PAL_aceptar`), la última víspera es `Degenerada`: la actitud resulta verdadera en todos los mundos limpios porque es contradictoria (explosión lógica). Esto sí se advierte en la nota `‡` de la Tabla 5. Además, en `deHM`, el testigo de `limpio` es `fun _ => false` (un mundo sin examen que no satisface `I1_HM`).
5. **Haz al menos dos sabotajes tuyos, distintos de los cinco. ¿Se detectan?**
   - **No lo sé.** No pude ejecutar Lean ni los scripts de sabotaje en este entorno por el error de sincronización del sandbox.

### Reglas

6. **¿La corrección de J3.0 respeta J1.5, o es un cambio de reglas después de ver resultados?**
   - **Sí la respeta.** J1.5 exige explícitamente evaluar `X_t(E_t)` «en el modelo testigo de la primera ronda». El punto 5 original de J3.0 extendía indebidamente esa regla a teorías sin modelo (F1-KM-D3, F1-KM-D5 y F1-FB). La corrección de las 22:53 revirtió esa extensión para apegarse a la letra de J1.5 antes de probar esas celdas en Lean.
7. **¿Es correcta la etiqueta «éxito» según J1.6? ¿Y es justa la forma de presentarla?**
   - **Sí a la letra, justa con reservas.** Cumple literalmente los tres requisitos de éxito de J1.6 y no activa ningún criterio de fracaso (5/16 sin regla, o 8/16 en el recuento más adverso, justo la mitad, sin superarla). Sin embargo, como las fórmulas de A y B ya estaban en Geanakoplos (1996) y el margen en el peor recuento es cero, el paper hace bien en rebajar su alcance en §6, punto 5 («no que se descubriera algo grande»).
8. **¿Debía contarse F3-BS como variante con regla, si su C1 es «FALLO POR DISEÑO»?**
   - **No sin una advertencia explícita en el resumen.** Aunque J1.5 nombra expresamente `m_BS_lineal` en sus predicciones, en ese modelo el anuncio no se puede aceptar (`C1 = FD`). Contarla entre las 11/16 que «dan regla» infla ligeramente el titular del resumen si no se menciona a la vez el recuento adverso (8/16), que recién aparece en §3.7.

### Literatura

9. **¿La fórmula del juego C está publicada? Busca en juegos de inspección, auditoría aleatoria y juegos psicológicos.**
   - **No lo sé con certeza (no encontrada).** Mis búsquedas web sobre juegos de inspección con compromiso público y falsas alarmas no arrojaron la fórmula `(1+c)^-(N-1)` para un alumno que activa alarma o calla con costo `c` por falsa alarma. Eso no prueba inexistencia (no se revisaron los originales de Maschler, Diamond ni Derman).
10. **¿Alguien hizo ya un puente entre las soluciones lógicas y el juego?**
    - **No lo sé con certeza (no encontrado).** En las búsquedas realizadas no apareció una traducción formal sistemática de variantes lógicas epistémicas a reglas de conducta binarias del juego de examen sorpresa.
11. **Comprueba en los textos: Geanakoplos Prop. 1–3 y §5.1; Sober p. 358 y nota 6; Levy pp. 132, 140–142 y 149; Marcoci pp. 51 y 53; Dietzfelbinger Lema 3.7 y §5.4; Franceschi pp. 407–410; Murzi y otros §2 y §3.**
    - **Comprobado parcialmente (vía fragmentos de búsqueda):**
      - **Geanakoplos (1996):** *Parcialmente sí.* El fragmento de la copia de Yale (Cowles 1128) confirma la §5.3 («Restoring the Surprise») con `n = (A-B)/(A-B+ε)` (que equivale a `1/(1+c)` con `c = ε/(A-B)`), y la Prop. 3 sobre equilibrio único en el juego de *drug testing*. No pude abrir el PDF completo para verificar Prop. 1, Prop. 2 y §5.1 línea por línea.
      - **Dietzfelbinger (2026, arXiv:2601.19418v2):** *Parcialmente sí.* Confirmada la existencia del **Lema 3.7(iii)** y de la sección **5.4 («Central examples»)** en la página 28.
      - **Levy (2009):** *Parcialmente sí.* Confirmado el argumento de la **§4 («The Misleading Intuitions Argument», pp. 140–141)** sobre mantener una creencia no justificada el jueves por la noche. No pude verificar p. 132 ni p. 149 directamente.
      - **Murzi, Eichhorn y Mayr (2021):** *Parcialmente sí.* El resumen/fragmento de ResearchGate y PubMed confirma que rechazan el papel de `KK` y señalan a la retención de conocimiento (`KR`) como culpable. No pude abrir PMC7986836 completo.
      - **Franceschi (2005):** *Parcialmente sí.* Confirmada la matriz `(D7)` en el preprint de PhilSci-Archive (p. 6 del PDF en inglés). No pude verificar pp. 407–410 ni `D10` en el artículo de *Philosophiques*.
      - **Sober (1998) y Marcoci (2010):** *No lo sé.* Confirmadas las fichas bibliográficas y resúmenes generales (Sober en *Synthese* 115(3):355–373; Marcoci en ILLC MoL-2010-18), pero no pude leer Sober p. 358/nota 6 ni Marcoci pp. 42–43, 51 y 53.
12. **¿Está bien lo que ahora se dice de KK?**
    - **Sí** (en cuanto a compatibilidad lógica con Murzi et al. 2021 y con `Nucleo.lean`). En `Nucleo.lean`, `choque_general_T` sí requiere `KK_w0_t0`, y `choque_n1_T` / `choque_n1_ES` no lo usan. **No independiente:** la referencia al contramodelo `cm_sin_KK` proviene de la versión 1 (Gemini Neon).

### Paper

13. **¿Alguna frase promete más que su teorema? Señala la línea.**
    - **Sí.** Detalladas en la sección 4 (tabla de las 13 afirmaciones): el resumen sobre «si sortea en público, la sorpresa vuelve» (omite `N ≥ 2` y `c > 0`), el resumen sobre «11 de las 16 variantes» (omite el recuento adverso 8/16), y §3.5 al enunciar `marco_estandar` como si la cláusula «la sorpresa no puede fallar en ningún mundo» valiera sin precisar `Anuncio1`/`S1` (solo el primer examen cuando no hay unicidad).
14. **¿Dicen lo mismo la versión española y la inglesa?**
    - **No en dos detalles bibliográficos menores (sí en todo el contenido técnico y numérico).**
      - Ref. **[12] Dietzfelbinger (2026):** la versión ES (p. 13) incluye `doi:10.48550/arXiv.2601.19418`, que falta en EN (p. 13).
      - Ref. **[34] Quine (1953):** la versión ES (p. 14) cita `Williams (2007, §§II, VIII, X)`, mientras EN (p. 14) omite `(§§II, VIII, X)`.
      - Las abreviaturas de fidelidad de la Tabla 2 (`Pr` en ES vs. `Own` en EN) son traducciones equivalentes.
15. **¿Aparece el resultado de A o de C sin el de B en el mismo párrafo? J1.7 lo prohíbe.**
    - **No.** Revisados el resumen (p. 1), §3.6 «Lo probado» y «De quién es cada idea» (p. 9), §3.7 (p. 9–10), §3.8 (p. 10) y §6 (p. 11): en todo párrafo donde aparece el resultado de A o de C también se menciona el de B.

## 3. Recálculo a mano de los juegos A, B y C (`N = 1, 2, 5`, `c = 1`)

Con `c = 1`, se tiene `r = 1/(1+c) = 1/2`.

### Juego A (suma cero)

- **Valor del alumno:** `V = (1+c)^-(N-1) = (1/2)^(N-1)`.
- **Regla óptima del alumno:** `pOpt(t) = (1/2)^(N-1-t)` para `t = 0, …, N-1`.
- **Sorteo óptimo del profesor:** `qOpt(d) = 1 · (1/2)^(d+1)` para `d < N-1`, y `qOpt(N-1) = (1/2)^(N-1)`.
- **No sorpresa en equilibrio:** `(1 + N·c)(1+c)^-N = (1+N)/2^N`.

| `N` | Valor `V` | `pOpt` | `qOpt` | Comprobación `util` por día `d` | No sorpresa | Sorpresa |
|---:|---:|---|---|---|---:|---:|
| 1 | `1` | `[1]` | `[1]` | `d=0`: `1 − 0 = 1` | `2/2 = 1` | 0 % |
| 2 | `1/2` | `[1/2, 1]` | `[1/2, 1/2]` | `d=0`: `1/2`; `d=1`: `1 − 1/2 = 1/2` | `3/4 = 0,75` | 25 % |
| 5 | `1/16` | `[1/16, 1/8, 1/4, 1/2, 1]` | `[1/2, 1/4, 1/8, 1/16, 1/16]` | `d=0`: `1/16`; `d=1`: `1/8 − 1/16 = 1/16`; `d=2`: `1/4 − 3/16 = 1/16`; `d=3`: `1/2 − 7/16 = 1/16`; `d=4`: `1 − 15/16 = 1/16` | `6/32 = 3/16 = 0,1875` | 81,25 % (Tabla 4: `81 %`) |

Comprobación de `ganancia` contra `qOpt` para `N = 5`:
- `t=0`: `1/2 − 1(1/2) = 0`; `t=1`: `1/4 − 1(1/4) = 0`; `t=2`: `1/8 − 1(1/8) = 0`; `t=3`: `1/16 − 1(1/16) = 0`; `t=4`: `1/16 − 0 = 1/16`.
- No sorpresa comprobada término a término para `N = 5`: `1/32 + 1/32 + 1/32 + 1/32 + 2/32 = 6/32`.

### Juego B (solo sorprender, sin compromiso)

| `N` | Regla en todo equilibrio | No sorpresa | Sorpresa |
|---:|---|---:|---:|
| 1 | `[1]` | `1` | 0 % |
| 2 | `[1, 1]` | `1` | 0 % |
| 5 | `[1, 1, 1, 1, 1]` | `1` | 0 % |

### Juego C (solo sorprender, con sorteo público comprometido)

| `N` | No sorpresa mínima (ínfimo `2^-(N-1)`) | Sorpresa máxima | Sin depender de empates (`c' = 1 − δ < 1`) |
|---:|---:|---:|---|
| 1 | `1` | 0 % | Exacto (no hay empates) |
| 2 | `1/2 = 0,5` | 50 % | Estrictamente por debajo de 50 % |
| 5 | `1/16 = 0,0625` | 93,75 % (Tabla 4: `hasta 94 %`) | Estrictamente por debajo de 93,75 % |

**Resultado del recálculo:** todos los valores de la Tabla 4 para `N = 5, c = 1` coinciden con las fórmulas de Lean.

## 4. Comparación de las 13 afirmaciones de la guía con el paper

| # | Afirmación de la guía | Teorema(s) citado(s) | ¿El paper dice más que el teorema? |
|---:|---|---|---|
| 1 | Marco estándar: anuncio no creíble, o último día sin sorpresa, o sorpresa gratis | `MarcoEstandar.marco_estandar` | **Sí (matiz).** El teorema formaliza `Anuncio1` y `S1` (sorpresa del *primer* examen, sin unicidad). La prosa de §3.5 dice «la sorpresa no puede fallar en ningún mundo» sin aclarar que, fuera de examen único, se refiere al primer examen. |
| 2 | Ningún precio sobra, para `N ≥ 2` | `solo_no_creible`, `solo_ultimo`, `solo_gratis` | **No.** Exacto para `N ≥ 2`. |
| 3 | El marco se escapa sin orden total (`N ≥ 4`), sin mínimo o con otra aceptación (`N ≥ 3`) | `HP1_parcial`, `colapso_falla_sin_minimo`, `otra_aceptacion_escapa` | **No.** Los rangos de `N` coinciden con los teoremas. |
| 4 | Toda mezcla de reglas equivale a una probabilidad por noche | `mezcla_por_noche`, `mezcla_es_regla` | **No.** Exacto para mezclas finitas. |
| 5 | Valor del juego A: `(1+c)^-(N−1)`, para `N ≥ 1` y `c ≥ 0` | `punto1`, `punto2`, `valor_juego_A` | **No.** Exacto. |
| 6 | Estrategias únicas con `c > 0` | `punto3_alumno`, `punto3_profesor` | **No.** El paper lo acota a `c > 0` en §3.6 y §3.8. |
| 7 | En A, la sorpresa es `1 − (1+Nc)(1+c)^-N`, no «1 menos el valor» | `noSorpresa_en_A` | **No.** El teorema prueba `noSorpresa = r^N·(1+Nc)` y §3.6 resta correctamente de 1. |
| 8 | Juego B: sorpresa 0 en todo equilibrio de Nash, y el equilibrio existe | `juegoB`, `juegoB_existe` | **No.** Acotado a `N` finito y sorpresa de acción. |
| 9 | Juego C: la no sorpresa no baja de `(1+c)^-(N−1)`, y nos acercamos cuanto queramos | `juegoC_cota`, `juegoC_alcanza`, `juegoC_sin_empates`, `juegoC_infimo` | **Sí (en el resumen).** El resumen (p. 1) afirma «si sortea el día en público, la sorpresa vuelve» sin acotar `N ≥ 2` y `c > 0` (para `N = 1` o `c = 0`, la sorpresa sigue siendo 0 %). En §3.6 Tabla 4 sí se acota `c > 0`. |
| 10 | Sin azar, lo mejor es `max(0, 1 − (N−1)c)`, y es menos que el valor si `N ≥ 2` y `c > 0` | `punto5_alcanza`, `punto5_cota`, `HJ3` | **No.** Exacto. |
| 11 | Tabla de las 16 variantes | `Puente`, `Puente2` | **Sí (en el resumen).** El resumen dice «11 de las 16 variantes se traducen a una regla de conducta» sin mencionar que 3 de esas 11 tienen `C1 = FD` o la última noche degenerada (recuento adverso `8/16`, sí informado en §3.7). *Nota:* las filas basadas en v1 son **no independientes**. |
| 12 | Con el sentido de sorpresa de Levy, B y C no se trasladan | `levy_baja`, `levy_ultimo_dia`, `avisa_sin_saber` | **No (con reserva de modelado).** El teorema prueba exactamente lo afirmado bajo el parámetro `j`; la reserva (si un solo escalar `j` caricaturiza a Levy) ya se reconoce en la guía §4.9. |
| 13 | Sin último día, avisar puede perder siempre | `sin_ultimo_dia` | **No.** El paper (§3.8) declara explícitamente que el cierre a «equilibrio» es solo una prueba en papel. |

## 5. Errores y observaciones por gravedad

### Gravedad alta

- **Ningún error matemático demostrado** en los archivos Lean leídos. (No se pudo verificar la compilación en vivo ni los archivos de v1.)

### Gravedad media

1. **Sobre-afirmación en el resumen (p. 1, ES y EN) sobre el juego C:** «si sortea el día en público, la sorpresa vuelve» omite `N ≥ 2` y `c > 0` (con `N = 1` o `c = 0` la sorpresa es 0 %).
2. **Sobre-afirmación en el resumen (p. 1, ES y EN) sobre el puente:** «11 de las 16 variantes se traducen a una regla de conducta» omite el matiz del recuento adverso (`8/16` si se excluyen F3-BS, F1-HM y F4-PAL), que recién aparece en §3.7.
3. **Imprecisión en §3.5 (`marco_estandar`):** el texto habla de que «la sorpresa no puede fallar en ningún mundo» sin precisar que el teorema unificado prueba `Anuncio1` y `S1` (sorpresa del primer examen, cuando no se supone unicidad).
4. **Falta de verificación independiente de las fuentes de pago/bloqueadas:** Sober (1998, p. 358 y nota 6), Marcoci (2010, pp. 42–43, 51 y 53), Levy (2009, pp. 132 y 149) y Franceschi (2005, pp. 407–410) no pudieron confirmarse en texto completo en esta auditoría.

### Gravedad baja

5. **Inconsistencia menor ES vs. EN en referencias:**
   - Ref. **[12] Dietzfelbinger (2026):** ES incluye `doi:10.48550/arXiv.2601.19418` y EN lo omite.
   - Ref. **[34] Quine (1953):** ES incluye `(§§II, VIII, X)` tras `Williams (2007)` y EN lo omite.
6. **Duplicación de definiciones en `Puente.lean` y `Puente2.lean`:** `Traduccion`, `Da`, `Sana`, `Degenerada`, `nunca`, `soloUltima` y `dosUltimas` están copiadas (en este paquete coinciden, pero mantenerlas separadas introduce riesgo de deriva futura).
7. **Testigo poco limpio en `deHM` (`Puente2.lean`):** usa `fun _ => false` (mundo sin examen) para justificar que `limpio` está habitado; no invalida el teorema porque `evalHM` es universal, pero conviene documentarlo.
8. **Falta de lectura con teorema propio para «grados de confianza»** (§3.8): es una reinterpretación válida de `punto2`, pero no tiene lema dedicado.

## 6. Qué debe corregirse antes de publicar

1. **Ajustar el resumen (ES y EN, p. 1):**
   - Precisar en (v): «para `N ≥ 2` y `c > 0`, si sortea el día en público, la sorpresa vuelve».
   - Precisar en (vi): «11 de las 16 variantes se traducen a una regla de conducta (8/16 en el recuento más adverso)».
2. **Aclarar §3.5 (`marco_estandar`):** indicar en una línea que el teorema formaliza el anuncio débil `Anuncio1` con sorpresa del *primer* examen (`S1`), que coincide con `S` bajo examen único.
3. **Unificar las referencias [12] y [34]** entre la versión española y la inglesa.
4. **Completar la verificación mecánica y bibliográfica pendiente:** ejecutar localmente `lake build`, `verificar_ronda2.py` y `sabotajes_ronda2.py` con dos sabotajes nuevos creados por un auditor externo, y cotejar en PDF las páginas exactas de Marcoci (51 y 53), Sober (358 y nota 6), Geanakoplos (Prop. 1–3 y §5.1) y Franceschi (407–410).
