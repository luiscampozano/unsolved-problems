# F7: réplica en Isabelle/HOL de 12 resultados del examen sorpresa

- **Fecha:** 2026-12-22. **Rama:** `claude-code/examen-sorpresa-f7`, creada desde `antigravity/examen-sorpresa` (`92566d96`).
- **Hecha por:** una sesión de Claude (Claude Code).
- **Teorías:** `isabelle/` (`Nucleo`, `Semana`, `Plausibilidad`, `PAL`, `Demostrabilidad`, `Busqueda_Nitpick`, `Resumen`).
- **Verificación:** corrida de GitHub Actions `51109207129` (commit `02161f12`, Isabelle2026), con los trabajos Isabelle, Lean y Z3 en verde.

## Resultado

- **Los 12 resultados se replican.** Los enunciados de Isabelle coinciden con los de Lean, salvo las diferencias de formulación de la tabla.
- **Dos frases cortas del encargo omiten una premisa que Lean sí tiene.** Sin ella son falsas:
  1. **Pieza 1:** "anuncio sabido + T + Obs + Ret es contradictorio" necesita además **KK** en el mundo real y en `t = 0`. Sin KK es falso para todo `N ≥ 2`, incluso con T y D globales (`C1_sin_KK_no_hay_choque`; Nitpick `NP1` halla uno de 3 mundos).
  2. **Pieza 11:** "saber que habrá examen impide la sorpresa" necesita **T**. Sin T es falso (Nitpick `NP8`, 1 mundo).

  No es un error de Lean: `choque_general_T` incluye `hKK` y `Abogado_intercambio_N1_KE_impide_S` incluye `hT`. Es un aviso para el paper: las dos premisas deben aparecer en el texto. No se ha cambiado nada fuera de esta entrega.

## Independencia: qué comprueba esta réplica y qué no

- **Las piezas 4, 6, 8, 9 y 11 las propuso una sesión de Claude.** En ellas esta réplica, hecha también por Claude, comprueba la lógica, pero **no es una auditoría independiente de la idea**. Sigue haciendo falta revisión humana, sobre todo de `F6-KR` (pieza 8).
- **No se leyeron las pruebas de Lean.** Los enunciados se extrajeron con un script que corta cada teorema antes de su prueba. Sí se leyeron las definiciones, incluidas las de los modelos, los enunciados, los comentarios del diario y el tablero. Algunos de esos comentarios resumen qué reglas usa cada resultado.
- **Los modelos de las piezas 4, 5 y 9 son los de Lean**, porque el encargo pide replicar esos modelos. El de la pieza 8 es el mismo, salvo el nombre de una letra.
- **`C1_sin_KK` no es un hallazgo nuevo:** Lean ya tiene `cm_sin_KK` y su definición se vio antes. Nitpick encontró un modelo por su cuenta.
- **Las pruebas son propias:** piezas 1, 2, 10 y 12 por el último día posible (un máximo), en vez de una inducción hacia atrás escrita a mano; piezas 6 y 7 por un teorema de completitud para tautologías, demostrado aquí.

## Tabla

Los nombres de Lean van sin el prefijo `SurpriseExam.`.

| N.º | Enunciado | Teorema de Isabelle | Teorema de Lean | ¿Coincide? | Diferencias de formulación |
|---|---|---|---|---|---|
| 1 | Anuncio sabido + T + Obs + Ret **+ KK** es contradictorio, `N ≥ 1` | `P1_choque_general_T` | `Nucleo.choque_general_T` | **Sí**. La frase corta del encargo (sin KK), **no** | (a). T y KK solo en `w0`, `t = 0`, igual que en Lean |
| 2 | Lo mismo sin T, con D y KK | `P2_choque_general_D` | `Nucleo.choque_general_D` | **Sí** | (a) |
| 3 | `N = 1`: choque con T; con E y S; con D y KK (sin Obs ni Ret) | `P3_choque_n1_T`, `P3_choque_n1_ES`, `P3_choque_n1_D_KK` | `Nucleo.choque_n1_T`, `choque_n1_ES`, `choque_n1_D_KK` | **Sí** (3 de 3) | (a) |
| 4 `[Claude]` | `m_semana N` es modelo del anuncio sabido con T, D, KK, Obs y A5c, sin Ret, `N ≥ 2` | `P4_semana_modelo` | `Familia2.F2BC_semana_modelo`, `Familia3.F3WS_modelo_semana` | **Sí** | (a). Se unen los dos teoremas de Lean. `¬Ret_ant` se enuncia en forma global; la versión local en `w0 = 0` no se enuncia aparte |
| 5 | `m_F2Q N`: en S5 con Obs y Ret el anuncio es verdadero cualquier día `d < N`, y no se sabe | `P5_F2Q_modelo` | `Familia2.F2Q_modelo_S5` | **Sí** | (a) |
| 6 `[Claude]` | H1b: `⊢ ¬S` con solo R1 y la diagonal, `N ≥ 1` | `P6_H1b` | `Familia1.F1FB_H1b_minimo` | **Sí** | (b). Isabelle pide `N ≥ 1`; Lean lo enuncia para todo `N`, incluido 0 |
| 7 | D5 + T + R1 deriva `⊥` | `P7_D5_T_R1` | `Bateria.Bateria_F1KM_D5_C4_inconsistente` | **Sí** | (b) |
| 8 `[Claude]` | F6-KR: valen la diagonal, S y `Con(T,S)`, y aun así `m = N`; además GL no demuestra `S → Con → m ≠ N`; `N ≥ 2` | `P8_F6KR_contramodelo` | `F6KR.F6KR_contramodelo_sin_hipotesis_extra` | **Sí** | (b). El anuncio es la letra `N` (Lean: `N + 10`). Los dos mundos son `False → True` (Lean: `0 → 1`) |
| 9 `[Claude]` | F3-MIX: anuncio creído (B) y sorpresa medida con K, consistente para `N ≥ 1`; la víspera del último día ya se cree el examen | `P9_F3MIX_modelo`, `P9_F3MIX_vispera` | `Familia3.F3KB_modelo_dos_niveles`, `Abogado.Abogado_F3KBplus_exploratorio_cree_ultimo` | **Sí en el modelo**. "Pasa" las 10 pruebas de la batería: **no replicado** (ver Alcance) | (a) |
| 10 | F3-BS: con la sorpresa medida con B, el anuncio no puede creerse en ningún modelo de plausibilidad | `P10_F3BS_colapso` | `Familia3.F3KB_colapso_RM_doxastico` | **Sí** | (a). Isabelle no exige `N ≥ 1`. El punto fijo lineal y los colapsos C8 y C9 de `FidelidadF6b` no se replicaron |
| 11 `[Claude]` | `N = 1`, **con T**: saber que habrá examen da `K E` y `¬S` | `P11_intercambio_n1` | `Abogado.Abogado_intercambio_N1_KE_impide_S` | **Sí**. La frase corta del encargo (sin T), **no** | (a) |
| 12 | PAL: ningún conjunto no vacío de días es un anuncio persistente, para todo `N` | `P12_PAL_no_persistente`, `P12_PAL_forma_Lean` | `Abogado.Abogado_F4PALplus_imposible_Ndias` | **Sí** | Días como naturales menores que `N` y `A` como conjunto; la segunda versión usa la forma literal de Lean |

**(a) Días y mundos.** Lean usa `Fin N` para los días y un tipo para los mundos. Isabelle usa naturales `d < N` y un conjunto explícito de mundos `W`, con `w0 ∈ W`. Todas las condiciones se limitan a `d < N` y a `W`.

**(b) Cálculo sintáctico.** Es la misma deducción natural con reglas activables, con tres cambios: las hipótesis son un conjunto (Lean: una lista), hay un solo operador `Pr` (Lean: una familia de índices, aquí con uno solo) y se omiten las reglas S2 y S3, que ninguna de las tres piezas usa.

La correspondencia entre los enunciados de los dos sistemas se comprobó leyéndolos. No hay una traducción demostrada por máquina.

## Controles propios

| Teorema | Qué asegura |
|---|---|
| `C1_sin_KK_no_hay_choque` | Sin KK la pieza 1 es falsa para todo `N ≥ 2` |
| `C6_H1b_no_trivial` | La diagonal con R1 no demuestra `⊥` para algún S: la pieza 6 no es trivial |
| `C7_D5_sin_T_consistente` | D5 es consistente en todo GL sin T: en la pieza 7, T es necesaria |

## Nitpick

La salida literal está en `isabelle/nitpick_salida.txt`. Las búsquedas usan versiones desplegadas a mano para `N = 1`, `N = 2` o `N = 3`, con hasta 4 mundos (en `NP12`, 3 días). Por eso los "sin contramodelo" son controles acotados; el caso general lo dan los teoremas.

| Búsqueda | Pieza | Resultado |
|---|---|---|
| `NP1` sin KK | 1 | Contramodelo, 3 mundos |
| `NP2` con todas las premisas | 1 | Sin contramodelo |
| `NP3` sin Ret | 4 | Contramodelo, 2 mundos |
| `NP4` sin Obs | 1 | Contramodelo, 2 mundos |
| `NP5` sin T ni D | 2 | Contramodelo, 3 mundos |
| `NP6` anuncio verdadero en S5 sin exigir que se sepa | 5 | Modelo, 2 mundos |
| `NP7` `N = 1` con D y sin KK | 3 | Contramodelo, 2 mundos |
| `NP8` `N = 1` sin T | 11 | Contramodelo, 1 mundo |
| `NP9` F6-KR con `Con` verdadera | 8 | Contramodelo con `m = N`, 3 mundos |
| `NP10` F3-MIX | 9 | Modelo, 2 mundos |
| `NP11` F3-BS, `N = 2` y dos niveles de plausibilidad | 10 | Sin contramodelo |
| `NP12` PAL, `N = 3` | 12 | Sin contramodelo |

## Limpieza

- No hay `sorry` ni `axiomatization`. Los 19 teoremas finales (16 de las piezas y 3 controles) no dependen de ningún oráculo, comprobado en `Resumen.thy`; la salida está en `isabelle/resumen_salida.txt`.
- `oops` aparece solo en `Busqueda_Nitpick.thy`, en 9 frases falsas a propósito que Nitpick refuta. Ninguna es un resultado.

## Alcance y pendientes

- **Pieza 9:** se replicó el modelo y sus propiedades, no las pruebas `C1`–`C10a` de la matriz una por una. El `10/10` de F3-MIX sigue apoyado solo en Lean.
- **Fidelidad a los textos:** no se auditó si las definiciones representan bien a los autores citados.
- **Corridas anteriores:** cinco corridas de esta rama fallaron, una pasó (bloque 1 corregido, `51102089062`) y GitHub canceló dos propias que estaban en cola al llegar commits más nuevos. Cuatro fallos fueron por pasos automáticos de prueba que no terminaban o no cerraban. En el quinto (`51108763890`) la sesión compiló, pero `build_log` no mostró mensajes; tras quitar de `ROOT` una opción redundante y repetir, sí aparecieron. No se investigó la causa. Ningún enunciado se cambió para lograr el verde.
- **No se tocó** `main`, `README.md`, `lean/`, las matrices, el diario, el flujo de Actions ni la rama de Antigravity. El tablero tampoco, así que su fila F7 sigue como "Pendiente".
