# F3a — Núcleo y enumeración de MUS/MSS en Z3 (`N = 1, 2, 3`)

Archivo **generado automáticamente** por `z3/nucleo_mus.py` (no editar a mano).

- **Versión de Z3:** `5.4.1` (semilla fija `0`).
- **Tiempo total de ejecución:** `13.600 s`.
- **Alcance acotado:** Capa 1 (Kripke, `Cierre ∈ sub`) con `M = 1..5`; Capa 2 (álgebra `P(W)`, `Cierre ∉ sub`) con `M = 2..3`; `H1b` (`Pr` extensional sobre `P(W)`) con `M = 2..3`.
- **`N = 5`:** diferido para después según lo aprobado por Luis (F3b demostrará el caso general `N ≥ 1` en Lean 4).

> **Advertencia de rigor:** todo **`UNSAT`** reportado en este archivo es **`acotado (M ≤ M_max)`**: significa que Z3 no encontró ningún modelo finito dentro del límite de mundos explorado, **no** constituye una prueba general. Cada **`SAT`** sí incluye un testigo finito concreto verificado por un evaluador independiente en Python puro (sin Z3).

## 1. Alcance declarado de cada pieza (Global vs. Local)

| Pieza | Significado | Alcance en Régimen G | Alcance en Régimen L |
|---|---|---|---|
| `E` | Existencia única del examen en `{0, …, N−1}` | Local en `w0` | Local en `w0` |
| `S` | Sorpresa no autorreferencial (`∧_d (E_d → ¬K_d E_d)`) | Local en `w0` | Local en `w0` |
| `K_Anuncio` | Conocimiento inicial del anuncio (`K_0(E ∧ S)`) | Local en `w0` | Local en `w0` |
| `T` | Factividad (`K_t φ → φ`) | Global (`∀w ∈ W`) | Local en `w0` |
| `D` | Consistencia doxástica (`K_t φ → ¬K_t ¬φ`) | Global (`∀w ∈ W`) | Local en `w0` |
| `Cierre` | Operador normal (Capa 1 Kripke) | Global (ley de marco) | Global si está activo (ley de marco) |
| `Obs` | Observación de días pasados sin examen | Global (`∀w ∈ W`) | Local en `w0` |
| `Ret` | Retención simple (`K_r φ → K_t φ`, `r < t`) | Global (`∀w ∈ W`) | Local en `w0` |
| `Ret_ant` | Anticipación Binkley `A5b` (`K_r φ → K_r K_t φ`, `r < t`) | Global en tabla §4 | No aplica |
| `KK` | Introspección positiva (`K_t φ → K_t K_t φ`) | Global (`∀w ∈ W`) | Local en `w0` |

## 2. Controles obligatorios y ejemplo de artefacto acotado

- **Prueba cruzada interna Capa 1 vs. Capa 2 (`Cierre` activo):** `14/14` coincidencias exactas.
- **Control de Luis en `N = 1`:** `{E, S, K_Anuncio, Cierre}` (sin `T`, `D` ni `KK`) es MUS exacto tanto en Régimen G (`True`) como en Régimen L (`True`). También aparecen `{K_Anuncio, T, Cierre}` y `{K_Anuncio, D, Cierre, KK}`.
- **Ejemplo explícito de `UNSAT acotado`:** en `N = 1`, `{E, K_Anuncio, D, Cierre}` da **`UNSAT` acotado para `M ≤ 2`**, pero **`SAT` para `M = 3`** (testigo real verificado en `nucleo_mus.json`: `E_0 = {0, 2}`, `¬E_0 = {1}`, `R_0 = {0 → 2, 1 → 2, 2 → 1}`). Por esto ningún `UNSAT` de Z3 se trata como prueba general.

## 3. MUS y MSS de `H1a` / `H2` (Regímenes G y L)

| Régimen | `N` | Llamadas Z3 | MUS (`UNSAT acotado`) | MSS (`SAT` verificado) |
|---|---|---|---|---|
| G (global) | `1` | `98` | `{Cierre, K_Anuncio, T}`; `{Cierre, D, KK, K_Anuncio}`; `{Cierre, E, K_Anuncio, S}` | `{Cierre, D, E, K_Anuncio, Obs, Ret}` (`kripke`, `M=3`); `{Cierre, D, K_Anuncio, Obs, Ret, S}` (`kripke`, `M=2`); `{Cierre, E, KK, K_Anuncio, Obs, Ret}` (`kripke`, `M=1`); `{Cierre, KK, K_Anuncio, Obs, Ret, S}` (`kripke`, `M=1`); `{Cierre, D, E, KK, Obs, Ret, S, T}` (`kripke`, `M=2`); `{D, E, KK, K_Anuncio, Obs, Ret, S, T}` (`algebra_pw`, `M=2`) |
| G (global) | `2` | `20` | `{Cierre, D, KK, K_Anuncio, Obs, Ret}`; `{Cierre, KK, K_Anuncio, Obs, Ret, T}`; `{Cierre, E, KK, K_Anuncio, Obs, Ret, S}` | `{Cierre, E, KK, K_Anuncio, Obs, Ret}` (`kripke`, `M=1`); `{Cierre, KK, K_Anuncio, Obs, Ret, S}` (`kripke`, `M=1`); `{Cierre, D, E, KK, K_Anuncio, Obs, S, T}` (`kripke`, `M=2`); `{Cierre, D, E, KK, K_Anuncio, Ret, S, T}` (`kripke`, `M=2`); `{Cierre, D, E, KK, Obs, Ret, S, T}` (`kripke`, `M=2`); `{Cierre, D, E, K_Anuncio, Obs, Ret, S, T}` (`kripke`, `M=3`); `{D, E, KK, K_Anuncio, Obs, Ret, S, T}` (`algebra_pw`, `M=2`) |
| G (global) | `3` | `20` | `{Cierre, D, KK, K_Anuncio, Obs, Ret}`; `{Cierre, KK, K_Anuncio, Obs, Ret, T}`; `{Cierre, E, KK, K_Anuncio, Obs, Ret, S}` | `{Cierre, E, KK, K_Anuncio, Obs, Ret}` (`kripke`, `M=1`); `{Cierre, KK, K_Anuncio, Obs, Ret, S}` (`kripke`, `M=1`); `{Cierre, D, E, KK, K_Anuncio, Obs, S, T}` (`kripke`, `M=2`); `{Cierre, D, E, KK, K_Anuncio, Ret, S, T}` (`kripke`, `M=2`); `{Cierre, D, E, KK, Obs, Ret, S, T}` (`kripke`, `M=2`); `{Cierre, D, E, K_Anuncio, Obs, Ret, S, T}` (`kripke`, `M=3`); `{D, E, KK, K_Anuncio, Obs, Ret, S, T}` (`algebra_pw`, `M=2`) |
| L (local `w0`) | `1` | `98` | `{Cierre, K_Anuncio, T}`; `{Cierre, D, KK, K_Anuncio}`; `{Cierre, E, K_Anuncio, S}` | `{Cierre, D, E, K_Anuncio, Obs, Ret}` (`kripke`, `M=3`); `{Cierre, D, K_Anuncio, Obs, Ret, S}` (`kripke`, `M=2`); `{Cierre, E, KK, K_Anuncio, Obs, Ret}` (`kripke`, `M=1`); `{Cierre, KK, K_Anuncio, Obs, Ret, S}` (`kripke`, `M=1`); `{Cierre, D, E, KK, Obs, Ret, S, T}` (`kripke`, `M=2`); `{D, E, KK, K_Anuncio, Obs, Ret, S, T}` (`algebra_pw`, `M=2`) |
| L (local `w0`) | `2` | `1` | *ninguno (conjunto completo SAT)* | `{Cierre, D, E, KK, K_Anuncio, Obs, Ret, S, T}` (`kripke`, `M=2`) |
| L (local `w0`) | `3` | `1` | *ninguno (conjunto completo SAT)* | `{Cierre, D, E, KK, K_Anuncio, Obs, Ret, S, T}` (`kripke`, `M=2`) |

**Lectura de la diferencia G vs. L:** en `N = 1`, G y L coinciden exactamente (no hacen falta `Obs` ni `Ret` en otros mundos). En `N = 2` y `N = 3`, en el **Régimen L** el conjunto completo de las 9 piezas resulta **`SAT`** (testigos verificados), confirmando que el choque de varios días exige que las reglas intertemporales valgan en otros mundos accesibles (es decir, que el alumno también las *sepa*).

## 4. Sensibilidad mixta (Régimen M) y `Ret` vs. `Ret_ant` (Binkley `A5b`)

### 4.1 Debilitar una sola regla de global → local en `w0` (sobre el conjunto completo de 9 piezas, `Cierre` global)

| `N` | Regla debilitada a local (`w0`) | Estado (`M ≤ 5`) | Testigo si `SAT` |
|---|---|---|---|
| `2` | `T` | UNSAT acotado (`M ≤ 5`) | — |
| `2` | `D` | UNSAT acotado (`M ≤ 5`) | — |
| `2` | `Obs` | **SAT** | `M=2` |
| `2` | `Ret` | **SAT** | `M=3` |
| `2` | `KK` | UNSAT acotado (`M ≤ 5`) | — |
| `3` | `T` | UNSAT acotado (`M ≤ 5`) | — |
| `3` | `D` | UNSAT acotado (`M ≤ 5`) | — |
| `3` | `Obs` | **SAT** | `M=2` |
| `3` | `Ret` | **SAT** | `M=3` |
| `3` | `KK` | UNSAT acotado (`M ≤ 5`) | — |

**Lectura de §4.1 (Régimen M):** tanto en `N = 2` como en `N = 3`, debilitar individualmente `T`, `D` o **`KK`** a alcance local (`w0`) mantiene el conjunto completo en `UNSAT acotado (M ≤ 5)`. En cambio, debilitar **solo `Obs`** (`SAT`, `M = 2`) o **solo `Ret`** (`SAT`, `M = 3`) a local vuelve satisfacible las 9 piezas. Dicho en lenguaje sencillo: en el núcleo con `Ret` simple (`A5a`), el choque exige que el alumno sepa `Obs` y `Ret` (validez global), mientras que basta con que `T`, `D` y `KK` valgan en el mundo real `w0`.

### 4.2 Sustituir `Ret` simple (`A5a`: `K_r φ → K_t φ`) por `Ret_ant` (`A5b`: `K_r φ → K_r K_t φ`) en Régimen G

| `N` | Llamadas Z3 | MUS (`UNSAT acotado`) con `Ret_ant` |
|---|---|---|
| `2` | `26` | `{Cierre, K_Anuncio, Obs, Ret_ant, T}`; `{Cierre, D, KK, K_Anuncio, Obs, Ret_ant}` |
| `3` | `26` | `{Cierre, K_Anuncio, Obs, Ret_ant, T}`; `{Cierre, D, KK, K_Anuncio, Obs, Ret_ant}` |

**Lectura de §4.2 (`Ret` vs. `Ret_ant`):** con `Ret` simple (`A5a`, §3) aparecen **3 MUS** y todos incluyen `KK`. Con `Ret_ant` (`A5b`, Binkley) quedan **2 MUS**: `{Cierre, K_Anuncio, Obs, Ret_ant, T}` —donde `Ret_ant` absorbe `KK`— y `{Cierre, D, KK, K_Anuncio, Obs, Ret_ant}` —que aún requiere `KK` en `t = 0`—. En cambio, `{Cierre, E, KK, K_Anuncio, Obs, Ret_ant, S}` (sin `T` ni `D`) resulta **`SAT`**, porque sin reflexividad en `w0`, `R_0 ∘ R_1 ⊆ R_0` no implica `R_1(w0, u) → R_0(w0, u)`.

## 5. Núcleo `H1b` (`S_auto` con predicado extensional `Pr`, `M = 2..3`)

| `N` | Llamadas Z3 | MUS (`UNSAT acotado`, `M ≤ 3`) | `¿K_Anuncio_Pr necesario para refutar S_true?` |
|---|---|---|---|
| `1` | `92` | `{Diag_global, R1_Pr, S_true}`; `{Con_Pr, Diag_global, K_Anuncio_Pr, R1_Pr}`; `{Diag_global, K_Anuncio_Pr, R1_Pr, T_Pr}` | `NO` |
| `2` | `92` | `{Diag_global, R1_Pr, S_true}`; `{Con_Pr, Diag_global, K_Anuncio_Pr, R1_Pr}`; `{Diag_global, K_Anuncio_Pr, R1_Pr, T_Pr}` | `NO` |
| `3` | `92` | `{Diag_global, R1_Pr, S_true}`; `{Con_Pr, Diag_global, K_Anuncio_Pr, R1_Pr}`; `{Diag_global, K_Anuncio_Pr, R1_Pr, T_Pr}` | `NO` |

*Nota metodológica sobre `H1b`:* en la semántica booleana extensional sobre `P(W)` (`S == rhs`), la condición `S ⊆ E_mask` hace que `(S ∧ ∧_{j<d} ¬E_j) → E_d` sea la tautología `⊤` en inducción descendente, de modo que `{Diag_global, R1_Pr, S_true}` ya resulta `UNSAT acotado` sin usar `K_Anuncio_Pr`, `K_Pr`, `4_Pr`, `T_Pr` ni `Con_Pr`. Cuando se omite `S_true`, aparecen dos MUS secundarios con `K_Anuncio_Pr` (`{Con_Pr, Diag_global, K_Anuncio_Pr, R1_Pr}` y `{Diag_global, K_Anuncio_Pr, R1_Pr, T_Pr}`): como `Diag_global + R1_Pr` fuerza `S = ⊥`, exigir `Pr(S)` en `w0` equivale a `Pr(⊥)` y choca con `Con_Pr` (`¬Pr(⊥)`) o con `T_Pr` (`Pr(⊥) → ⊥`). [Corrección 2026-12-21, F4b/F4c]: la formalización sintáctica en Lean 4 (`SurpriseExam.Familia1.F1FB_H1b_minimo`) confirmó la conjetura propuesta por la sesión coordinadora (Claude) y aprobada por Luis de que lógica proposicional clásica, el lema diagonal y la regla `R1` bastan para derivar `⊢ ¬S` para todo `N ≥ 1` **sin** `K_Pr`, `4_Pr`, `Löb` ni `K_Anuncio`. Novedad: Breitner (2016, AFP `Surprise_Paradox`, pp. 4–5, Lemas 7, 8, 10–13) ya usa solo `R1` (`proved-imp-proved-PfP`) con 2 días; lo que se agrega en F4b es la prueba para todo `N ≥ 1` y los contramodelos de minimalidad. Esta versión extensional sobre `P(W)` en Z3 se conserva solo como exploración acotada, no como resultado principal.
