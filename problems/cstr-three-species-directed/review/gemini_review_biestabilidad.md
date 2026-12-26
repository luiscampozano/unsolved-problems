# Auditoría externa independiente — Biestabilidad con tres especies (tres reacciones, cuatro reacciones y paper)

- **Repositorio:** `luiscampozano/unsolved-problems`
- **Rama auditada:** `claude/cstr-tres-especies-biestabilidad`, commit `1fea9bf837dc6fbad9871661fd614c9c18ee3c67` (comparada contra `a92ab505` / `origin/main`)
- **Rama de auditoría:** `gemini/auditoria-biestabilidad`
- **Carpeta:** `problems/cstr-three-species-directed/`
- **Fecha:** 26 de diciembre de 2026
- **Modelo y esfuerzo:** Gemini (Google, ejecutado en Antigravity). *No tengo visibilidad interna del identificador exacto de subversión/despliegue ni de un indicador verificable de nivel de esfuerzo en mi entorno; lo dejo anotado en «Cambios y omisiones» en lugar de adivinarlo.*
- **Encarga y único autor del trabajo:** Ing. Luis Campozano, MBA (ningún modelo de IA figura como autor)

---

## 1. Veredicto por parte

| Parte | Veredicto | Resumen |
|---|---|---|
| **Tres reacciones (Lean)** | **Correcto (verificado por lectura y registro de CI; NO compilado localmente)** | `bistable_three_iff`, `minimal_three_iff`, `min3_count`, `min3_distinct`, `uncoincide`, `Aut`, `Apart` y `SB.mono` dicen exactamente lo afirmado. Rehíce a mano `one_e` (una sola coincidencia) sin hallar errores. Cero `sorry`/`admit`/`native_decide` en todo `lean/`. |
| **Cuatro reacciones en Lean** | **Correcto (verificado por lectura y registro de CI; NO compilado localmente)** | `Four.lean` (`min4_count`, `min4_minimal`, `min4_distinct`), `NoFour.lean` (`not_bistable_mid4`, 67 redes), `NoPoly.lean` (`not_bistable_poly4`, 54 redes), `Mid*.lean` y `Desc.lean` son correctos y no afirman que las 6 921 sean todas. Rehíce a mano el Lema 9, el Teorema 10, el ejemplo 7.2 y `p' = -det`. |
| **Cuatro reacciones calculado** | **Correcto con observaciones menores** | Mi verificador propio independiente comprobó **18 616 / 18 616** certificados de `conos4.jsonl.gz` (0 errores, 0 especies constantes, 0 especies autónomas con reducción biestable), **577 / 577** pesos de conos abiertos, **65** hojas activas de peso `Delta` (con comprobación simbólica y numérica), el recuento completo de **322 854 → 26 724** redes (0 diferencias con `redes4.txt`), la reducción de **1 220** redes planas al catálogo de dos especies y los **6 767 + 180** testigos racionales exactos. **0 contraejemplos** encontrados. |
| **Paper ES/EN (`paper-biestabilidad/`)** | **Correcto con observaciones menores** | Todos los enunciados coinciden con los teoremas de Lean nombrados; los **582** números compartidos y las **30** referencias `\lean{...}` coinciden entre ES y EN (el único `10` extra en ES es «las 10 son átomos» frente a «all are atoms»). Queda claro en todas partes que la completitud de cuatro reacciones es **calculada** y lo de cinco es **conjetura**. |

**¿Hay errores críticos o mayores?** **No.** Solo hallazgos menores de trazabilidad, redacción y transparencia (sección 9).

---

## 2. Qué ejecuté y qué solo leí

### 2.1 Ejecutado (con comando y salida real)

1. **Inspección de `git log` y archivos cambiados (`a92ab505..HEAD` y `origin/main...HEAD`):**
   - Comandos: `git log --format="%h | %ai | %s" -n 35 HEAD`, `git diff --name-status a92ab505..HEAD`, `git diff a92ab505..HEAD -- <archivos previos>`, `git diff --name-status 1abbc518..HEAD -- problems/cstr-three-species-directed/lean/`.
   - Resultado: ningún enunciado de Lean ya publicado cambió; `lean/` no cambió después de `1abbc518`.

2. **Revisión de corridas de GitHub Actions citadas en el diario (NO es compilación local):**
   - Comando: `gh run view <id> --repo luiscampozano/unsolved-problems --json headSha,status,conclusion,createdAt,updatedAt,jobs` para `51879447646`, `51894699999`, `51900453106` y `51957287997`.
   - Salida confirmada:
     - `51879447646` (`d8755a5d`): `completed / success`, 9/9 trabajos (`01:45:45Z`–`02:26:10Z`).
     - `51894699999` (`ad836350`): `completed / success`, 9/9 trabajos (`04:08:52Z`–`05:03:30Z`).
     - `51900453106` (`02ee592d`): `completed / success`, 8/8 trabajos (`05:03:57Z`–`06:14:50Z`).
     - `51957287997` (`1abbc518`): `completed / success`, 9/9 trabajos (`13:54:03Z`–`14:55:10Z`). Registro: `módulos revisados: 520, todos`, y todos los teoremas listados en `AxiomCheck.lean` (`bistable_three_iff`, `minimal_three_iff`, `min3_distinct`, `min4_count`, `min4_minimal`, `min4_distinct`, `not_bistable_mid4`, `not_bistable_poly4`, `Mid.not_bistable_mid`, `KB.uncoincide`, `KB.push`, `KB.SB.mono`, etc.) dependen solo de `[propext, Classical.choice, Quot.sound]` (`oneSrc_count` solo de `[propext]`).

3. **Escaneo de tácticas prohibidas en todo `lean/**/*.lean`:**
   - Resultado: `sorry/admit/native_decide hits (incl comments): []`.

4. **Verificador independiente de `catalog/conos4.jsonl.gz` ([`audit_conos4.py`](file:///home/antigravity/luiscampozano/unsolved-problems/problems/cstr-three-species-directed/review/gemini/audit_conos4.py), sin importar `verifica_conos4.py`, `verifica_conos.py`, `no_biestables4.py`, `no_biestables_conos.py`, `base.py` ni `redes4_planas.py`):**
   - **Paso A** (ejecutado en `task-372`, 38.52 s):
     ```text
     (577 weights checked via FLINT in 36.72s)
     (5000 random log(l) coverage checked in 1.70s)
     OK: 577/577 open-cone weights verified symbolically; 5000/5000 random log(l) covered mod S3 & inversion (38.52s)
     ```
   - **Corrida completa inicial** (`task-372`, alcanzó el límite de 600 s en la cola más pesada): llegó a `18000/18616 (18000 OK, 0 err, 559.9s)`.
   - **Verificación completa sin huecos ni solapamientos** en dos bloques disjuntos (`[0, 17500)` y `[17500, 18616)`):
     - Bloque `0..17499` (`task-395`, 4 procesos):
       `BALANCE head_0_17499: entran=17500 | ok=17500 | dups=0 | bad={} | leaves=140973 | empty_ok=2364 | F_zero=11733 | delta_leaves=30 | elapsed=433.0s`
     - Bloque `17500..18615` + las 4 redes `Delta` anteriores (`task-387`, 1 proceso):
       `BALANCE tail+delta: entran=1120 | ok=1120 | bad=0 | empty_ok=0 | F_zero=263 | delta_leaves=65` (473.1 s).
   - **Total exacto disjunto:** `17 500 + 1 116 = 18 616 / 18 616 OK`, `0` errores, `0` duplicados, `0` redes con especie que no cambia, `0` redes con especie autónoma de reducción biestable, `2 364` redes con `0` hojas (todas comprobadas con especie autónoma y todos los conos abiertos excluidos por pesos verificados).
   - **Comprobación de las `66` apariciones `Delta` brutas** (`task-396`): 12 redes (`23060`, `23061`, `23289`, `23793`, `25886`, `25887`, `25892`, `25898`, `25960`, `26040`, `26049`, `26054`), `66` hojas brutas (`65` activas al omitir duplicados por simetría). Cada peso `Delta` se reconstruyó de cero como determinante $2\times2$, se comprobó signo fijo estricto en $(a, d, k)$ y se contrastó numéricamente en 20 puntos positivos aleatorios.
   - **Comprobación de hojas `F ≡ 0`** (`11 733 + 263 = 11 996`): en todos los casos de `combine_with_weight`, al menos uno de $P, Q$ es estrictamente positivo; por ejemplo la red `24943` (`A → B+C; B → A+C; 2A → A+C; A+C → 2A`) usa peso simple `P = Q = 1` y sus dos reacciones bimoleculares son opuestas (rango 1), por lo que $\det J(x) + \det J(y) \equiv 0$ idénticamente.

5. **Enumeración independiente en C++ de las 322 854 redes de cuatro reacciones ([`audit_counts4.cpp`](file:///home/antigravity/luiscampozano/unsolved-problems/problems/cstr-three-species-directed/review/gemini/audit_counts4.cpp)):**
   ```text
   min23 input count: 261 atoms4_bist: 154
   raw_C(84,4): 1929501
   BALANCE audit_counts4: entran=322854 | salen=26724 | sin_atomo=235482 | atomo4=515 (biest=154) | subred_biest23=47765 | un_reactivo_bim=12368
   check_sum: 322854 == 322854
   set_diff vs catalog/redes4.txt: in_mine_not_r4=0, in_r4_not_mine=0, redes4_count=26724
   ```

6. **Partición global, 1 220 reducciones planas y todos los testigos racionales ([`audit_partition_and_witnesses.py`](file:///home/antigravity/luiscampozano/unsolved-problems/problems/cstr-three-species-directed/review/gemini/audit_partition_and_witnesses.py)):**
   ```text
   2-species minimal.json: total=162, len4_canon=100
   BALANCE planar4: entran=26724 | salen_cambian3=25380 | no_3rd_bist=100 | no_3rd_nonbist=403 | const_3rd_bist=24 | const_3rd_nonbist=817
     2-species 4-rx match: here=100 (atoms=0) | catalog=100 | equal=True
   SETS: B=6767, C=18616, P=54, P-C=54, P&C=0, M=67, M_txt_eq=True, pl_nonbist=1220, pl_bist_in_B=124/124, ND=0
   OVERLAPS: B&C=0, B&P=0, B&M=0, B&pl_nb=0, C&M=0, C&pl_nb=0, P&M=0, P&pl_nb=0, M&pl_nb=0
   UNION=26724 / 26724, missing=0, extra=0
   BALANCE global4: entran=26724 | biest=6767 | conos=18616 | solo_poli=54 | planas_nb=1220 | medio=67 | sin_decidir=0
   AUT CHECK: poly4 with aut=0 ([]), medio4 with aut=0 ([])
   BALANCE biestables4 witnesses: entran=6767 | OK=6767 | bad=0 | E_count_dist={1: 124, 0: 6643}
   BALANCE biestables5_muestra: entran=180 | OK=180 | bad=0 | distinct_classes=179
   PAPER TEX COUNTS: app_min \at=261 | app_medio \at=67
   ```

7. **Ejecución de los verificadores y controles del punto medio:**
   - `PYTHONPATH=scripts python3 scripts/verifica_medio.py catalog/medio4.jsonl.gz catalog/redes_medio4.txt`:
     `celdas leídas 1608 | correctas 1608 | mal 0 | redes completas (24 celdas) 67 de 67 | {'identidades': 1736, 'productos': 110751, 'identidades con dos pesos': 3, 'cortes': 131}`
     `redes pedidas 67 | probadas 67 | faltan 0: []`
   - `PYTHONPATH=scripts python3 scripts/verifica_medio.py catalog/medio4_muestra.jsonl.gz`:
     `celdas leídas 2232 | correctas 2232 | mal 0 | redes completas (24 celdas) 93 de 93 | {'identidades': 1956, 'productos': 10611, 'S nulo': 288, 'cortes': 12}`
   - `PYTHONPATH=scripts python3 scripts/control_medio.py testigos`:
     `entran: 7172 | salen: 7004 | descartados: 168` (todas coinciden solo en especies autónomas).
   - `PYTHONPATH=scripts python3 scripts/control_medio.py rechazo catalog/medio4.jsonl.gz`:
     `alteraciones que debían rechazarse y no: 0` (`18` de `80` con coeficiente multiplicado siguen valiendo por ser celdas sin estados admisibles).

8. **Búsqueda propia de contraejemplos en C++ ([`hunt_ce4.cpp`](file:///home/antigravity/luiscampozano/unsolved-problems/problems/cstr-three-species-directed/review/gemini/hunt_ce4.cpp), 400 arranques/red, semilla `20261226`):**
   Busca dos estados positivos distintos con $k, u, d > 0$ y $\det(J(x)-D) < 0$ y $\det(J(y)-D) < 0$:
   ```text
   BALANCE hunt_ce4: entran=593 | hits_neg=32
     tag=conos_delta: tested=12 | hits_neg=0
     tag=conos_simple: tested=150 | hits_neg=0
     tag=conos_weighted: tested=150 | hits_neg=0
     tag=ctrl_bist: tested=60 | hits_neg=32
     tag=medio4: tested=67 | hits_neg=0
     tag=planar_nb: tested=100 | hits_neg=0
     tag=poly4: tested=54 | hits_neg=0
   ```
   Sensibilidad del buscador propio en el control positivo: **32/60 (53 %)**. **0** contraejemplos encontrados.

9. **Comprobación simbólica con SymPy y `Fraction` del ejemplo de la sección 7.2, del ejemplo de la sección 3, de las tablas y sincronía Lean/catálogo:**
   - Ejemplo sec. 7.2: `A0 - (2k4c-p) = 0`, `A1 - p = 0`, `A2 - (k1a-4k4c) = 0`, `S - S_paper = 0`, `U_B - U_B_paper = 0`, `U_C - U_C_paper = 0`.
   - Ejemplo sec. 3 (`A→A+B; B→A+C; 2A→C; 2C→B+C`): ambos estados `(1,1,1)` y `(7/2, 47/10, 5/2)` dan balances `['0','0','0']` y Routh–Hurwitz `True True True`.
   - `NoFour.lean vs redes_medio4.txt: 67 67 True`.
   - `NoPoly.lean vs polinomio4.json: 54 54 True`.
   - `app_medio.tex vs redes_medio4.txt: 67 67 True`.
   - `Table 1` reparto por especies: `nr=2: 10 (0 / 10)`, `nr=3: 251 (44 / 207)`, `nr=4: 6921 (100 / 6821)`.
   - `N4_*.lean`: `34` archivos, todos con `set_option maxHeartbeats 0`.
   - Comparación ES vs EN: `583` vs `582` tokens numéricos (única diferencia: `10` extra en ES por «las 10 son átomos» frente a «all are atoms»); `30/30` referencias `\lean{...}` idénticas.
   - Búsqueda de `BALANCE` en scripts (`grep -l "balance("`).

### 2.2 Solo leído (NO ejecutado)

- Archivos de Lean: `Uncoin.lean`, `Push.lean`, `Three.lean`, `Herit.lean`, `MidR.lean`, `MidT.lean`, `MidC.lean`, `Desc.lean`, `Four.lean`, `FourMin.lean`, `NoFour.lean`, `NoPoly.lean` (y `Tab3.lean` solo revisado en tamaño/existencia).
- Scripts leídos: `base.py`, `cuentas4.py`, `redes4_planas.py`, `verifica_conos.py` (diff), `verifica_conos4.py`, `no_biestables4.py` (primeras 120 líneas), `verifica_medio.py`, `rechazo4.py`.
- Documentos leídos: `GUIA-AUDITORIA-BIESTABILIDAD.md`, `journal/2026-12-25-cstr-tres-especies-biestabilidad.md`, `RESULTADOS-BIESTABILIDAD.md`, `docs/METODO-PUNTO-MEDIO.md`, `README.md`, `TABLERO.md`, `REVIEW.md` (diff), `GUIA-AUDITORIA.md` (diff), `paper-biestabilidad/main_es.tex` y `main.tex`, y `problems/cstr-bistability-two-species/README.md`.
- **No compilé Lean localmente**, no ejecuté `./reproducir.sh rapido`, no ejecuté `scripts/control_medio.py busqueda` (45 redes), no ejecuté `scripts/rechazo4.py` ni `scripts/polinomio4.py` ni `scripts/redes4_lista.py` ni `scripts/redes5_muestra.py` ni `scripts/control4.py`.
- **No abrí PDFs externos completos** (en la búsqueda de novedad solo leí fragmentos devueltos por `google_search`).

---

## 3. Verificación de «Cambios y omisiones» del diario (38 puntos)

Revisé los 38 puntos de `journal/2026-12-25-cstr-tres-especies-biestabilidad.md` contra `git log` (recordando que Ecuador es `UTC-5`) y `git diff --name-status a92ab505..HEAD`:

- **Horas y commits coinciden:** `cbda9aee` (`19:59` EC), `5539f310` (`20:12` EC, punto 1), `c23cfafe` (`20:33` EC, punto 1), `109ffa90` (`20:59` EC, puntos 1 y 21), `ad836350` (`23:08` EC, punto 4), `d38ca8d0` (`02:00` EC), `8415803c` (`08:05` EC), `1abbc518` (`08:53` EC), `1fea9bf8` (`09:55` EC).
- **Punto 20 (rescate de Actions):** `conos4_parciales.jsonl.gz` tiene exactamente `425` líneas, tal como indica la sección «Certificados rescatados».
- **Punto 28 (`highspy`):** confirmado en `requirements.txt` (`['numpy', 'scipy', 'sympy', 'python-flint', 'highspy']`).
- **Punto 33 (`maxHeartbeats 0`):** confirmado en los `34` archivos `N4_00.lean`–`N4_33.lean`.
- **Punto 34 (`1 736` vs `1 739`):** confirmado por `verifica_medio.py` (`1736 + 3 = 1739`).
- **Punto 14 (`rechazo4.py`):** confirmado que ya no trunca a `4 000`, imprime los conteos y prueba hasta `40` de cada clase.
- **Discrepancias menores detectadas (ver sección 9):**
  1. `review/revision_coordinador/README.md` (modificado) y `review/revision_coordinador/ck4.py` (agregado) no aparecen en las listas de archivos de los puntos 11 ni 35 (aunque están dentro de `review/` y marcados «No es una auditoría independiente»).
  2. Algunos scripts de verificación/control de la fase (`control4.py`, `rechazo4.py`, `resultados4.py`, `verifica_medio.py`, `lean_medio.py`, `lema14.py`) no invocan `cuenta.balance()` (aunque `verifica_medio.py` y `rechazo4.py` imprimen sus propios recuentos).
  3. `TABLERO.md` conserva encabezados antiguos (`Rama: claude/cstr-tres-especies`, fila 14 dice «calculada» antes de la fila 19 «en Lean»).

---

## 4. Criterio del punto medio (Lema 9, Teorema 10 y ejemplo 7.2)

- **Lema 9 (`main_es.tex:222-228`):** con $y = \mathbf 1 + w$, $x = \mathbf 1 - w$, $0 < |w_i| < 1$, como los reactivos tienen a lo sumo 2 moléculas, $f$ es cuadrática y $J$ es afín ($J(\mathbf 1 \pm w) = J \pm N$). Restar los dos balances da $2(Jw)_i = f_i(y) - f_i(x) = d_i(y_i - x_i) = 2d_iw_i$, luego $A_i = d_i w_i$, $(J-D)w = 0$ y $\det(J-D) = 0$. **Exacto.**
- **Teorema 10 (`main_es.tex:230-246`):** al escalar la fila $i$ por $w_i$, $M^0_{ij} = w_i J_{ij} - \delta_{ij} A_i$ y $M^1_{ij} = w_i N_{ij}$. Por multilinealidad del determinante y $\det M^0 = 0$:
  $$w_1 w_2 w_3 \det(J(\mathbf 1 \pm w) - D) = \det(M^0 \pm M^1) = S \pm R,$$
  con $S = D(0,1,1) + D(1,0,1) + D(1,1,0)$ y $R = D(1,0,0) + D(0,1,0) + D(0,0,1) + D(1,1,1)$. Con ambos determinantes $< 0$ y $\sigma = \operatorname{signo}(w_1 w_2 w_3)$, se cumple $\sigma(S \pm R) < 0$; la semisuma da $\sigma S < 0$ y la combinación convexa con pesos $(1 \pm |w_m|)/2 > 0$ da $\sigma(S \pm |w_m| R) < 0$. Para $u_i$, sumar los balances usa $f_i(\mathbf 1 \pm w) = f_i(\mathbf 1) \pm A_i + \tfrac12 Q_i$ (con $Q_i = (Nw)_i$) y da $2u_i = 2d_i - 2f_i(\mathbf 1) - Q_i$; multiplicar por $|w_i| = \operatorname{signo}(w_i) w_i > 0$ da exactamente \eqref{eq:adm}. Todos los signos coinciden con `MidR.lean` y `MidC.lean`. **Exacto.**
- **Ejemplo 7.2 (`main_es.tex:250-263`):** verificado exactamente con SymPy (`A0, A1, A2, S, U_B, U_C` dan diferencia `0` con el paper, **incluido el signo de $S$**). Los tres descartes ($c < 0$; $c > 0, b < 0$; $b, c > 0 \Rightarrow c < a$ y $b < a$) son exactos a mano.
- **Celdas y fronteras (`MidT.lean`, `MidC.lean`):** `signs` cubre los 8 octantes salvo $w \mapsto -w$ (4 celdas de signo), `order` cubre los 6 órdenes estrictos de $|w_i|$ (`24` celdas), y `Adm.distinct` / `Adm.near` evitan las fronteras donde $t_i = t_j$ o $2 L w_m^2 = a + b$. La bandera `fr : Bool` impide aplicar cortes `.W` o `.T` debajo de un corte `.Q`, garantizando que `q i = 0` al perturbar $w$. **Exacto.**

---

## 5. `uncoincide`, `Three.lean` y `Desc.lean`

- **`uncoincide` con una sola coincidencia (`one_e`, `Uncoin.lean:57-97` y `Push.lean`):**
  - Moviendo $l(t) = l + t v$ y $K(t) = K + t \kappa$, como $A_e(0) = 0$, la derivada en $t = 0$ es $A_e'(0) = d_e v_e + \sum_r \kappa_r \delta_{r,e}(l^{a_r} - 1) + (J(l) v)_e$. Si $v_e \neq 0$ y la suma más $(J(l)v)_e$ es cero, entonces $d_e(t) = A_e(t)/(l_e(t)-1) \to d_e$.
  - Caso 1: `Aut N e` (`∀ r ∈ N, dl r e ≠ 0 → ∀ j ≠ e, co r.1 j = 0`), la definición exacta de especie autónoma. Devuelve `Or.inr`.
  - Caso 2: existe $r_0$ con $\delta_{r_0, e} \neq 0$ y $l^{a_{r_0}} \neq 1$: toma $v = e_e$ y $\kappa_{r_0} = -J_{ee} / (\delta_{r_0,e}(l^{a_{r_0}}-1))$.
  - Caso 3: todas las reacciones que cambian $e$ tienen $l^{a_r} = 1$, y al no ser autónoma alguna contiene $x \neq e$. Primero `nudge` mueve $K_{r_0}$ para hacer $J_{ex} \neq 0$ (posible porque $l^{a_{r_0}} = 1$ y la pendiente $\partial(l^{a_{r_0}})/\partial l_x \cdot \delta_{r_0, e} \neq 0$), luego `push` toma $\kappa = 0$, $v_e = 1$, $v_x = -J_{ee}/J_{ex}$. **Exacto.**
- **`SB.mono` (`Herit.lean:33-72`):** mantiene fijos $(1,1,1)$ y $l$ con $l_i \neq 1$, añade reacciones nuevas con constante $t \to 0^+$, despeja $d_i(t) = A_i(t)/(l_i - 1)$ y $u_i(t) = d_i(t) - SS_i(t)$ y usa continuidad de `Hur`. **Exacto** (y solo se afirma cuando los dos estados difieren en las tres especies).
- **Identidad $p' = -\det(J-D)$ y `Two` (`Desc.lean`):**
  - Para $G(b) = [v_0(b), v_1(b), v_2(b)]$ con $v_0 + a v_1 + c v_2 = 0$, derivar por columnas y sustituir $v_0 = -a v_1 - c v_2$ da $p'(b) = \det(v_0' + a v_1' + c v_2', v_1, v_2) = \det(\partial_b, \partial_a, \partial_c) = -\det(J-D)$ (un intercambio de columnas). **Exacto.**
  - `Two` usa desigualdades no estrictas (`≤ 0`, `≥ 0`, `≤ 0`), lo que permite correctamente ceros intermedios o extremos en cualquier bloque, y `no_two` aplica Rolle a $p(t)/t^m$ con `tw_mono`. **Exacto.**

---

## 6. Verificación de los pesos `W_i`, `Delta` y la trampa de la especie constante

- **`W_c(z)`:** $(u_c + \sum_{a_{r,c}=0,\delta_{r,c}>0} k_r \delta_{r,c} z^{a_r})/z_c > 0$ siempre en $z > 0$ porque todos los sumandos son positivos o no negativos con $u_c > 0$. En `audit_conos4.py` comprobé de forma independiente las multiplicaciones cruzadas `P = W_c(y) l^e`, `Q = W_c(x)`.
- **`Delta_j`:** se comprobó de cero que, para cada una de las 12 redes que usan `Delta` (`65` hojas activas), el determinante $2\times2$ reconstruido directamente de los balances lineales en las otras dos especies tiene **todos sus coeficientes del mismo signo** en $(a, d, k)$ (por tanto signo estricto constante en todo el ortante positivo) y coincide numéricamente en 20 puntos aleatorios positivos.
- **Trampa de la especie constante:** ninguna de las 18 616 redes de `conos4.jsonl.gz` tiene una especie que no cambia; las 1 344 de ese tipo van aparte (`503` sin la tercera especie: `100` biestables y `403` no; `841` con la tercera especie sin cambiar: `24` biestables y `817` no; total `1 220` no biestables y `124` biestables, todas presentes en `biestables4.txt`).

---

## 7. Auditoría del paper ES/EN (`paper-biestabilidad/`)

- **Correspondencia teorema–Lean:**
  - `thm:three` ↔ `bistable_three_iff` (exacto).
  - `thm:minthree` ↔ `minimal_three_iff`, `min3_count`, `min3_distinct` (exacto).
  - `thm:four` ↔ `min4_count`, `min4_minimal`, `min4_distinct` (exacto; **no** afirma que sean todas).
  - `comp:four` (Resultado calculado) ↔ explícitamente marcado como **calculado**, no en Lean.
  - `prop:her` ↔ `SB.mono` (exacto; exige diferir en las tres especies).
  - `thm:unco` ↔ `uncoincide` (exacto).
  - `thm:poly` ↔ `not_bistable_desc`, `not_bistable_poly4` (exacto; reactivos `A, A+B, 2B, B+C`, sin autónomas).
  - `thm:crit` ↔ `adm_of_sts` (exacto).
  - `thm:mid` ↔ `not_bistable_mid`, `not_bistable_mid4` (exacto; sin autónomas).
- **Niveles de certeza:** en resumen, tablas (`tab:min`, `tab:bal`), sección 8 y sección 9 queda claro en ambos idiomas que la completitud de cuatro reacciones es **calculada** y lo de cinco reacciones es **conjetura**.
- **ES vs EN:** coinciden en contenido, en los 582 números compartidos y en las 30 etiquetas `\lean{...}`.
- **Créditos y sección «Contribuciones y uso de IA»:** atribuye la autoría única al Ing. Luis Campozano, MBA, cita a Peng (`arXiv:2610.32739`), Banaji y Pantea, Tang y Zhang, y los trabajos previos del autor. La línea «La auditoría independiente de este trabajo está pendiente» deberá actualizarse al incorporar este informe.

---

## 8. Novedad (búsqueda web; fuentes leídas solo por fragmentos)

Realicé búsquedas en la web sobre: `"midpoint criterion" bistability chemical reaction networks CSTR`, `"minimal bistable" three species four reactions mass-action CSTR`, `"bistability" "two reactions" "three species" fully open mass-action`, `"Lixiviant" "Reaction-minimal cusps in planar bimolecular"`, `"midpoint" Jacobian quadratic "steady states" "reaction network"`, `"Tang" "Zhang" "2608.01116"` y `"Banaji" "Bifurcations in planar, quadratic mass-action networks"`.

- **No encontré** ningún trabajo previo que publique el criterio del punto medio aquí formulado ni las listas completas de 251 (tres reacciones) y 6 921 (cuatro reacciones) redes biestables mínimas completamente abiertas con tres especies.
- **Fuentes cercanas encontradas (leídas únicamente por fragmentos de búsqueda, NO como PDF completo):**
  - **Wilhelm (2009)**, *BMC Syst. Biol.* 3:90 (`https://pmc.ncbi.nlm.nih.gov/articles/PMC2749052/`): sistema biestable mínimo de dos especies con 4 reacciones.
  - **Joshi & Shiu (2013)**, *J. Math. Chem.* (`https://people.tamu.edu/~annejls/2Rxn.pdf`): átomos de multiestacionariedad y clasificación de 386 redes reversibles de 2 reacciones.
  - **Banaji, Boros & Hofbauer (2024)**, *Nonlinear Dyn.* / `arXiv:2406.13451` (`https://arxiv.org/abs/2406.13451`): bifurcaciones en redes planas cuadráticas de hasta 4 reacciones (sin clasificación de biestabilidad en tres especies).
  - **Tang & Zhang (2026)**, `arXiv:2608.01116` (`https://arxiv.org/abs/2608.01116`): redes cuadráticas `(3, m, 3)` con coeficientes `0/1` (373 redes biestables; clase distinta).
  - **Peng (2026)**, `arXiv:2610.32739` (`https://arxiv.org/html/2610.32739`): 27 mecanismos biestables mínimos en dos especies, hasta 3 reacciones internas y sin complejo `0`.
  - **Lixiviant (2026)** (*Reaction-minimal cusps in planar bimolecular mass-action networks*): sigue sin aparecer un texto legible; solo aparece citado como `[8]` en fragmentos de Peng.
- Como bien dice el paper, una búsqueda sin resultados no demuestra prioridad absoluta.

---

## 9. Hallazgos por gravedad

No hay hallazgos **críticos** ni **mayores**.

| # | Gravedad | Archivo y línea | Qué es y cómo reproducirlo | Qué corregir antes de publicar |
|---|---|---|---|---|
| 1 | **Menor** | `journal/2026-12-25-cstr-tres-especies-biestabilidad.md` (puntos 11 y 35) y `review/revision_coordinador/README.md`, `ck4.py` | Dos archivos dentro de `review/revision_coordinador/` cambiaron/se agregaron entre `a92ab505` y `HEAD` y no están listados en los puntos 11/35. Reproducción: `git diff --name-status a92ab505..HEAD -- problems/cstr-three-species-directed/review/revision_coordinador/`. | Añadir una mención breve en «Cambios y omisiones» si se desea inventario exhaustivo de toda la carpeta. |
| 2 | **Menor** | `problems/cstr-three-species-directed/paper-biestabilidad/main_es.tex:346` y `main.tex:344` | Dice «La auditoría independiente de este trabajo está pendiente» (esperado). | Actualizar con la referencia a este informe al cerrar la revisión. |
| 3 | **Menor** | `problems/cstr-three-species-directed/scripts/{control4,rechazo4,resultados4,verifica_medio,lean_medio,lema14}.py` | No llaman a `cuenta.balance()` (aunque `verifica_medio.py` y `rechazo4.py` sí imprimen sus propios recuentos). Reproducción: `grep -L "balance(" scripts/*4*.py scripts/*medio*.py`. | Opcional: unificar el formato `BALANCE` en `verifica_medio.py` / `rechazo4.py` o precisar en el paper «los programas principales». |
| 4 | **Menor** | `problems/cstr-three-species-directed/TABLERO.md:3,14` | El encabezado sigue diciendo rama `claude/cstr-tres-especies` y la fila 14 conserva «calculada» para 3 reacciones (histórica, antes de la fila 19 «en Lean»). | Opcional: marcar la fila 14 como superada por la fila 19. |
| 5 | **Menor** | `problems/cstr-three-species-directed/paper-biestabilidad/main_es.tex:198` y `main.tex:196` | La frase «determinantes $2\times2$ de signo fijo que salen de resolver dos de los balances» resume bastante el peso `Delta`. | Opcional: precisar «determinantes $2\times2$ de los coeficientes lineales de las otras dos especies, tras eliminar a lo sumo una reacción bimolecular que no contiene la tercera». |
| 6 | **Menor** | `paper-biestabilidad/main_es.tex:370,372` vs `main.tex:368,370` | En la bibliografía en español se traducen los títulos de `CampozanoBist` y `CampozanoMulti`, mientras `CampozanoTwo` queda en español en ambas versiones. | Opcional: mantener el título original exacto de cada registro de Zenodo. |

---

## 10. Cambios y omisiones (transparencia propia del auditor)

1. **Identificador exacto de modelo y esfuerzo:** No puedo leer internamente la cadena exacta de versión de mi despliegue ni un ajuste numérico de «esfuerzo». Lo declaro en lugar de inventar un nombre.
2. **Verificación de `conos4.jsonl.gz` en dos bloques disjuntos:** La primera corrida completa de `audit_conos4.py` (`task-372`) alcanzó el límite de 600 s en `18 000/18 616` (todas `OK`). En lugar de repetir la primera corrida completa en una sola pasada, verifiqué de forma disjunta `[0, 17500)` (`task-395`) y `[17500, 18616)` más las 4 redes `Delta` anteriores (`task-387`), y reutilicé el Paso A (`577/577` pesos y `5 000/5 000` puntos aleatorios) de `task-372` sin re-ejecutarlo en las dos pasadas siguientes.
3. **Script `audit_conos4.py` ajustado 4 veces durante la auditoría:** (i) primera versión supuso orden `(p0,p1,p2,q0,q1,q2)` y variables `X,Y,Z`, corregida al leer `nota` de `pesos.json` (`p,q,r>1` y pares `(salida, entrada)`); (ii) se cambió el parser SymPy por un parser propio en Python + FLINT para evitar lentitud; (iii) se arregló el desplazamiento de `l1` cuando `p_w[i]=0`; (iv) se agregó cacheo de potencias y progreso con `imap_unordered`.
4. **Hojas `F ≡ 0`:** mi script comprobó `F == 0` y lo contó aparte (`11 996` hojas), sin lanzar excepción; verifiqué manualmente que `combine_with_weight` nunca produce `P = Q = 0` simultáneamente.
5. **Hojas `Delta`: `65` activas frente a `66` brutas:** mi script sigue el mismo bucle `for q in PERM_RX: if s in vis: continue`, por lo que una ocurrencia redundante por simetría no se evalúa; sí confirmé `66` apariciones brutas en 12 redes y `65` activas verificadas.
6. **Búsqueda de contraejemplos `hunt_ce4.cpp`:** fue una muestra de `593` redes (todas las `12` `Delta`, todas las `54` `poly4`, todas las `67` `medio4`, `150` ponderadas, `150` simples, `100` planas no biestables y `60` biestables de control), con sensibilidad `32/60` (`53 %`) por usar búsqueda local simple sin CMA-ES. No es una búsqueda exhaustiva sobre las 18 616 redes.
7. **No compilé Lean localmente** ni ejecuté `./reproducir.sh rapido`, `control_medio.py busqueda`, `rechazo4.py`, `polinomio4.py`, `redes4_lista.py`, `redes5_muestra.py` ni `control4.py`.
8. **Literatura:** solo leí fragmentos devueltos por `google_search`; no abrí los artículos completos ni conseguí leer Lixiviant (2026).
9. **No se modificó ningún archivo del trabajo**, solo se crearon archivos dentro de `problems/cstr-three-species-directed/review/` en la rama `gemini/auditoria-biestabilidad`.
