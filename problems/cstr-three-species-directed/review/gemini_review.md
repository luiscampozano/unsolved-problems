# Informe de auditoría independiente — `cstr-three-species-directed`

**Dirige:** Ing. Luis Campozano, MBA (único autor)
**Auditor:** Gemini (auditoría independiente, sin confiar en `REVIEW.md`, diarios ni mensajes de commit)
**Modelo:** Gemini (Antigravity remote agent)
**Fecha:** 25 de diciembre de 2026
**Repositorio:** `luiscampozano/unsolved-problems`
**Rama auditada:** `claude/cstr-tres-especies`, commit `0f0246123be1bd583decf3b91f70fd2bf02d7c9b`
**Rama de trabajo:** `gemini/auditoria-cstr-tres-especies`
**Carpeta:** `problems/cstr-three-species-directed/`

> **Nota sobre certeza:** Separo siempre lo **demostrado** (teoremas cuyos enunciados y definiciones leí, y cuya compilación/axiomas en CI verifiqué por registro, sin recompilar Lean localmente), lo **calculado** (verificado con programas propios en esta sesión) y lo **no comprobado / conjeturado**.

---

## 1. Resumen de qué ejecuté y qué no

### Sí ejecuté

1. **Verificación de rama y cambios en `lean/` desde `d67bf6a0`:**
   ```bash
   git fetch origin claude/cstr-tres-especies:refs/remotes/origin/claude/cstr-tres-especies
   git checkout -b gemini/auditoria-cstr-tres-especies origin/claude/cstr-tres-especies
   git rev-parse HEAD
   git diff --stat d67bf6a0 HEAD -- problems/cstr-three-species-directed/lean/
   ```
   Salida real:
   - `HEAD`: `0f0246123be1bd583decf3b91f70fd2bf02d7c9b`
   - `git diff --stat d67bf6a0 HEAD -- problems/cstr-three-species-directed/lean/`: vacío (ningún archivo de `lean/` cambió después de `d67bf6a0`).

2. **Búsqueda de palabras prohibidas en `lean/`:**
   ```bash
   grep -rnE "sorry|admit|native_decide|implemented_by|extern |unsafe |partial |meta " problems/cstr-three-species-directed/lean/
   grep -rnE "sorry|admit|native_decide|axiom " problems/cstr-three-species-directed/lean/
   grep -rnE "decide \+kernel" problems/cstr-three-species-directed/lean/ | wc -l
   ```
   Salida real:
   - Solo apareció `axiom` en `lean/AxiomCheck.lean:29` (mensaje de error del verificador) y la palabra inglesa `partial derivatives` en comentarios de `Meaning.lean:6` y `Bist.lean:19`.
   - `decide +kernel`: `921` usos.
   - `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `partial`, `meta`: ninguno.

3. **Inspección del registro de GitHub Actions, corrida `51834249758` (NO recompilación local):**
   ```bash
   gh run view 51834249758 --repo luiscampozano/unsolved-problems --json headSha,headBranch,conclusion,status,createdAt,updatedAt,event
   gh run view 51834249758 --repo luiscampozano/unsolved-problems --job=160260589081 --log | tail -n 120
   ```
   Salida real (resumen textual):
   - `headSha`: `d67bf6a0af1a6246c6e084f749227a64d8ba864f`, `headBranch`: `claude/cstr-tres-especies`, `conclusion`: `success`, `status`: `completed`.
   - Los 9 jobs (`parte (0)` a `parte (7)` y `final`) terminaron en verde.
   - `AxiomCheck.lean`: `CSTR3: 7581 constants, 1411 named theorems; 28558 constants visited; axioms [propext, Quot.sound, Classical.choice]`.
   - `leanchecker`: `módulos revisados: 412, todos`.
   - Advertencias menores en `lake build`: sintaxis `tac1 <;> tac2` en `Main.lean:99` y `NoBad.lean:142`; obsolescencia `continuous_finset_sum` en `NoBad.lean:171,173,183`.

4. **Reproducción rápida del repositorio:**
   ```bash
   pip install -r requirements.txt
   ./reproducir.sh rapido
   ```
   Salida real:
   ```
   == 1. Los generadores reproducen los archivos subidos
     ok: sin diferencias
   == 2. Comprobador independiente (no usa los demás programas)
     ok: RESULTADO: todo correcto
   == 3. Control con el trabajo anterior
     ok: 1022
     ok: 841
     ok: de Joshi y Shiu: 11 | iguales: True
   == 4. Consecuencias: redes reversibles mínimas y tamaño máximo sin átomos
     ok: 404 [(2, 26), (3, 283), (4, 95)]
     ok: máximo de pares reversibles sin átomo: ('Optimization terminated successfully. (HiGHS Status 7: Optimal)', 15
     ok: máximo de reacciones sin átomo: ('Optimization terminated successfully. (HiGHS Status 7: Optimal)', 48
   == 4b. Átomos que no son biestables: los certificados que usa Lean, comprobados además con otro programa
     ok: 523 de 523
     ok: identidades correctas
   == 4b bis. Redes biestables mínimas de tres reacciones (calculado; no está en Lean)
     ok: 243 de 243
     ok: sin decidir: 0
     ok: 78 átomos + 173 = 251
     ok: trabajo anterior: 44 | aquí: 44 | iguales: True
     ok: 6 alterados y rechazados
   == 4c. Los máximos por un segundo método (SAT)
     (sin cadical: se omite el segundo método; viene con Lean, o use CADICAL=ruta)
   == Todo correcto (rapido)
   ```

5. **Auditoría independiente del punto E (sin importar nada de `scripts/`):**
   ```bash
   python3 review/gemini/audit_bist3.py
   ```
   Salida real:
   ```
   [OK] Reaction table matches Lean/Table order (84 reactions, atom 113 verified).
   [CHECK] 352 bistable atoms exact Routh-Hurwitz: 352/352 ok, bad=[]
   [CHECK] 3-rx networks w/ only non-bistable 2-rx atoms: total=892, one_src=414, multi_src=478
   [OK] catalog/redes3.json matches our independently reconstructed 892 networks 1-to-1.
   [CHECK] biestables3.json exact Routh-Hurwitz: 173/173 ok, bad=[]
   [CHECK] Planar networks (exactly 1 species absent): 75 (planas3.json has 75)
   [CHECK] Planar labels: biestable=44, plana_symbolic_ok=26, other=[(36, 'labeled cubica'), (37, 'labeled cubica'), (38, 'labeled cubica'), (40, 'labeled cubica'), (41, 'labeled cubica')]
   [CHECK] Auditing 36 cubic networks...
   [CHECK] Cubic networks ok: 36/36, bad=[]
   [NOTE] Cubic networks with De(b>m/k1) not manifestly >=0 or P(m/k1)==0: 0 -> []
   [CHECK] Partition of 892: bist3=173, conos3=243, cubic=36, plana_only=26
   [CHECK] Missing=[], Overlap=[]
   [INFO] Total strata in pesos.json: 69, total weights: 1499
   [INFO] Strata with some lambda_i == 1 identically: 9 -> [38, 46, 50, 53, 60, 64, 66, 67, 68]
   [CRITICAL CHECK] Of 243 networks in conos3.jsonl, how many are NOT covered by weights on all 9 face strata (some lambda_i=1)? -> 227
   ```

6. **Auditoría de las caras frontera `λ_e = 1` en las 243 redes de `conos3.jsonl`:**
   ```bash
   python3 review/gemini/audit_faces3.py
   python3 review/gemini/opt_faces3.py
   ```
   Salidas reales:
   - `audit_faces3.py`:
     ```
     [INFO] Total uncovered (cid, perm, face) checked: 437
     [INFO] Feasible (sA_e=sB_e=0 has K>0, u>0, d>0) pairs: 183
     [INFO] Of those, distinct cid: 114
     [INFO] Random trial hit det<0 & det<0: 0, full Hurwitz: 0
     [RESULT] On boundary faces (l_e=1): found det<0 & det<0 in 0 distinct (cid, face) pairs!
     [RESULT] Full Hurwitz bistable found on face l_e=1: 0!
     ```
   - `opt_faces3.py`:
     ```
     [DONE] Tested 697 (cid, e) pairs across 243 networks in conos3.jsonl. Hits with det J < 0 at both states: 0
     ```

7. **Pruebas adversariales contra `scripts/verifica_conos.py`:**
   ```bash
   python3 review/gemini/attack_verifica_conos.py
   ```
   Salida real:
   ```
   Base entry from conos3.jsonl: id=28, A → 2A; A+B → 0; A+C → 0, entries=2
     [baseline_valid                     ] rc=0 | átomos con certificado de conos correcto: 1 de 1 | casos: 2
     [empty_jsonl                        ] rc=0 | átomos con certificado de conos correcto: 0 de 0 | casos: 0
     [duplicate_id                       ] rc=1 | ... AssertionError
     [missing_one_cone                   ] rc=1 | ... AssertionError: falta un cono
     [dropped_branch_leaf                ] skipped (no multi-leaf cone in entry 0)
     [bogus_leaf_q0_in_cubre             ] rc=1 | ... IndexError: list index out of range
     [flip_ok_inf                        ] rc=1 | ... AssertionError
   Testing bistable planar network id=1 (A → 2A; 2A → 0; A+B → 0) with EMPTY cert list:
     [bistable_planar_empty_certs        ] rc=1 | ... AssertionError: caso frontera sin justificar: [1]
     [duplicate_leaf                     ] rc=0 | átomos con certificado de conos correcto: 1 de 1 | casos: 2
   ```

8. **Búsqueda independiente de contraejemplos de A y C en C++ (`review/gemini/hunt_ce.cpp`):**
   ```bash
   g++ -O3 -std=c++17 -o review/gemini/hunt_ce review/gemini/hunt_ce.cpp
   time review/gemini/hunt_ce review/gemini/atoms.txt review/gemini/bist_ids.txt 5000
   review/gemini/hunt_ce review/gemini/atoms.txt review/gemini/bist_ids.txt 100000
   ```
   Salida real (corrida de 5k: `real 0m3.275s`; corrida de 100k):
   ```
   [CONTROL A] MS detected on 13/22 atoms (100000 trials each)
   [HUNT A] Atom-free networks tested: 1000 (max size seen: 48), MS hits: 0
   [CONTROL C] Bistability detected on 29/30 bistable atoms (200000 trials each)
   [HUNT C] Non-bistable atoms tested: 940 (100000 trials each), Bistable hits: 0
   ```
   (Los átomos no detectados en `CONTROL A` corresponden a redes con `λ_i = 1` en algún estado, como las de dos especies, que el muestreo aleatorio de `λ ∈ ℝ³_{>0}` no golpea.)

9. **Sincronización de catálogos, Lean, apéndice del paper y afirmación F (HiGHS MILP propio + no degeneración exacta):**
   ```bash
   python3 review/gemini/audit_data_sync.py
   python3 review/gemini/audit_max_milp.py
   ```
   Salidas reales (junto con comprobaciones directas sobre `AtomData.lean`, `app_atoms.tex` y `conos.jsonl`):
   - `AtomData.lean` (`atomsP`) vs `catalog/atomos.json`: coincidencia exacta `1292/1292`, `num diffs: 0`.
   - `BistData.lean` vs `catalog/biestables.json`: `len=352 vs 352, exact match = True`.
   - `paper/app_atoms.tex` vs `catalog/atomos.json`: `1292/1292 exact match, diffs=0`; `stars=352, circs=940, stars==bist_ids: True`.
   - Tamaños: `{2: 22, 3: 397, 4: 515, 5: 358}`; 2 especies: `{2: 8, 3: 8}` (16); 3 especies: `{2: 14, 3: 389, 4: 515, 5: 358}` (1 276); biestables: `{2: 10, 3: 78, 4: 154, 5: 110}` (352).
   - Noción (E) minimalidad: `1237` (coincide con el paper).
   - `catalog/pesos.json`: `strata=69, weights=1499` (coincide con el paper).
   - Testigos con algún `y_i = 1`: `20` (`[1, 4, 5, 6, 7, 9, 10, 11, 23, 24, 25, 26, 95, 104, 105, 107, 110, 119, 120, 121]`), exactamente los 16 de dos especies + 110, 119, 120 y 121.
   - `catalog/conos.jsonl`: total `523` átomos (`3132` pares, `3203` casos, `487` deducciones); excluyendo `110, 119, 120, 121`: `519` átomos, `3130` pares, `3201` casos, `487` deducciones (coincide con el texto del paper).
   - No degeneración exacta (fracciones): `1292/1292 ok, fail=[]`.
   - Ejemplo del átomo 14 en el paper (`2A→A+B; B+C→2A`, `k=(10,9)`, `u=(1,4/5,15)`, `d=(9,9/5,6)`, estados `(1,1,1)` y `(1/2,1/6,2)`):
     - `x`: `f=[0,0,0]`, `a1=274/5`, `a2=2346/5`, `a3=189`, `a1*a2-a3=638079/25`, `HUR=True`.
     - `y`: `f=[0,0,0]`, `a1=463/10`, `a2=1401/5`, `a3=297/2`, `a1*a2-a3=320619/25`, `HUR=True`.
   - Afirmación F independiente:
     - `Minimal reversible networks: total=404, by pairs={2: 26, 3: 283, 4: 95}, 2sp=13`.
     - `MILP max directed reactions w/o atoms: status=0 (HiGHS Status 7: Optimal), max=48`.
     - `MILP max reversible pairs w/o atoms: status=0 (HiGHS Status 7: Optimal), max=15`.

### NO ejecuté

- **No compilé Lean 4 localmente** (`elan`, `lake` y `lean` no están instalados en esta máquina). Leer el registro de GitHub Actions `51834249758` **no** equivale a haber compilado Lean uno mismo.
- **No ejecuté CaDiCaL / SAT** (paso `4c` de `reproducir.sh rapido`) porque `cadical` no está instalado.
- **No leí el manuscrito de Lixiviant (2026)** (no se pudo recuperar; solo se vio citado como `[8]` en fragmentos de Peng `arXiv:2610.32739`).
- **No verifiqué con un segundo verificador exacto propio** los 3 132 árboles de `conos.jsonl` ni los 243 de `conos3.jsonl` polinomio por polinomio (sí inspeccioné la lógica de `scripts/verifica_conos.py` línea por línea y lo ataqué con casos adversariales, y para los 519 átomos el registro de Lean `leanchecker` revisó los módulos `V00..V19`).
- **No verifiqué la transcripción de la figura 3 de Joshi y Shiu** contra el PDF original del artículo (solo confirmé que `reproducir.sh rapido` da `11 | iguales: True` con el archivo del repo).

---

## 2. Veredicto por afirmación

| Afirmación | Veredicto | Motivo principal |
|---|---|---|
| **A** (`classification`, 1 292 átomos) | **Correcto con observaciones** | Definiciones (`IsRx`, `mono`, `dl`, `field`, `MS`, `HasAtom`) y enunciado `classification` coinciden exactamente con el reactor y el paper. 0 `sorry`/`admit`/`native_decide`/axiomas propios. 0 contraejemplos en 1 000 redes sin átomos (incl. máx. 48 reacciones, 100k intentos). **Observación:** no se recompiló Lean localmente (solo se revisó el log de CI `51834249758` en `d67bf6a0`, con `lean/` intacto hasta `0f024612`). |
| **B** (`minimal_iff`, `atom_distinct`, `size_table`) | **Correcto con observaciones** | Enunciados y `AtomData.lean` (`1292/1292`) y `app_atoms.tex` (`1292/1292`) verificados. Tamaños `[0, 22, 397, 515, 358, 0]` exactos. Misma salvedad: Lean no recompilado localmente. |
| **C** (`bistable_iff`, 352 / 940) | **Correcto con observaciones** | `Bist.lean`, `Meaning.lean`, `NoBist.lean`, `Atom113.lean`, `Caras.lean` y `NoBistAll.lean` verificados manualmente; `faces_ok` sí cubre formalmente los 9 estratos frontera `λ_e = 1`. Los 352 testigos pasan Routh–Hurwitz exacto en Python independiente; 0 contraejemplos en los 940 átomos no biestables (100k intentos c/u en C++). Observaciones menores sobre redacción del Lema 12 y recuento 519 vs 523 en `conos.jsonl`; Lean no recompilado localmente. |
| **D** (`bistable_two_reactions`, 10 redes) | **Correcto con observaciones** | En `NoBistAtoms.lean:71`, `bistable_two_reactions` demuestra la implicación `→` (si `N.card ≤ 2` y `Bistable N`, entonces es uno de los átomos 13–22 salvo permutación). El recíproco está demostrado para las 10 representantes (`bistable_atoms` + `two_bist`), sin enunciar explícitamente un lema `Bistable.perm` (la invariancia por permutación es inmediata). Lean no recompilado localmente. |
| **E** (251 biestables mínimas de 3 reacciones: 78 + 173, fuera de Lean) | **Correcto con observaciones** | Partición exacta de 892 redes (414 + 173 + 243 + 36 + 26). Las 173 biestables pasan Routh–Hurwitz exacto; las 36 cúbicas pasan álgebra exacta (incluyendo `De > 0` para `b > m/k₁` y `P(m/k₁) < 0`); las 26 planas pasan `det(J(y)-J(x)) ≤ 0` simbólico. **Laguna mayor en la certificación:** `conos3.jsonl` / `verifica_conos.py` no certifican los 9 estratos frontera `λ_e = 1` cuando `e` no es autónoma (227/243 no cubiertas por pesos en las 9 caras; 114 admiten puntos factibles `λ_e = 1`). No hallé contraejemplos (0 en 697 optimizaciones `(id, e)`). |
| **F** (404 reversibles mínimas; máx. 48 / 15) | **Correcto con observaciones** | 404 (`{2: 26, 3: 283, 4: 95}`, 13 de 2 especies) y máximos 48 y 15 confirmados independientemente con HiGHS MILP (`review/gemini/audit_max_milp.py`). Segundo método (SAT/CaDiCaL) no ejecutado por falta de `cadical`. |

---

## 3. Hallazgos

### Hallazgo 1 — MAYOR: Laguna en la exclusión de las caras frontera (`λ_e = 1`) para las 243 redes de tres reacciones de la afirmación E

- **Archivos y líneas:**
  - `scripts/verifica_conos.py:116-124` (solo itera `for k in range(20):` — conos abiertos)
  - `scripts/verifica_conos.py:126-132` (`frontera(N)` solo comprueba el caso en que `E` es un conjunto **autónomo**)
  - `paper/main_es.tex:260` y `paper/main.tex:258` ("243 tienen certificados como los del Lema~\ref{lem:cone}")
- **Por qué es un error/laguna:**
  A diferencia de los 519 átomos en Lean (donde `NoBistAll.lean` y `Caras.lean` sí excluyen formalmente los 9 estratos frontera `λ_e = 1` mediante `faces_ok`), para las 243 redes de `catalog/conos3.jsonl` (afirmación E, **no** en Lean) no hay ningún certificado ni prueba publicada que descarte pares de estados estables con `λ_e = 1` cuando la especie `e` **no** es autónoma (es decir, cuando alguna reacción que cambia `e` usa reactivos fuera de `E`, pero aun así `A_e(λ) = B_e(λ) = 0` se satisface para algún `K > 0`).
  - De las 243 redes en `conos3.jsonl`, **227** no están cubiertas por los pesos de `catalog/pesos.json` en los 9 estratos frontera (`[38, 46, 50, 53, 60, 64, 66, 67, 68]`).
  - De esas 227, **114 redes distintas** (183 pares `(red, cara)`) sí admiten soluciones positivas factibles `(K, u, d > 0)` con `λ_e = 1`.
  - Tampoco hay una prueba de perturbación que extienda `Bad.push` al caso `λ_e = 1` (perturbar `u_e` exige `(J(x)⁻¹)_ee ≠ (J(y)⁻¹)_ee`, lo cual no se comprueba).
- **Evidencia empírica en contra de un contraejemplo real:**
  - `review/gemini/opt_faces3.py` optimizó `max(det J(1,1,1), det J(λ))` en 697 pares `(id, e)` de las 243 redes con `λ_e = 1` y encontró **0 casos** con ambos determinantes negativos.
  - Además, comprobé a mano la red `id=30` (`A → 2A; A+B → 0; A+C → B`) con `b₁ = b₂ = b`: el sistema exige `k₀ - d_A = 2k₁b`, `det J = -(d_B + 2k₁a)(u_A d_C/a - k₁k₂ab)`, y la cuadrática en `a` da por Vieta `a₁ a₂ = u_A d_C / (k₁k₂b)`, de modo que no pueden cumplirse ambos `a_i² < u_A d_C / (k₁k₂b)`. Así que en ese ejemplo el resultado es verdadero, solo que falta la demostración/certificación.
- **Cómo reproducir:**
  ```bash
  python3 review/gemini/audit_bist3.py
  python3 review/gemini/audit_faces3.py
  python3 review/gemini/opt_faces3.py
  ```

### Hallazgo 2 — MENOR: `scripts/verifica_conos.py` acepta un `.jsonl` vacío con código 0 y hojas duplicadas en `cubre()`

- **Archivos y líneas:** `scripts/verifica_conos.py:105-110` y `scripts/verifica_conos.py:135-140`.
- **Por qué es un problema:**
  - Al pasar un archivo vacío, `verifica_conos.py` termina con código `0` e imprime `0 de 0`. En `reproducir.sh` el `grep` externo por `"523 de 523"` / `"243 de 243"` sí detecta el fallo, pero el programa aislado no exige entrada no vacía ni compara contra la lista esperada de IDs.
  - Al duplicar una hoja exacta dentro de un caso, `cubre()` acepta el árbol (no compromete la validez matemática, pero debería ser más estricto).
  - En cambio, los ataques `duplicate_id`, `missing_one_cone`, `bogus_leaf_q0_in_cubre`, `flip_ok_inf` y `bistable_planar_empty_certs` fueron todos rechazados (`rc=1`).
- **Cómo reproducir:** `python3 review/gemini/attack_verifica_conos.py`.

### Hallazgo 3 — MENOR: Redacción incompleta en el Lema 12 del paper

- **Archivos y líneas:** `paper/main_es.tex:233` y `paper/main.tex:231`.
- **Por qué es un problema:**
  El enunciado dice que toda `K` que cumple las desigualdades es combinación no negativa `Σ m_p g_p(λ)` de vectores `g_p` con coordenadas polinomiales, pero:
  1. No define cómo se obtienen y orientan los `g_p` (anular `n-1` formas linealmente independientes y orientar `c_j(g_p) > 0`; para `α_z = 0`, anular las formas excepto `z` y un índice fijo `i₀` con `α_{i₀} ≠ 0`).
  2. No menciona explícitamente la condición de rango `n` (si el rango fuera `< n`, todos los menores `α_j` valdrían 0 y ninguna de las dos ramas aplicaría).
  3. No incluye la demostración en prosa (remite a Lean `chkL_sound, chkTr_sound`).
  El código Lean sí implementa las comprobaciones correctamente; se trata solo de precisión en la redacción del artículo.

### Hallazgo 4 — MENOR: Discrepancia aparente 519 vs 523 en `catalog/conos.jsonl`

- **Archivos y líneas:** `paper/main_es.tex:238`, `paper/main.tex:236`, `reproducir.sh` paso `4b`, `catalog/conos.jsonl`.
- **Por qué es un problema:**
  El paper afirma "519 átomos dan 3 130 pares de red y cono abierto, con 3 201 casos y 487 deducciones", mientras que `reproducir.sh rapido` imprime `523 de 523`. La diferencia exacta son los 4 átomos de especie inerte (`110`, con 2 pares y 2 casos; `119`, `120` y `121`, con 0 pares cada uno), que están en `catalog/conos.jsonl` pero se descartan aparte en Lean mediante `not_bistable_4`. Excluyendo esos 4, el recuento coincide al dígito (`519, 3130, 3201, 487`). Conviene aclararlo en una nota para evitar confusión al lector/auditor.

### Hallazgo 5 — MENOR: Comprobaciones implícitas en `scripts/redes3_cubica.py`

- **Archivos y líneas:** `scripts/redes3_cubica.py:23-32`.
- **Por qué es un problema:**
  1. Para `m > 0`, el script no comprueba explícitamente que `De(b) > 0` en `b > m/k₁` (aunque el argumento algebraico `P(b) = 0` sigue valiendo como identidad polinomial incluso si `De(b) = 0`, explicarlo o verificarlo hace la prueba más transparente).
  2. Tampoco verifica explícitamente que `g[0], g[1], g[2]` sean afines en `(a, c)` ni que `h` contenga `+u_A` (depende implícitamente de la estructura de las reacciones bimoleculares filtradas en la línea 18).
  En nuestra auditoría independiente (`review/gemini/audit_bist3.py`), confirmamos que **las 36 redes** (31 + 5) sí cumplen todas esas condiciones adicionales, incluyendo `De(m/k₁ + t) > 0` manifiesto y `P(m/k₁) < 0` estricto.

### Hallazgo 6 — MENOR: Omisiones menores de redacción en el paper y Lean (`prop:two`, `prop:113`, ES vs EN)

- **`paper/main_es.tex:247-249` y `paper/main.tex:245-247` (Proposición 13):** La demostración es correcta (`G'(b)` y `det J = -(u_A/a)k₂b G'(b)` verificados a mano), pero usa `G(b)` sin definirla explícitamente como `G(b) := f_C(a(b), b, c(b))`.
- **`lean/CSTR3/NoBistAtoms.lean:71-81` (Teorema `prop:two`):** El teorema `bistable_two_reactions` demuestra la dirección `→`; el recíproco con permutaciones de especies solo está implicado por `bistable_atoms` + `two_bist` más la invariancia obvia de `Bistable` bajo permutaciones (no existe un lema explícito `Bistable.perm` en ese archivo).
- **`paper/main_es.tex:55` vs `paper/main.tex:53`:** En español dice `(Resultado~\ref{comp:three}, calculado)` y en inglés `(Computed result~\ref{comp:three})` (diferencia meramente estilística, ambos lo marcan como calculado). Los números, citas y referencias entre ambos idiomas coinciden completamente (salvo el separador de miles `\,` vs `,`).

---

## 4. Revisión a mano de definiciones, enunciados y pruebas solicitadas

1. **`Base.lean`, `Table.lean`, `Core.lean`, `Bist.lean`:**
   - `IsRx`: `size r.1 ≤ 2 ∧ size r.2 ≤ 2 ∧ r.1 ≠ r.2 ∧ ¬(0→1) ∧ ¬(1→0)`. Correcto; `isRx_iff` y `rx_length` fijan exactamente las `90 - 6 = 84` reacciones.
   - `field`: `u i - d i * z i + ∑ r ∈ N, k r * mono z r.1 * dl r i`. Exactamente el campo de acción de masas completamente abierto con tasas `u_i, d_i` independientes para las tres especies.
   - `MS`: pide `k, u, d, x, y > 0`, `x ≠ y`, `field = 0` en ambos. Permite coincidir en una o dos concentraciones, exactamente como dice el paper (`def:ms`).
   - `HasAtom`: `∃ q < nAtoms, ∃ s : Equiv.Perm (Fin 3), ∀ r ∈ atom q, pmr s r ∈ N` (noción R: subconjunto de reacciones salvo permutación de especies).
   - `Bistable`: igual que `MS` más `Stable (jac N k d x)` y `Stable (jac N k d y)`, donde `Stable` exige `w.re < 0` para toda raíz compleja de `det(wI - J) = 0`, y `Meaning.lean` (`jac_hasDerivAt`) demuestra que `jac` es la matriz de derivadas parciales de `field`.
   - `Hur` (`Bist.lean:67-71`): exige `a₁ > 0`, `a₃ > 0`, `a₁a₂ > a₃` (de donde `cubic_roots` deduce `a₂ > 0` y `w.re < 0` para toda raíz compleja). Correcto.
   - `Main.lean`, `Min.lean`, `BistData.lean`, `NoBistAll.lean`: sin hipótesis escondidas ni definiciones vacías. `NoBistAll.lean` usa `Caras.lean` (`faces_ok`) para las 9 caras con algún `λ_i = 1`.

2. **Lema 7 (herencia con `λ_e = 1`, `Feas.lean`):**
   Revisado a mano y coincide con el paper. Cuando `λ_e = 1`, `Feas.mono` primero agrega las reacciones nuevas (incluso si usan `e`) con constante `ε > 0` suficientemente pequeña manteniendo estrictas las 4 desigualdades de las otras dos especies (`i ≠ e`). Luego `ms_of_feas` mueve `λ_e(t) = 1 + t` en `[-τ, τ]` (`τ < 1`), toma `M > max(c/τ, |S|, 0)` y resuelve `M t - A_e(λ(t)) = 0` por valor intermedio. El balance de `e` cierra en `(1,1,1)` (`u_e - d_e + S = 0`) y en `λ(t)` (`-M t + A_e = 0`). Como las otras dos especies tienen `λ_i ≠ 1`, los dos estados son distintos. Correcto.

3. **Lema 8 (lema de los pesos, `Cert.lean`):**
   Revisado a mano. Multiplicando la desigualdad por `K_r > 0` y sumando sobre `r ∈ N`, el lado izquierdo es `∑_i s_i (p_i A_i + q_i B_i) = ∑_i |λ_i - 1| (p_i d_i + q_i u_i)`, estrictamente positivo porque algún `i` con `λ_i ≠ 1` tiene `p_i > 0` o `q_i > 0`, mientras el lado derecho es `≤ 0`. Correcto.

4. **Teorema 10 (un solo reactivo bimolecular, `NoBist.lean`):**
   Revisado a mano. Como `f` es cuadrático, `(J(x) + J(y))(y - x) = 2(f(y) - f(x)) = 0`, así que `det(J(x) + J(y)) = 0`. Si hay a lo sumo un reactivo bimolecular `c`, `R = J(y) - J(x)` tiene rango `≤ 1`, por lo que `s ↦ det(J(x) + s R)` es afín; en `s = 1/2` se anula, luego `det J(x) + det J(y) = 0`. Con tres especies, estabilidad exige `det J < 0` en ambos estados: contradicción. Correcto.

5. **Lema 12 (`Cert`/`Bad`/`Region`):**
   La idea matemática es correcta (si `rk(H_C) = n`, el cono `{K : c_t(K) ≥ 0}` es puntiagudo y sus aristas extremas son exactamente `g_{ij}` para `α_i > 0 > α_j` y `g_z` para `α_z = 0`). Solo faltan las precisiones de redacción anotadas en el Hallazgo 3.

6. **Proposición 13 (átomo 113, `Atom113.lean` y paper):**
   Revisada a mano por completo (`a = u_A/(k₁b - m)`, `c = (u_B/b - d_B)/k₂`, `G'(b) = d_B + d_C u_B/(k₂b²) - k₁ u_A m/(k₁b - m)²`, `det J = -(u_A/a) k₂ b G'(b)`). Si `m ≤ 0`, `G' > 0`. Si `m > 0`, `(k₁b - m)² G'(b)` es estrictamente creciente para `b > m/k₁`, así que `G'` cambia de signo a lo sumo una vez de `−` a `+`; si hay dos ceros, en el menor `G' < 0` y `det J > 0`, no estable. Correcto.

7. **Novedad y Lixiviant (2026):**
   - Busqué `"Reaction-minimal cusps in planar bimolecular mass-action networks"` (Lixiviant, 2026) mediante búsqueda web. No pude acceder al manuscrito completo: solo aparece citado como `[8]` dentro de fragmentos del preprint de Peng (`arXiv:2610.32739`, 2026), donde se menciona que el mecanismo `N0549` coincide con `template 02` de `[8]`. Por su título (*planar*), trata redes de dos especies, no de tres.
   - No encontré ninguna clasificación previa de la multiestacionariedad de redes bimoleculares completamente abiertas con tres especies y reacciones dirigidas (ni de los 1 292 átomos, ni de las 10 redes biestables de dos reacciones en tres especies). Como advierte el propio paper, una búsqueda sin resultados no prueba inexistencia.

---

## 5. Lo que no pude comprobar

- Compilación local de Lean 4 y ejecución local de `AxiomCheck.lean` y `leanchecker` (`elan`/`lean` no instalados).
- Segundo método SAT (`cadical`) para los máximos `48` y `15` de la afirmación F (`cadical` no instalado).
- Contenido completo de Lixiviant (2026) y de los artículos anteriores revisados solo por resumen en la literatura.
- Cotejo visual de la figura 3 de Joshi y Shiu (2013) contra el PDF original.
- Prueba algebraica completa de las 114 redes factibles con `λ_e = 1` en `catalog/conos3.jsonl` (afirmación E).

---

## 6. ¿Está listo para publicar?

**Sí, después de corregir** la siguiente lista:

1. **(Mayor, afirmación E)** Cerrar la laguna de las caras frontera `λ_e = 1` para las 243 redes de `catalog/conos3.jsonl`: o bien añadir certificados de pesos/exclusión para los 9 estratos frontera donde `e` no es autónoma (como `faces_ok` en Lean), o bien demostrar una extensión válida de `Bad.push` para `λ_e = 1`, o bien declarar explícitamente esa limitación en el texto.
2. **(Menor)** Aclarar en el paper por qué `reproducir.sh` imprime `523 de 523` para `catalog/conos.jsonl` mientras el texto dice `519` (los 4 átomos de especie inerte `110, 119, 120, 121`).
3. **(Menor)** Precisar en el enunciado del Lema 12 la definición y orientación de los vectores `g_p` y la condición de rango `n`.
4. **(Menor)** Definir explícitamente `G(b) := f_C(a(b), b, c(b))` en la prueba de la Proposición 13.
5. **(Menor, opcional)** Endurecer `scripts/verifica_conos.py` para que rechace un archivo vacío y hojas duplicadas; verificar explícitamente `De(b > m/k₁) > 0` y afinidad en `scripts/redes3_cubica.py`; añadir `Bistable.perm` para explicitar el recíproco de `bistable_two_reactions`.
6. **(Antes de publicar, externo)** Ejecutar una compilación Lean independiente fuera de la cuenta del autor si se desea respaldo adicional al registro de GitHub Actions `51834249758`, y mantener la nota sobre Lixiviant (2026) como no leído.

---

## Archivos entregados en `review/gemini/`

- `review/gemini/audit_bist3.py` — reconstrucción independiente de las 892 redes, verificación exacta de los 352 + 173 testigos biestables, las 36 cúbicas (incluyendo `De(b > m/k₁)`) y las 75 planas, y detección de las 227 redes sin cobertura de pesos en las 9 caras frontera.
- `review/gemini/audit_faces3.py` — análisis de factibilidad positiva `(K, u, d > 0)` con `λ_e = 1` en las 227 redes no cubiertas (114 distintas factibles, 0 con `det J < 0` en ambos estados por muestreo).
- `review/gemini/opt_faces3.py` — búsqueda numérica (Nelder–Mead) en 697 pares `(id, e)` de las 243 redes de `conos3.jsonl` con `λ_e = 1` (0 impactos con ambos determinantes negativos).
- `review/gemini/attack_verifica_conos.py` — suite adversarial contra `scripts/verifica_conos.py`.
- `review/gemini/audit_data_sync.py` — verificación independiente de tamaños, noción (E), `conos.jsonl`, `pesos.json` y las 404 redes reversibles mínimas.
- `review/gemini/audit_max_milp.py` — verificación independiente de no degeneración exacta (`1292/1292`) y máximos `48` y `15` con HiGHS MILP.
- `review/gemini/hunt_ce.cpp` — buscador independiente en C++ de contraejemplos para A y C (más `atoms.txt` y `bist_ids.txt` generados localmente para su entrada).
