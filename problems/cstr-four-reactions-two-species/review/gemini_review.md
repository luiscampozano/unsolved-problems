# Auditoría independiente — `cstr-four-reactions-two-species`

- **Encarga:** Ing. Luis Campozano, MBA (ESPOL)
- **Rama auditada:** `claude-code/cstr-4r2s`
- **Commit revisado:** `c2f6ed0ca1e647a2d1b0d0169df5683a8a3ed3ad` (los cambios respecto a `8d22e004`, commit de la corrida `50938202945` de GitHub Actions, solo tocan `journal/2026-12-21-cstr-4r2s.md`, `GUIA-AUDITORIA.md` y `TABLERO.md`: 39 inserciones y 4 borrados)
- **Rama de auditoría:** `antigravity/auditoria-cstr-2especies` (solo contiene `review/gemini_review.md` y `review/audit_independent.py`)
- **Fecha y hora de Ecuador:** 2026-12-21, 21:20 ECT (`America/Guayaquil`, UTC−5)
- **Modelo usado:** Gemini Helium (nombre indicado en el encargo; el identificador interno de versión no está expuesto en este entorno)
- **Veredicto:** **CORRECTO CON OBSERVACIONES**

---

## Resumen ejecutivo

No se encontró **ningún error matemático, lógico ni de formalización** en la afirmación principal ni en las definiciones o enunciados de Lean 4:

- Las definiciones en Lean (`mono`, `cx`, `fieldR`, `MultistationaryR`, `dirs`, `atoms16`, `HasAtom`, `StrongMS`, `dm`, `jacR`, `detR`) representan exactamente el reactor continuo de tanque agitado (CSTR) completamente abierto con cinética de acción de masas, entrada y salida positivas de las dos especies `A` y `B`, y las 26 reacciones dirigidas (13 pares reversibles) entre complejos de hasta dos moléculas sin las 4 de flujo.
- Los teoremas principales de Lean coinciden con lo que enuncia el artículo (`main_es.tex` y `main.tex`). No hay `sorry`, `admit`, `native_decide` ni axiomas propios; solo se usan `[propext, Quot.sound, Classical.choice]`.
- Se comprobaron a mano la identidad de los dos tanques (Sección 4), la herencia algebraica (Sección 5), la unicidad con una especie (Sección 6) y el ejemplo no biestable de la Sección 2.1.
- Con código propio (`review/audit_independent.py`, sin importar `scripts/`) se recalcularon todos los conteos por tamaño, las 13 redes mínimas reversibles, las 7 familias reversibles maximales, los 36 conjuntos maximales dirigidos sin átomo (algoritmo de Berge), los 27.659 nodos del árbol de cobertura, los 32 testigos de `DirWitnesses.lean`, 64 pruebas exactas de herencia con `Fraction` (incluyendo los 16 átomos embebidos en la red completa de 26 reacciones) y 10.800 intentos directos de refutación sobre los 36 conjuntos maximales (0 contraejemplos).
- **Pendiente de Peng (`arXiv:2610.32739`) cerrado:** se descargó la fuente oficial de arXiv (`main.tex` y `paper/generated/mechanisms.tex`, autor **Bo Peng**). Se confirmó que en su clase **todas las especies entran y salen**, y que las **27 redes de `scripts/peng_check.py` coinciden fila por fila** (incluso sin intercambio de `A` y `B`) con la Tabla 1 de Peng; las 27 contienen un átomo de dos reacciones (átomos 2–8).

Todas las observaciones encontradas son de **gravedad baja** (bibliografía, metadatos de redacción y notas pendientes ahora cerrables); ninguna afecta la validez del resultado.

---

## Qué ejecuté y qué no

**Sí ejecutado localmente (en la VM Linux, Python 3.12.16, 4 vCPU, 15 GiB RAM, 85 GB disco libre):**
1. Lectura manual completa de `GUIA-AUDITORIA.md`, `REVIEW.md`, `LITERATURA.md`, `AxiomCheck.lean`, `CSTR.lean`, `Basic.lean`, `Field.lean`, `Nondeg.lean`, `TwoTanks.lean`, `OneSpecies.lean`, `Coverage.lean`, `AllSizes.lean`, `Inherit.lean`, `DirTables.lean`, `DirCover.lean`, `DirAll.lean`, `Jacobian.lean`, `SizeTable.lean`, `main_es.tex`, `main.tex`, `app_atoms_es.tex`, `app_maximal_es.tex`, `scripts/peng_check.py`, `reproducir.sh`, y lectura parcial de `Families.lean`, `DirFamilies.lean` y `DirWitnesses.lean`.
2. Ejecución de `./reproducir.sh rapido` (con venv temporal con `requirements.txt`): **exit 0**, `== Todo correcto (rapido)`.
3. Ejecución de código propio independiente (`review/audit_independent.py`, solo librería estándar de Python): **todas las comprobaciones pasaron**.
4. Conteo propio del árbol de cobertura (`cov_all`): `27.659` nodos, profundidad máxima `16`, resultado `True`.
5. Cotejo por script propio de: Tabla 1 (`tab:atoms`) vs `atoms16`, Teorema 3 vs `minimal13`, Tabla 4 (`tab:families`) vs `maximal7` y pesos de Tabla 3, Apéndice B (`app_maximal*`) vs `max36` y pesos de Tabla 3, Apéndice A (`app_atoms*`) vs `DirWitnesses.lean`.
6. Descarga de la fuente oficial de Bo Peng (`arXiv:2610.32739`) en carpeta temporal fuera del repo y cotejo fila por fila de `paper/generated/mechanisms.tex` contra `scripts/peng_check.py` y `atoms16`, además de lectura de `main.tex` y `anc/data/classification_summary.json` de Peng.
7. Búsqueda en la web de las 14 referencias bibliográficas del paper y verificación del DOI de Zenodo `10.5281/zenodo.24974170` vía `curl` contra la API de Zenodo.
8. Comparación automatizada de `main_es.tex` vs `main.tex`, `app_atoms_es.tex` vs `app_atoms.tex` y `app_maximal_es.tex` vs `app_maximal.tex`.
9. Conteo de módulos y líneas de Lean (`71` módulos en `CSTR/` + `CSTR.lean` = `72`, `26.706` líneas), búsqueda de palabras prohibidas (`sorry`, `admit`, `native_decide`, `axiom`: **ninguna**), `scripts/f4_orphans.py` (`72` módulos alcanzados, `0` huérfanos) y conteo de teoremas en `W*.lean` (`3.973`).
10. Instalación de `elan` y `leanprover/lean4:v4.33.1`, ejecución de `./reproducir.sh lean` (descarga de caché de Mathlib y compilación completa de los `71` módulos de `CSTR/` más `CSTR.olean` sin errores; el envoltorio del comando cortó su pipe a los ~10 min, pero `lake build` terminó completamente los `71` `.olean` + `CSTR.olean`).
11. Ejecución local de `lake env lean AxiomCheck.lean`: **exit 0**, `CSTR: 8721 constants, 4303 named theorems; 25638 constants visited; axioms [propext, Quot.sound, Classical.choice]`.
12. Ejecución local de `lake env leanchecker` sobre los 11 módulos del núcleo: **exit 0** en todos (`CSTR.DirCover`, `CSTR.AllSizes`, `CSTR.DirAll`, `CSTR.DirFamilies`, `CSTR.DirTables`, `CSTR.DirWitnesses`, `CSTR.Jacobian`, `CSTR.SizeTable`, `CSTR.Inherit`, `CSTR.TwoTanks`, `CSTR.OneSpecies`).
13. Consulta (sin lanzar corridas nuevas) de la corrida `50938202945` de GitHub Actions vía `gh run view 50938202945` (`conclusion: success`, `head_sha: 8d22e0045b5a96e018bd1bb3b338f6fd754d7b0d`, `data` en 45 s, `lean` en 19 m 6 s, 71/71 módulos revisados por `leanchecker`).

**NO ejecutado localmente (o verificado solo en parte):**
- No se volvió a pasar `leanchecker` localmente sobre los 60 módulos restantes (`W*.lean`, `Size*.lean`, etc.); en esos 60 módulos nos apoyamos en la compilación local exitosa (`lake build` + `AxiomCheck.lean`) y en el registro completo de la corrida `50938202945` de GitHub Actions (donde sí pasaron los `71/71` módulos).
- No se inspeccionaron visualmente página por página los archivos compilados `paper/main_es.pdf` y `paper/main.pdf` (no estaba instalado `pdfinfo` ni se renderizaron imágenes); la auditoría del texto se hizo sobre los fuentes `.tex`.
- No se leyeron completos los textos de los trabajos previos citados (excepto `arXiv:2610.32739` de Bo Peng, leído completo desde su fuente en arXiv). Tampoco se verificó directamente el manuscrito externo `Lixiviant (2026)` citado por Peng.
- No se ejecutó `scripts/peng_check.py` directamente con el Python del sistema (sí se ejecutó dentro de `./reproducir.sh rapido` con el venv, y además se cotejó con la fuente oficial de arXiv mediante código propio).

---

## Tabla de afirmaciones revisadas

| # | Afirmación | Dónde está | Resultado | Cómo se comprobó |
|---|---|---|---|---|
| 1 | `F.mono` y `fieldR` modelan el CSTR completamente abierto con cinética de acción de masas (`u_i - d_i x_i + Σ k_e x^{a_e} (b_{e,i} - a_{e,i})`) con `u_i, d_i, k_e > 0` para ambas especies. | `Field.lean:21`, `AllSizes.lean:20-29` | correcta | Lectura manual línea por línea de `mono`, `cx`, `fieldR`, `MultistationaryR`. |
| 2 | `dirs` contiene exactamente las 26 reacciones dirigidas entre complejos distintos de hasta 2 moléculas excluyendo las 4 de flujo (`0→A`, `0→B`, `A→0`, `B→0`), y `pairs` los 13 pares reversibles. | `Coverage.lean:14-29`, `DirTables.lean:15`, `DirAll.lean:24-26` | correcta | Lectura manual + reconstrucción independiente desde cero en `review/audit_independent.py` + `dirs_complete` y `pairs_complete` en Lean. |
| 3 | `classification_dir` afirma que una red dirigida (sin repetidos, en `dirs`) es multiestacionaria si y solo si contiene uno de los 16 átomos salvo intercambio de `A` y `B`. | `DirAll.lean:75`, `main_es.tex:85-87` | correcta | Comparación directa de hipótesis y conclusión; coincide con Teorema 1 (y `multistationary_iff_strong` añade la no degeneración). |
| 4 | Los 16 átomos de `atoms16` coinciden con la Tabla 1 del paper y con los 32 testigos de `DirWitnesses.lean`. | `DirTables.lean:34-50`, `main_es.tex:89-107`, `app_atoms_es.tex` | correcta | Script propio comparó los 16 conjuntos de reacciones y sus pares de estados estacionarios; los 32 testigos verificados exactamente en `Fraction` (`f=0`, `det≠0`, `x_i≠y_i`). |
| 5 | `atoms_minimal` y `minimal_iff` establecen que los 16 átomos y sus imágenes bajo `A↔B` son exactamente las redes mínimas por eliminación de reacciones. | `DirAll.lean:101-140`, `main_es.tex:109-111` | correcta | Lectura manual de ambos enunciados; usa `rx.Perm` para ignorar el orden de la lista. |
| 6 | `unique_keep` y `atoms_species` demuestran que quitar una especie deja a lo sumo un estado estacionario positivo (y la prueba de Sección 6 es correcta). | `OneSpecies.lean:13-45`, `DirAll.lean:147-158`, `main_es.tex:233` | correcta | Prueba rehecha a mano (`y f(x) - x f(y) = (y-x)(c_0 - c_2 xy) = 0`, `c_0 > 0`, `c_2 ≤ 0`). Observación menor: `keep` no elimina duplicados, pero fijar `k=(k₁+k₂)/2` cubre constantes distintas. |
| 7 | La definición de átomo del paper coincide con la de Joshi y Shiu (2013). | `main_es.tex:67`, `DirAll.lean` | correcta | Cotejado con `arXiv:1108.5238v2` (Definición 2.2 y Sección 5). Los 16 átomos son no degenerados y mínimos por eliminación de reacciones y de especies. |
| 8 | `classification`, `classification_nondeg` y `reversible_minimal` clasifican los 8.192 conjuntos reversibles con 13 redes mínimas (9 de tamaño 2 y 4 de tamaño 3). | `AllSizes.lean:254`, `Jacobian.lean:54`, `DirAll.lean:164-173`, `main_es.tex:113-124` | correcta | Lectura manual + cotejo por script propio de las 13 redes del Teorema 3 contra `minimal13` + recomputación independiente de la anticadena reversible desde `atoms32` (exacto). |
| 9 | La tabla de tamaños (`size_table` y Tabla 2): 370 = 294 + 76 para `r=4`, total 4.220 = 3.973 + 247, y con `r≥8` todas son multiestacionarias. | `SizeTable.lean:15-17`, `main_es.tex:126-139` | correcta | Recalculado de cero sobre las 8.192 máscaras en `review/audit_independent.py`; coincide fila por fila. |
| 10 | La identidad de los dos tanques (`no_second_state`), el caso completo de la Sección 4, los factores de la familia 2 y los 3 factores nuevos de suma de cuadrados son correctos. | `TwoTanks.lean:26-78`, `Families.lean:155,161`, `DirFamilies.lean:14,18,22`, `main_es.tex:145-208` | correcta | Álgebra rehecha a mano + `grep` en `Families.lean` y `DirFamilies.lean` + evaluación de los pesos de Tabla 3 en 87 puntos `(λ, μ)` para Tabla 4 y Apéndice B. |
| 11 | Los 36 conjuntos maximales dirigidos sin átomo (20 órbitas salvo `A↔B`) son exactos, y el árbol de cobertura tiene 27.659 nodos. | `DirTables.lean:57-58`, `DirCover.lean:13-44`, `main_es.tex:208-210` | correcta | Recalculados desde cero con algoritmo de Berge (hitting sets mínimos) → exactos los mismos 36. Árbol recorrido en Python → `27.659` nodos, profundidad `16`. |
| 12 | No existe red sin átomo con dos estados estacionarios positivos (búsqueda adversarial). | `DirAll.lean:41`, `max36` | correcta | `10.800` pruebas exactas `(x, y, k)` en `Fraction` sobre los 36 maximales (resolviendo `u, d` lineales): `0` contraejemplos. |
| 13 | El teorema de herencia `StrongMS.mono` (reajuste de válvulas) es correcto y coincide con el Teorema 4 del paper. | `Inherit.lean:86-137`, `main_es.tex:216-225` | correcta | Prueba rehecha a mano + verificación numérica exacta en `Fraction` sobre `64/64` superconjuntos aleatorios (incluyendo los 16 átomos embebidos en la red completa de 26 reacciones). |
| 14 | `jacR` es la matriz jacobiana real de `fieldR` (`jacR_hasDerivAt`). | `Inherit.lean:17-26`, `Jacobian.lean:35-44`, `main_es.tex:254` | correcta | Lectura manual de `dm`, `jacR` y el enunciado de `jacR_hasDerivAt` (usa `HasDerivAt` de Mathlib sobre `Function.update`). |
| 15 | El ejemplo de la Sección 2.1 (`A → A+B; 2B → A`, `k=(17, 3/2)`, `u=(1,1)`, `d=(7,3)`) tiene dos estados `(1, 2)` y `(5/3, 8/3)`, trazas negativas, determinantes `3` y `-3`, y nunca es biestable. | `main_es.tex:75-79`, `main.tex:72-76` | correcta | Rehecho a mano y verificado con `Fraction`: `tr=-22, det=3` en `(1,2)`; `tr=-26, det=-3` en `(5/3, 8/3)`; identidad `φ'(b) = -det(Df)/d_A` demostrada a mano y comprobada en 50 parámetros exactos aleatorios. |
| 16 | En Peng (`arXiv:2610.32739`), la clase tiene 681 redes, todas las especies entran y salen, 129 contienen un átomo, y las 27 redes de `scripts/peng_check.py` coinciden con su Tabla 1 y contienen un átomo. | `scripts/peng_check.py`, `main_es.tex:81`, `LITERATURA.md:21-33` | correcta | Descargada fuente oficial de arXiv (`main.tex`, `paper/generated/mechanisms.tex`). Confirmado flujo obligatorio `a, b, k_j, ρ > 0`. Coincidencia exacta 27/27 fila por fila (incluso sin swap). Conteo propio: 681 (incl. vacía), 129 con átomo. |
| 17 | Tamaño del desarrollo en Lean (Tabla Sección 7): 72 módulos, 26.706 líneas, 4.303 teoremas/lemas con nombre, 3.973 testigos reversibles; 0 `sorry`/`native_decide`/axiomas propios; solo axiomas estándar. | `main_es.tex:258-271`, `AxiomCheck.lean` | correcta | Conteo local exacto (`71+1=72`, `26.706` líneas, `3.973` `^theorem` en `W*.lean`), `grep` limpio, `AxiomCheck.lean` local (`4303 named theorems`, solo `[propext, Quot.sound, Classical.choice]`). |
| 18 | Las 14 referencias bibliográficas existen y sus DOIs/enlaces corresponden. | `main_es.tex:299-329`, `main.tex:296-326` | dudosa | Todas existen y sus DOIs/arXiv corresponden, pero **`T. Yao` es incorrecto** (el autor es **Shenghao Yao**, `S. Yao`) y faltan datos menores (`Bo Peng`, páginas en `JoshiOne`, vol./pág. en `TangXu`, versión publicada de `YaoSadeghimaneshEngland`). |
| 19 | Las versiones en español e inglés (`main_es.tex`/`main.tex`, `app_atoms*`, `app_maximal*`) dicen lo mismo con los mismos números. | `paper/*.tex` | correcta | Comparación por script de todos los números, `\cite`, `\label`, `\ref`, `\lean`, `equation`, `gather*` y DOIs/arXiv. Solo diferencias de formato (`4{,}5` vs `4.5`) y orden natural de oración. |
| 20 | La afirmación de novedad es razonable tras búsqueda bibliográfica. | `main_es.tex:53`, `main_es.tex:280` | dudosa | No apareció ninguna clasificación previa de todas las redes bimoleculares completamente abiertas con 2 especies / 4 reacciones reversibles; sin embargo, existen trabajos cercanos recientes no citados (`Banaji–Boros–Hofbauer 2024`, `Lixiviant 2026` citado por Peng). |

**Totales de la tabla de afirmaciones revisadas (20 afirmaciones):**
- **correcta:** 18
- **dudosa:** 2 (#18 bibliografía con inicial incorrecta `T. Yao` y datos incompletos; #20 novedad con dos trabajos cercanos no citados)
- **incorrecta:** 0

---

## Tabla de hallazgos

| Archivo | Línea | Gravedad | Descripción | Cómo reproducirlo |
|---|---|---|---|---|
| `paper/main_es.tex`, `paper/main.tex` | 325 (ES), 322 (EN) | baja | Error en inicial del primer autor: dice `T.~Yao` en `YaoSadeghimaneshEngland`, pero el autor de `arXiv:2407.01760` es **Shenghao Yao** (`S.~Yao`). Además ya tiene versión publicada: *Bull. Math. Biol.* 87, art. 176 (2025), `doi:10.1007/s11538-025-01537-8`. | Consultar `https://arxiv.org/abs/2407.01760`. |
| `paper/main_es.tex`, `paper/main.tex` | 321 (ES), 318 (EN) | baja | En la cita `Peng` falta la inicial/nombre del autor (**Bo Peng**). | Revisar `arXiv:2610.32739` (`author`: `Bo Peng`, ShanghaiTech University). |
| `paper/main_es.tex`, `paper/main.tex` | 81, 280 (ES); 78, 277 (EN) | baja | Marcas `\pending{...}` y frase "No leímos el texto completo de \cite{Peng}" que ya se pueden cerrar tras esta auditoría (la Tabla 1 y las condiciones de flujo quedaron verificadas). | Cotejar `scripts/peng_check.py` con `paper/generated/mechanisms.tex` de `arXiv:2610.32739`. |
| `paper/main_es.tex`, `paper/main.tex` | 307, 323 (ES); 304, 320 (EN) | baja | Datos bibliográficos incompletos: en `JoshiOne` faltan páginas (`6931--6945`, como cita Peng ref. [1]); en `TangXu` faltan volumen y páginas (confirmado que el DOI `10.1137/20M1358761` existe). | Verificar `10.1137/20M1358761` y la ref. [1] de `arXiv:2610.32739`. |
| `paper/main_es.tex`, `paper/main.tex` | 285 (ES), 282 (EN) | baja | La sección de contribuciones nombra a `Gemini Hydrogen` como auditor; esta auditoría se realizó como `Gemini Helium` (y sigue teniendo `\pending{Resultado de la auditoría: pendiente...}`). | Leer la línea 285 de `paper/main_es.tex`. |
| `paper/main_es.tex`, `paper/main.tex` | 45, 53 (ES); 42, 50 (EN) | baja | Faltan dos trabajos cercanos recientes en la discusión de literatura: Banaji, Boros y Hofbauer (2024), *Nonlinear Dynamics* 112, 21425–21448 (`doi:10.1007/s11071-024-10068-1`), y *Lixiviant* (2026), citado por Peng (`arXiv:2610.32739`). Ninguno invalida la novedad declarada para redes completamente abiertas de dos especies. | Revisar referencias [3] y [8] de `arXiv:2610.32739`. |
| `paper/main_es.tex`, `paper/main.tex` | 113–122 (ES), 110–119 (EN) | baja | El enunciado del Teorema 3 (`thm:rev`) etiqueta `\lean{classification\_nondeg}`, pero el texto no menciona explícitamente "no degenerada" (a diferencia del Teorema 1). | Comparar `thm:dir` y `thm:rev`. |
| `paper/main_es.tex`, `paper/main.tex` | 161 (ES), 158 (EN) | baja | Se escribe "para cada `(λ, μ) ≠ (1, 1)`" omitiendo explícitamente `λ > 0, μ > 0` (implícito porque `x, y ∈ ℝ²_{>0}`). | Leer la línea 161 de `paper/main_es.tex`. |
| `paper/main_es.tex`, `paper/main.tex` | 217 (ES), 214 (EN) | baja | En el Teorema 4 (`thm:inherit`), la conclusión omite repetir la palabra "positivos" para `x` e `y` (aunque son los mismos `x, y` positivos de la hipótesis y `StrongMS` los conserva). | Comparar con `Inherit.lean:86`. |
| `lean/CSTR/DirAll.lean` | 147–158 | baja | En `unique_keep`, `keep i rx` no aplica `eraseDups`, así que `k : ℕ × ℕ → ℝ` asigna la misma constante a reacciones distintas que colapsen al mismo par `(a_i, b_i)` (sin pérdida de generalidad, pues basta elegir el promedio `(k₁+k₂)/2`, y el propio `REVIEW.md` ya lo anota). | Revisar el átomo 14 (`A+B→2A` y `A→2A` al proyectar a `A`). |

---

## Lo que NO pude comprobar

1. **`leanchecker` local sobre los 60 módulos no centrales** (`W*.lean`, `Size*.lean`, etc.): solo se corrió localmente sobre los 11 módulos del núcleo (`DirCover`, `AllSizes`, `Dir*`, `Jacobian`, `SizeTable`, `Inherit`, `TwoTanks`, `OneSpecies`); para los otros 60 módulos nos apoyamos en la compilación local exitosa (`lake build` + `AxiomCheck.lean`) y en la corrida `50938202945` de GitHub Actions (`71/71` módulos en `leanchecker`).
2. **Inspección visual de los PDFs** (`paper/main_es.pdf` y `paper/main.pdf`): no había `pdfinfo` ni herramientas de renderizado PDF instaladas para verificar saltos de página, márgenes o tablas cortadas; se auditaron los archivos `.tex` fuente.
3. **Manuscrito externo `Lixiviant (2026)`** citado por Peng (`https://lixiviant.ai/publications/reaction-minimal-cusps-planar-bimolecular/`): no se consultó directamente; solo se vio citado en `arXiv:2610.32739`.
4. **Texto completo de las demás referencias bibliográficas** (salvo `arXiv:2610.32739` de Bo Peng, que sí se descargó y leyó completo, y los extractos de `arXiv:1108.5238v2` de Joshi y Shiu).
5. **Búsqueda exhaustiva de literatura no indexada** (tesis, reportes internos o preprints muy recientes de finales de 2026): solo se hizo búsqueda web estándar.
