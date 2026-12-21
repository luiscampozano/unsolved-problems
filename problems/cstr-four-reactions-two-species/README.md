# CSTR completamente abierto, dos especies, cuatro reacciones reversibles

**Estado: F1 y F2a terminadas.** Las redes multiestacionarias están probadas en Lean, y también la unicidad de las 8 redes que F0 dejó abiertas (`lean/CSTR/Unique8.lean`, a partir de `Exchange.lean`). La unicidad de las demás (F2b) y la completitud de los 16 átomos siguen **[NO VERIFICADO]** en Lean (F2 y F3; hoy solo Z3).

**Alcance (aprobado por Luis el 21-dic-2026):** las 370 redes de cuatro reacciones, todos los tamaños de 1 a 13 y la lista completa de 16 átomos de dos especies.

## F1 en Lean (`lean/`)

| Reacciones reversibles | Redes de dos especies | Multiestacionarias, con testigo propio en Lean |
|---|---|---|
| 2 | 42 | 9 |
| 3 | 151 | 81 |
| **4** | **370** | **294** |
| 5 | 661 | 615 |
| 6 | 878 | 864 |
| 7 | 878 | 876 |
| 8 | 661 | 661 |
| 9 | 370 | 370 |
| 10 | 151 | 151 |
| 11 | 43 | 43 |
| 12 | 8 | 8 |
| 13 | 1 | 1 |
| **Total 2–13** | **4 214** | **3 973** |

- `W<r>_<j>.lean`: un teorema por red, `NondegMultistationary` (dos estados positivos distintos con las mismas constantes, ambos no degenerados).
- `AtomsDir.lean`: lo mismo para los 16 átomos con reacciones irreversibles.
- `Coverage.lean`, `Size<r>.lean`: las 13 reacciones, el conteo de redes y la prueba de que la lista de testigos no deja ninguna fuera.
- `All.lean`, `multistationary_of_hasMin`: todo conjunto de reacciones que contiene una de las 13 redes mínimas es multiestacionario, salvo intercambio A↔B.
- `AxiomCheck.lean`: falla si aparece algún axioma fuera de `propext`, `Classical.choice` y `Quot.sound`.

Compilar: `cd lean && lake exe cache get && lake build && lake env lean AxiomCheck.lean`.

Regenerar: `python3 scripts/f1_witnesses.py 4 && python3 scripts/f1_lean.py && python3 scripts/f1_coverage.py`.

## Clasificación de las 370 redes

**Pregunta.** ¿Qué redes bimoleculares completamente abiertas con cuatro reacciones reversibles sobre dos especies pueden tener dos o más estados estacionarios positivos (acción de masas)? Continúa `../cstr-multistationarity/` (Campozano, 2026, [doi:10.5281/zenodo.24974170](https://doi.org/10.5281/zenodo.24974170)).

**Autor:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090).

| Clase (salvo intercambio A↔B) | Redes | Cómo se sabe hoy |
|---|---|---|
| Total | **370** (715 conjuntos) | enumeración y lema de Burnside |
| Multiestacionarias, heredadas de 2 o 3 reacciones | **294** | testigo racional exacto y no degenerado propio de cada una, comprobado con dos programas |
| A lo sumo un estado, inyectivas | **6** | criterio de Craciun–Feinberg |
| A lo sumo un estado, no inyectivas | **70** | Z3 (los 4 casos de signo de cada una son imposibles) |
| Multiestacionarias nuevas (no heredadas) | **0** | consecuencia de lo anterior |

Reproducir (desde esta carpeta, unos 5 minutos; requiere numpy, scipy, sympy y z3-solver):

    python3 scripts/enumerate_r.py 4 2 catalog/networks_r4_n2.json
    python3 scripts/f0_classify.py
    python3 scripts/f0_witnesses.py && python3 scripts/f0_check.py
    python3 scripts/f0_open.py 4 3 60
    python3 scripts/f0_maximal.py
    python3 scripts/f0_allsizes.py
    python3 scripts/f0_certs7.py 1 2 3 4 && python3 scripts/f0_certs7kk.py 2,1 3,1 2,2 && python3 scripts/f0_cover.py
    python3 scripts/f0_certs70.py 8 2,1 3,1 2,2
    python3 scripts/f0_split.py 6 2,0 3,0 2,1

Tablero: `TABLERO.md`. Literatura: `LITERATURA.md`. Diario: `../../journal/2026-12-21-cstr-4r2s.md`.
