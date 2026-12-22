# CSTR completamente abierto, dos especies, cuatro reacciones reversibles

**Estado: pruebas terminadas y auditoría independiente hecha (correcto con observaciones, ya atendidas); publicado en Zenodo, DOI [10.5281/zenodo.25511463](https://doi.org/10.5281/zenodo.25511463).** La clasificación de las redes **reversibles** está probada en Lean para todos los tamaños: cada uno de los 8 192 conjuntos de reacciones es multiestacionario **si y solo si** contiene una de las 13 redes mínimas, salvo intercambio A↔B (`CSTR.Coverage.classification`). Con reacciones **irreversibles** también: una red es multiestacionaria **si y solo si** contiene uno de los 16 átomos (`classification_dir`), y esos 16 son todas las redes mínimas (`minimal_iff`).

**Por dónde empezar**

| Quiero… | Archivo |
|---|---|
| Leer el resultado | [Español](paper/Campozano_2026_multiestacionariedad_dos_especies_ES.pdf) o [inglés](paper/Campozano_2026_multistationarity_two_species_EN.pdf). DOI [10.5281/zenodo.25511463](https://doi.org/10.5281/zenodo.25511463) |
| Ver la auditoría | `review/gemini_review.md` y `review/respuesta.md` |
| Auditarlo de nuevo | `GUIA-AUDITORIA.md`, después `REVIEW.md` |
| Reproducirlo | `./reproducir.sh` (`rapido`: solo datos; `lean`: solo pruebas) |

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

## F2 en Lean: a lo sumo un estado estacionario

- `TwoTanks.lean`: el argumento de los dos tanques. `unique_of_weights` sirve para redes de cualquier tamaño, con constantes que pueden ser cero.
- `Families.lean`: los pesos de las 7 familias maximales.
- `Unique4.lean`: un enunciado por cada una de las 76 redes de cuatro reacciones, `atmostone_4_<id>`.
- `AllSizes.lean`: `unique_of_not_hasMin` (unicidad en todos los tamaños), `multistationaryR_sw` (simetría A↔B) y `classification` (el "si y solo si").
- `Exchange.lean`, `Unique8.lean`: la primera prueba, de F2a, para la familia 2. Es una segunda prueba independiente de esas 8 redes.

| Reacciones reversibles | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 o más |
|---|---|---|---|---|---|---|---|---|
| Redes de dos especies con a lo sumo un estado | 6 | 33 | 70 | **76** | 46 | 14 | 2 | 0 |

Regenerar: `python3 scripts/f2b_lean.py`. Comparar los 76 enunciados con el catálogo: `python3 scripts/f2b_check.py`.

## F3 en Lean: los 16 átomos son la lista completa

- `DirTables.lean`: las 26 reacciones dirigidas (`dirs`), los 16 átomos (`atoms16`) y los 36 conjuntos maximales sin átomo.
- `DirFamilies.lean`: los pesos de los 20 maximales (salvo A↔B), con el argumento de los dos tanques.
- `DirCover.lean`: todo conjunto sin átomo cabe en uno de los 36. Va por ramas, sin recorrer los 2²⁶ subconjuntos.
- `Inherit.lean`: herencia, `StrongMS.mono`. Se dejan fijos los dos estados y se despejan entrada y salida de un sistema 2×2.
- `DirWitnesses.lean`: testigos reales de los 16 átomos y de sus imágenes al intercambiar A y B.
- `OneSpecies.lean`: con una sola especie y complejos de hasta dos moléculas hay a lo sumo un estado.
- `DirAll.lean`: `classification_dir`, `atoms_minimal`, `minimal_iff`, `atoms_species` y `reversible_minimal` (con cuatro o más reacciones reversibles no aparece ninguna red mínima nueva).

Regenerar: `python3 scripts/f3_lean.py`. Comprobación aparte, sin el generador: `python3 scripts/f3_check.py`.

## F4 en Lean

- `Jacobian.lean`: `jacR_hasDerivAt`, cada entrada de `jacR` es la derivada parcial del campo en el sentido de Mathlib; `classification_nondeg`, el "si y solo si" reversible con estados no degenerados.
- `SizeTable.lean`: `size_table`, los conteos de todos los tamaños (4 220 redes = 3 973 + 247).

## Clasificación de las 370 redes

**Pregunta.** ¿Qué redes bimoleculares completamente abiertas con cuatro reacciones reversibles sobre dos especies pueden tener dos o más estados estacionarios positivos (acción de masas)? Continúa `../cstr-multistationarity/` (Campozano, 2026, [doi:10.5281/zenodo.24974170](https://doi.org/10.5281/zenodo.24974170)).

**Autor:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090).

| Clase (salvo intercambio A↔B) | Redes | Cómo se obtuvo en F0 (hoy todo está en Lean, salvo la etiqueta «inyectiva») |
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
