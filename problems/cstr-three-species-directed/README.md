# CSTR completamente abierto, tres especies, reacciones dirigidas

**Estado (25-dic-2026): clasificación demostrada en Lean para cualquier número de reacciones (meta C). Revisado por Gemini Helium (Antigravity, esfuerzo alto) en dos rondas (`review/`). DOI [10.5281/zenodo.25643868](https://doi.org/10.5281/zenodo.25643868).**

**Segundo trabajo (26-dic-2026): redes biestables mínimas.** Hay 251 con tres reacciones (demostrado en Lean) y 6 921 con cuatro (que lo son, demostrado en Lean; que no hay más, calculado). Paper en `paper-biestabilidad/`, sin publicar. Auditoría de Gemini Helium: sin hallazgos críticos ni mayores; las seis observaciones menores están corregidas (`review/`). Falta el DOI.

> Una red bimolecular completamente abierta con tres especies puede tener dos o más estados estacionarios positivos **si y solo si** contiene uno de **1 292 átomos**, salvo permutación de A, B y C. Hay 22 átomos de dos reacciones, 397 de tres, 515 de cuatro y 358 de cinco.

"Contiene" quiere decir aquí **quitar reacciones** (noción R). Con la noción de red incrustada (quitar también especies, noción E) quedan 1 237.

## Por dónde empezar

| Quiero… | Archivo |
|---|---|
| Leer el resultado | `paper/Campozano_2026_multiestacionariedad_tres_especies_ES.pdf` o `paper/Campozano_2026_multistationarity_three_species_EN.pdf` |
| Auditarlo | `GUIA-AUDITORIA.md`, después `REVIEW.md` |
| Leer el segundo trabajo: redes biestables mínimas de tres y cuatro reacciones (DOI [10.5281/zenodo.25661983](https://doi.org/10.5281/zenodo.25661983)) | `paper-biestabilidad/Campozano_2026_biestabilidad_tres_especies_ES.pdf` o `paper-biestabilidad/Campozano_2026_bistability_three_species_EN.pdf` |
| Ver sus resultados en una página | `RESULTADOS-BIESTABILIDAD.md` |
| Auditar el segundo trabajo | `GUIA-AUDITORIA-BIESTABILIDAD.md` |
| Reproducirlo | `./reproducir.sh` (`rapido`: datos; `lean`: pruebas) |
| Ver la lista | `catalog/atomos.json` |
| Ver cómo se hizo | `../../journal/2026-12-25-cstr-tres-especies.md` |

## Qué está demostrado, qué calculado y qué no se sabe

| Afirmación | Nivel | Dónde |
|---|---|---|
| Multiestacionaria ⇔ contiene uno de los 1 292 átomos, con cualquier número de reacciones | **Demostrado en Lean** | `classification` |
| Son exactamente las redes mínimas; no hay dos equivalentes; 22, 397, 515 y 358 | **Demostrado en Lean** | `minimal_iff`, `atom_distinct`, `size_table` |
| Agregar reacciones conserva la multiestacionariedad, también con concentraciones iguales | **Demostrado en Lean** | `ms_of_feas`, `Feas.mono`, `MS.mono` |
| Exactamente 352 átomos son biestables (10, 78, 154 y 110 con 2, 3, 4 y 5 reacciones); los otros 940 no lo son | **Demostrado en Lean** | `bistable_iff`, `bist_sizes` |
| Con un solo reactivo bimolecular no hay biestabilidad; descarta 416 átomos | **Demostrado en Lean** | `not_bistable_of_one_source`, `not_bistable_atoms` |
| Con dos reacciones, son biestables exactamente 10 redes, salvo permutación | **Demostrado en Lean** | `bistable_two_iff` |
| Con tres reacciones hay exactamente 251 redes biestables mínimas (78 átomos y otras 173); con esto quedan todas las redes biestables de hasta tres reacciones | **Demostrado en Lean** | `bistable_three_iff`, `minimal_three_iff`, `min3_count`, `min3_distinct` |
| Dos estados con determinante negativo pueden hacerse distintos en todas las especies, salvo una autónoma (reemplaza al Lema 14 del paper) | **Demostrado en Lean** | `KB.uncoincide` |
| Todos los átomos son no degenerados | **Calculado** con fracciones exactas | `scripts/verifica.py` |
| 404 redes reversibles mínimas: 26, 283 y 95 con 2, 3 y 4 pares | **Calculado**, dos programas | `scripts/corolarios.py`, `scripts/verifica.py` |
| Sin átomos hay a lo sumo 48 reacciones, o 15 pares reversibles | **Calculado** con dos métodos (programación entera y SAT) | `scripts/corolarios.py`, `scripts/maximos_sat.py` |
| 1 237 átomos con la noción E; en dos pares reversibles, los 11 de Joshi y Shiu | **Calculado** | `scripts/control.py`, `scripts/joshi_shiu.py` |
| 6 921 redes de cuatro reacciones son biestables, mínimas y distintas entre sí (154 son átomos) | **Demostrado en Lean** | `min4_minimal`, `min4_count`, `min4_distinct` |
| Criterio del punto medio: 67 redes de cuatro reacciones no son biestables | **Demostrado en Lean** | `Mid.not_bistable_mid`, `not_bistable_mid4`; `docs/METODO-PUNTO-MEDIO.md` |
| Polinomio en una concentración: otras 54 no son biestables | **Demostrado en Lean** | `Desc.not_bistable_desc`, `not_bistable_poly4` |
| Las 6 921 son **todas** las redes biestables mínimas de cuatro reacciones; ninguna queda sin decidir | **Calculado** con aritmética exacta: 18 616 redes se descartan con certificados por conos que Lean no comprueba | `scripts/cuentas4.py`, `scripts/verifica_conos4.py`, `scripts/redes4_lista.py` |
| Hay muchas redes biestables mínimas de cinco reacciones además de los átomos | **Conjetura**, apoyada en una muestra | `RESULTADOS-BIESTABILIDAD.md` |
| La lista completa de redes biestables mínimas con cinco reacciones o más | **No decidido** | |
| Que nadie lo haya hecho antes | **No demostrado**; búsqueda limitada | `LITERATURA.md` |

## Carpetas

- `lean/`: pruebas en Lean 4. A mano: `Base`, `Feas`, `Kron`, `Cert`, `CertSound`, `Tree`, `Core`, `Img`, `Wit`, `MinChk`, `Min`, `Bist`, `Meaning`, `NoBist`, `NoBistAtoms` y, para la biestabilidad de todos los átomos, `KronB`, `Pack`, `Cone`, `Leaf`, `LeafSound`, `CaseTree`, `ConeChk`, `Bad`, `NoBad`, `Region`, `Atom113`, `TwoIff`. Generados: `AtomData`, `OrData`, `Geo`, `S00`–`S68`, `Wit0`–`Wit3`, `Main` (con `scripts/lean_datos.py`); `BistData` (`scripts/lean_biest.py`); `C00_00`–`C19_01`, los 283 archivos de certificados (`scripts/lean_conos.py`); y `NbSet`, `GeoC`, `V00`–`V19`, `Caras`, `NoBistAll` (`scripts/lean_regiones.py`). Del segundo trabajo: `Push`, `Uncoin`, `Herit`, `Cubic3`, `Three` y `Four` (tres reacciones y testigos de cuatro); `MidKr`, `MidE`, `MidR`, `MidT`, `MidC` (punto medio) y `Desc` (polinomio), a mano; `N4_00`–`N4_33` y `NoFour` (`scripts/lean_medio.py`), `D4_0`–`D4_3` y `NoPoly` (`scripts/lean_polinomio.py`), generados.
- `src/`: búsqueda en C++. No forma parte de la confianza: solo propone testigos y pesos.
- `scripts/`: exactitud racional, controles, generadores. `verifica.py` no comparte código con los demás.
- `docs/`: el argumento del punto medio, completo. `paper-biestabilidad/`: el segundo trabajo.
- `catalog/`: átomos, pesos, regiones, redes reversibles mínimas y biestables, todo con números exactos.
