# CSTR completamente abierto, tres especies, reacciones dirigidas

**Estado (25-dic-2026): clasificación demostrada en Lean para cualquier número de reacciones (meta C). Borrador sin auditar, sin publicar, sin DOI.**

> Una red bimolecular completamente abierta con tres especies puede tener dos o más estados estacionarios positivos **si y solo si** contiene uno de **1 292 átomos**, salvo permutación de A, B y C. Hay 22 átomos de dos reacciones, 397 de tres, 515 de cuatro y 358 de cinco.

"Contiene" quiere decir aquí **quitar reacciones** (noción R). Con la noción de red incrustada (quitar también especies, noción E) quedan 1 237.

## Por dónde empezar

| Quiero… | Archivo |
|---|---|
| Leer el resultado | `paper/Campozano_2026_multiestacionariedad_tres_especies_ES.pdf` o `paper/Campozano_2026_multistationarity_three_species_EN.pdf` |
| Auditarlo | `GUIA-AUDITORIA.md`, después `REVIEW.md` |
| Reproducirlo | `./reproducir.sh` (`rapido`: datos; `lean`: pruebas) |
| Ver la lista | `catalog/atomos.json` |
| Ver cómo se hizo | `../../journal/2026-12-25-cstr-tres-especies.md` |

## Qué está demostrado, qué calculado y qué no se sabe

| Afirmación | Nivel | Dónde |
|---|---|---|
| Multiestacionaria ⇔ contiene uno de los 1 292 átomos, con cualquier número de reacciones | **Demostrado en Lean** | `classification` |
| Son exactamente las redes mínimas; no hay dos equivalentes; 22, 397, 515 y 358 | **Demostrado en Lean** | `minimal_iff`, `atom_distinct`, `size_table` |
| Agregar reacciones conserva la multiestacionariedad, también con concentraciones iguales | **Demostrado en Lean** | `ms_of_feas`, `Feas.mono`, `MS.mono` |
| 325 átomos son biestables | **Demostrado en Lean** | `bistable_atoms` |
| Con un solo reactivo bimolecular no hay biestabilidad; descarta 416 átomos | **Demostrado en Lean** | `not_bistable_of_one_source`, `not_bistable_atoms` |
| Con dos reacciones, son biestables exactamente 10 redes | **Demostrado en Lean** | `bistable_two_reactions`, `two_bist` |
| Otros 297 átomos no son biestables | **Calculado** con polinomios exactos | `scripts/no_biestables.py` (120), `scripts/no_biestables_lp.py` (177) |
| El átomo 113 no es biestable; con él, los de hasta tres reacciones quedan todos decididos | **Prueba a mano**, fuera de Lean | paper, Proposición 13; `scripts/atomo113.py` |
| Todos los átomos son no degenerados | **Calculado** con fracciones exactas | `scripts/verifica.py` |
| 404 redes reversibles mínimas: 26, 283 y 95 con 2, 3 y 4 pares | **Calculado**, dos programas | `scripts/corolarios.py`, `scripts/verifica.py` |
| Sin átomos hay a lo sumo 48 reacciones, o 15 pares reversibles | **Calculado** con dos métodos (programación entera y SAT) | `scripts/corolarios.py`, `scripts/maximos_sat.py` |
| 1 237 átomos con la noción E; en dos pares reversibles, los 11 de Joshi y Shiu | **Calculado** | `scripts/control.py`, `scripts/joshi_shiu.py` |
| Si son biestables los 253 átomos restantes (10 de cuatro reacciones y 243 de cinco), y la lista completa de redes biestables mínimas | **No decidido** | |
| Que nadie lo haya hecho antes | **No demostrado**; búsqueda limitada | `LITERATURA.md` |

## Carpetas

- `lean/`: pruebas en Lean 4. A mano: `Base`, `Feas`, `Kron`, `Cert`, `CertSound`, `Tree`, `Core`, `Img`, `Wit`, `MinChk`, `Min`, `Bist`, `Meaning`, `NoBist`, `NoBistAtoms`. Generados: `AtomData`, `OrData`, `Geo`, `S00`–`S68`, `Wit0`–`Wit3`, `Main` (con `scripts/lean_datos.py`) y `BistData` (con `scripts/lean_biest.py`).
- `src/`: búsqueda en C++. No forma parte de la confianza: solo propone testigos y pesos.
- `scripts/`: exactitud racional, controles, generadores. `verifica.py` no comparte código con los demás.
- `catalog/`: átomos, pesos, regiones, redes reversibles mínimas y biestables, todo con números exactos.
