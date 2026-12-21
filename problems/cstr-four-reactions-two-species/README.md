# CSTR completamente abierto, dos especies, cuatro reacciones reversibles

**Estado: F0 terminada (clasificación preliminar, sin Lean todavía). Todo lo de abajo está [NO VERIFICADO] en Lean.**

**Pregunta.** ¿Qué redes bimoleculares completamente abiertas con cuatro reacciones reversibles sobre dos especies pueden tener dos o más estados estacionarios positivos (acción de masas)? Continúa `../cstr-multistationarity/`.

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
