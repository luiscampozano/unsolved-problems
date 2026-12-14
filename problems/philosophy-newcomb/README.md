# El problema de Newcomb: formalizar para resolver

**Estado (2026-12-14, 17:50):** terminado y auditado. **28 teoremas verificados en Lean 4 + Mathlib (sin `sorry`) y 23 comprobaciones en Z3**; Gemini Hydrogen calificó 25 de los 26 teoremas de entonces como fieles, 1 como dudoso (ya completado) y 0 como infieles. Resultado: el lema de Wolpert y Benford es correcto; la prueba de Li y Zenker es un caso particular, porque no cubre elecciones puras; y todo el conflicto entre una y dos cajas se reduce a UE(B) − UE(AB) = 10⁶·Δ − 1000. Paper ES/EN: [`papers/newcomb-formalizacion/`](../../papers/newcomb-formalizacion/) (pendiente el DOI de Zenodo). Diario: [`journal/2026-12-14-filosofia-newcomb.md`](../../journal/2026-12-14-filosofia-newcomb.md). Reproducir: `./reproducir.sh`.

**Pregunta** (Nozick 1969): frente a un predictor casi infalible, ¿tomas una caja o las dos?

**Aporte buscado:**
1. Arbitrar por máquina (Lean 4) la disputa técnica entre Wolpert y Benford (*Synthese* 2013) y Li y Zenker (*Synthese* 2021): qué prueba compila, dónde falla la otra y si la "corrección" es necesaria.
2. Segundo nivel: un mapa verificado de qué principio abandona cada teoría de la decisión.

**Estructura de la carpeta:**

| Carpeta | Contenido |
|---|---|
| `textos/` | Pasos de cada prueba con cita y página |
| `z3/` | Exploración |
| `lean/` | Certificación |

**Autor:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090). El papel de Claude y Gemini Hydrogen se declarará en el paper.
