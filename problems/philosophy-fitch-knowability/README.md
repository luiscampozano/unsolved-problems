# Paradoja de la cognoscibilidad de Fitch — "formalizar para resolver"

Autor: Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090). Diario: `journal/2026-12-14-filosofia-fitch.md`.

- `lean/`: Lean 4 (sin Mathlib). Teoremas listados en `lean/teoremas.txt`; se revisan sus axiomas (`#print axioms`).
- `z3/`: búsqueda de contramodelos finitos y de subconjuntos mínimos de premisas.
- `isabelle/`: segundo motor independiente (Nitpick) para los resultados clave.
- `textos/citas.md`: cada fórmula con el texto que formaliza (autor, obra, página o sección).
- `resultados/`: salidas de los scripts.

Workflow: `.github/workflows/filosofia-fitch.yml` (máximo 4 máquinas a la vez).
