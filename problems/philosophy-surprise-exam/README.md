# Paradoja del examen sorpresa: "formalizar para resolver"

Autor: Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090). Diario: `journal/2026-12-21-filosofia-examen-sorpresa.md`.

**Estado (22-dic-2026):** publicado, DOI [10.5281/zenodo.25548122](https://doi.org/10.5281/zenodo.25548122). Paper en [español](paper/Campozano_2026_Examen_Sorpresa_formalizado_ES.pdf) y en [inglés](paper/Campozano_2026_Surprise_Exam_formalized_EN.pdf).

## Resultados principales

1. **La contradicción es real,** para cualquier número de días, si el alumno sabe el anuncio, observa y recuerda los días pasados, sabe que sabe (KK) y su saber es veraz o coherente. Sin KK deja de seguirse desde dos días.
2. **Versión autorreferencial:** bastan la lógica clásica, el lema diagonal y una regla de demostrabilidad.
3. **Ninguna de las 15 soluciones publicadas** que evaluamos queda libre de fallos; cada una paga un coste distinto.
4. **La sorpresa gratis:** en los modelos principales de seis variantes la sorpresa no puede fallar, casi siempre porque queda abierto "tal vez no haya examen".
5. **Clasificación (interpretación):** el argumento, resuelto (a); la elección de salida, una elección entre reglas y significados coherentes (c).

## Límites

- La auditoría la hizo una sesión de Claude, la misma familia que coordinó y replicó en Isabelle: no es plenamente independiente.
- El análisis de Kritchman y Raz (F6-KR) necesita la revisión de un especialista.
- 23 fuentes no se pudieron leer directamente.

## Estructura

- `lean/`: Lean 4 sin Mathlib, 177 teoremas. `z3/`: búsqueda acotada. `isabelle/`: réplica de 12 piezas.
- `resultados/matriz_principal.md`: 16 variantes × 11 pruebas. `textos/`: citas y clasificación.
- `GUIA-AUDITORIA.md` y `review/`: auditoría y respuesta. `reproducir.sh`: rehace todo.
