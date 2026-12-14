# Nivel del mar en el Golfo de Guayaquil y el estuario del Guayas

**Autor:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090). Asistencia: Claude (Anthropic); auditoría independiente prevista: Gemini Hydrogen.

## Pregunta
¿Cuánto está subiendo el nivel del mar en el Golfo de Guayaquil y en el estuario del Guayas? ¿Qué parte es tendencia de fondo, qué parte es El Niño / La Niña y qué parte es hundimiento del terreno? ¿Cómo cambia, con eso, la frecuencia de pleamares que superan un umbral de inundación en Guayaquil, hoy y bajo los escenarios del IPCC AR6?

## Estado (2026-12-14)
- **Hecho:** tendencia y El Niño (F1); prueba de cierre mareógrafo = satélite − suelo (F2); hundimiento InSAR (F3); frecuencia de pleamares sobre umbral en Guayaquil (F4); proyecciones AR6 (F5).
- **Paper:** borrador ES/EN en `paper/`.
- **Auditoría:** guía en `GUIA-AUDITORIA.md`; la de Gemini Hydrogen está pendiente.
- **Reproducción completa:** `./reproducir.sh` (37 archivos de resultados, 0 diferencias; también en GitHub Actions, corrida 49328926039, 14-dic-2026).
- **Detalle:** qué está hecho y qué no en `REVIEW.md`; diario en `journal/2026-12-12-nivel-mar-guayaquil.md`.

## Reglas del proyecto
- Solo datos públicos y métodos documentados en esta carpeta. No se usa ningún modelo, calibración ni dato privado (DataLab Ec, informes de auditoría, datos familiares).
- Ningún número sin script reproducible. Se separa lo calculado, lo supuesto y lo hipotético.
- Los métodos para separar tendencia y El Niño están **pre-registrados** en el diario (sección 8) antes de calcular.
- Cómputo: GitHub Actions, máximo 4 máquinas simultáneas para este problema.

## Estructura
```
data/        FUENTES.md (URL, fecha, hash); descargas crudas públicas
scripts/     f0_..., f1_..., uno por paso, reproducibles
results/     salidas de los scripts
validacion/  prueba de cierre mareógrafo = satélite − suelo
paper/       borradores ES/EN (solo al final)
```

## Corrección del 14-dic-2026 (hundimiento)
El hundimiento de **Samborondón (−9 mm/año) no es robusto**: depende del filtro de saltos de fase (sin filtro da +3). El único hundimiento robusto es el **suroeste de Guayaquil, margen del Estero Salado** (~10 km², −5 a −7 mm/año). Ver `scripts/f3i_robustez.py` y la sección v11 del diario.

