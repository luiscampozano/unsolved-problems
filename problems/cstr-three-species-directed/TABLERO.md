# Tablero — CSTR, tres especies, reacciones dirigidas

- **Ramas:** `claude/cstr-tres-especies` (primer trabajo, ya en `main`) y `claude/cstr-tres-especies-biestabilidad` (segundo trabajo, sin tocar `main`). **Carpeta:** `problems/cstr-three-species-directed/`.
- **Constructor:** Claude (Claude Code). **Auditor:** Gemini Helium (Google). **Dirige y aprueba:** Luis Campozano.

| Tarea | Estado | Hora (Ecuador, 25-dic-2026) | Notas |
|---|---|---|---|
| Fase 0. Antecedentes | Completada con límite | 08:28 – 08:31 | Casi todo por resumen; Lixiviant sin leer |
| Fase 1. Control | Completada | 08:32 – 08:47 | 16 átomos de dos especies; 1 022 y 841 redes sin discrepancias; 11 de Joshi y Shiu |
| Fase 2. Herencia, concentraciones iguales | Completada, en Lean | 09:08 – 09:20 | `ms_of_feas`, `Feas.mono` |
| Fases 3, 4 y 5. Átomos, pesos, cobertura | Completadas | 08:33 – 09:00 | 1 292 átomos, 69 regiones, 1 499 pesos |
| Fase 6. Lean, meta C | Completada | 09:02 – 09:46 | `classification`, `minimal_iff` |
| Secundaria. Biestabilidad de los átomos | Completada, en Lean | 09:40 – 10:35 y 12:33 – 14:08 | 352 biestables y 940 no; ninguno sin decidir (`bistable_iff`) |
| Extensión. Redes biestables mínimas de tres reacciones | Completada, **calculada** | 13:39 – 14:02 | 251: 78 átomos y otras 173. **Fila histórica, superada:** hoy está demostrado en Lean (abajo), y las de cuatro reacciones están contadas |
| Fase 7. Paper ES/EN y documentos | Borrador completo | 09:50 – 10:39 y 14:00 – 14:45 | Sin DOI, sin publicar |
| Auditoría de Gemini | Hecha: listo después de corregir | hasta las 15:15 | `review/gemini_review.md`; 1 hallazgo mayor y 5 menores |
| Correcciones | Hechas | 15:15 – 15:30 | `review/respuesta_gemini.md` |
| Segunda ronda de Gemini | Hecha: el Lema 14 es correcto; "sí" a publicar lo nuevo | hasta las 15:58 | `review/gemini_review_2.md`; 2 precisiones de redacción, ya aplicadas |
| Biestabilidad de tres reacciones, en Lean | Completada | 19:55 – 21:26 | `bistable_three_iff`, `minimal_three_iff`; Actions 51879447646, 442 módulos; rama `claude/cstr-tres-especies-biestabilidad` |
| Biestabilidad de cuatro reacciones | Completada: 6 921 exactas, **calculado** | 20:12 – 01:59 y 26-dic, 06:37 – 08:06 | Testigos y minimalidad en Lean (Actions 51894699999, 474 módulos); que no haya más, calculado. `RESULTADOS-BIESTABILIDAD.md` |
| Punto medio (67 redes) y polinomio (54), en Lean | Completada | 26-dic, 08:08 – 08:54 | `not_bistable_mid4`, `not_bistable_poly4`; Actions 51957287997, 520 módulos |
| Paper nuevo de biestabilidad, ES/EN | Publicado | 26-dic, 08:07 – 09:10 | `paper-biestabilidad/`. DOI [10.5281/zenodo.25661983](https://doi.org/10.5281/zenodo.25661983) |
| Auditoría del segundo trabajo | Hecha: ningún hallazgo crítico ni mayor, 6 menores | 26-dic, hasta las 10:52 | `review/gemini_review_biestabilidad.md`, sobre el commit 1fea9bf8 |
| Correcciones de esa auditoría | Hechas | 26-dic, 10:54 – 11:05 | `review/respuesta_gemini_biestabilidad.md` |
| Publicación | DOI [10.5281/zenodo.25643868](https://doi.org/10.5281/zenodo.25643868) | 2026-12-25 | Ver `publicacion/PASOS.md` |

**Corrida limpia de Actions para el auditor:** 51842680725 (commit 61574aa9), con éxito: compilación desde cero, solo axiomas estándar y segunda pasada del núcleo en los 413 módulos (15:20 – 15:52). Los archivos de Lean no cambiaron después.
