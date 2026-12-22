# Tablero — CSTR, dos especies, cuatro reacciones reversibles

- **Rama:** `claude-code/cstr-4r2s` (sin push a `main` ni fusiones). **Carpeta:** `problems/cstr-four-reactions-two-species/`.
- **Constructor:** Claude (Claude Code). **Auditor:** Gemini Helium (Google). **Integra y publica:** otra sesión de Claude. **Aprueba cada fase:** Luis Campozano.
- **Cómputo:** GitHub Actions, máximo 4 máquinas a la vez para este problema.

| Tarea | Dueño | Estado | Fecha y hora (Ecuador, UTC−5) | Notas |
|---|---|---|---|---|
| Rama, carpeta y tablero | Claude | Completada | 2026-12-21 15:19 | Desde `main` (5935863e) |
| Revisión de literatura | Claude | Completada con límite | 2026-12-21 15:56 | Nada clasifica esta clase. Peng (arXiv:2610.32739) citado y comparado en `LITERATURA.md`; no leí su texto completo (arxiv.org bloqueado) |
| F0. Enumeración y conteo | Claude | Completada | 2026-12-21 15:20 | 370 redes, 715 conjuntos |
| F0. Clasificación preliminar | Claude | Completada | 2026-12-21 15:31 | 294 heredadas / 6 inyectivas / 70 únicas por Z3 / 0 nuevas [NO VERIFICADO en Lean] |
| F0. Estimación de F1–F4 | Claude | Completada (aprobada por Luis, alcance B) | 2026-12-21 15:31 | Diario §5 y §8 |
| F1. Testigos: 3 973 redes (2 a 13 reacciones; 294 de cuatro) y 16 átomos | Claude | Completada (aprobada por Luis) | 2026-12-21, de 15:35 a 16:02 | 4 081 teoremas, axiomas estándar, 0 `sorry`; corrida limpia en Actions 50896876347 ✅ |
| F1. Teorema de cobertura (no falta ninguna red) | Claude | Completada | 2026-12-21 16:02 | `CSTR.Coverage.multistationary_of_hasMin` |
| F2a. Unicidad en Lean de las 8 redes abiertas (63, 134, 135, 136, 192, 193, 348, 349) | Claude | Completada, 8 de 8 (aprobada por Luis) | 2026-12-21, de 16:20 a 16:36 | Prueba general `CSTR.Exchange.core`, sin certificados; cubre 19 de las 76 redes de cuatro reacciones; corrida limpia en Actions 50902844992 ✅ |
| F2b. Unicidad en Lean: las 76 de cuatro reacciones y todos los tamaños | Claude | Completada, 7 de 7 familias (aprobada por Luis) | 2026-12-21, de 17:25 a 17:50 | Sin certificados de F0. `atmostone_4_<id>` (76), `unique_of_not_hasMin` y `classification`; corrida limpia en Actions 50916562822 ✅ |
| F3. Completitud de los 16 átomos, minimalidad y herencia (reacciones irreversibles) | Claude | Completada (aprobada por Luis) | 2026-12-21, de 18:10 a 18:32 | Todo en Lean: `classification_dir`, `minimal_iff`, `atoms_minimal`, `atoms_species`, `StrongMS.mono`. Corrida limpia en Actions 50923805290 ✅ |
| F4. Compilación completa, `reproducir.sh`, `REVIEW.md`, `GUIA-AUDITORIA.md` | Claude | Completada | 2026-12-21, de 19:00 a 20:06 | Jacobiano conectado con la derivada de Mathlib (`jacR_hasDerivAt`) y tabla de tamaños en Lean (`size_table`). 4 303 teoremas. Corrida limpia en Actions 50938202945 ✅ |
| Auditoría | Gemini Helium | Completada: **correcto con observaciones** | 2026-12-21 21:20 | Commit c2f6ed0c. 20 afirmaciones: 18 correctas, 2 dudosas, 0 incorrectas. `review/gemini_review.md` |
| Respuesta a la auditoría | Claude | Completada — **parada: falta solo el DOI** | 2026-12-21, de 21:42 a 21:46 | 10 hallazgos atendidos, sin tocar Lean. `review/respuesta.md`. Lixiviant (2026) no se pudo abrir y no se cita |
| Repetir la revisión de las 27 redes biestables de Peng (antes de F5) | Claude | Completada con límite | 2026-12-21 17:26 | 27 de 27 contienen un átomo (`scripts/peng_check.py`). La lista la pasó Luis, leída con una herramienta automática; no la comparé con el PDF. Cotejada después por la auditoría con la Tabla 1: coincide fila por fila |
| F5. Paper ES/EN | Claude | Publicado en Zenodo, DOI 10.5281/zenodo.25511463 | 2026-12-21 | `paper/Campozano_2026_multiestacionariedad_dos_especies_ES.pdf`, `paper/Campozano_2026_multistationarity_two_species_EN.pdf` |
