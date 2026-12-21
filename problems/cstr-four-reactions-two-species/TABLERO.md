# Tablero — CSTR, dos especies, cuatro reacciones reversibles

- **Rama:** `claude-code/cstr-4r2s` (sin push a `main` ni fusiones). **Carpeta:** `problems/cstr-four-reactions-two-species/`.
- **Constructor:** Claude (Claude Code). **Auditor (al final):** Gemini Hydrogen. **Integra y publica:** otra sesión de Claude. **Aprueba cada fase:** Luis Campozano.
- **Cómputo:** GitHub Actions, máximo 4 máquinas a la vez para este problema.

| Tarea | Dueño | Estado | Fecha y hora (Ecuador, UTC−5) | Notas |
|---|---|---|---|---|
| Rama, carpeta y tablero | Claude | Completada | 2026-12-21 15:19 | Desde `main` (5935863e) |
| Revisión de literatura | Claude | Parcial | 2026-12-21 15:31 | Nada que ya clasifique esta clase; falta leer completo arXiv:2610.32739 (arxiv.org bloqueado) |
| F0. Enumeración y conteo | Claude | Completada | 2026-12-21 15:20 | 370 redes, 715 conjuntos |
| F0. Clasificación preliminar | Claude | Completada | 2026-12-21 15:31 | 294 heredadas / 6 inyectivas / 70 únicas por Z3 / 0 nuevas [NO VERIFICADO en Lean] |
| F0. Estimación de F1–F4 | Claude | Completada — **parada: espera aprobación de Luis** | 2026-12-21 15:31 | Ver diario §5. Decisión pendiente: alcance A o B |
| F1. Testigos en Lean (294) | Claude | Pendiente | — | |
| F2. Unicidad en Lean (6 + 70) | Claude | Pendiente | — | 43 de las 70 con todos sus certificados, 19 más con una división de casos, 8 por cerrar |
| F3. Átomos y minimalidad | Claude | Pendiente | — | F0 indica que no hay átomos nuevos |
| F4. Compilación completa, `reproducir.sh`, `REVIEW.md`, `GUIA-AUDITORIA.md` | Claude | Pendiente | — | |
| Auditoría | Gemini Hydrogen | Pendiente | — | |
| F5. Paper ES/EN | Claude | Pendiente | — | Después de la auditoría |
