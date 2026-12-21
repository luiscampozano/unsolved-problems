# Tablero — CSTR, dos especies, cuatro reacciones reversibles

- **Rama:** `claude-code/cstr-4r2s` (sin push a `main` ni fusiones). **Carpeta:** `problems/cstr-four-reactions-two-species/`.
- **Constructor:** Claude (Claude Code). **Auditor (al final):** Gemini Hydrogen. **Integra y publica:** otra sesión de Claude. **Aprueba cada fase:** Luis Campozano.
- **Cómputo:** GitHub Actions, máximo 4 máquinas a la vez para este problema.

| Tarea | Dueño | Estado | Fecha y hora (Ecuador, UTC−5) | Notas |
|---|---|---|---|---|
| Rama, carpeta y tablero | Claude | Completada | 2026-12-21 15:19 | Desde `main` (5935863e) |
| Revisión de literatura | Claude | Completada con límite | 2026-12-21 15:56 | Nada clasifica esta clase. Peng (arXiv:2610.32739) citado y comparado en `LITERATURA.md`; no leí su texto completo (arxiv.org bloqueado) |
| F0. Enumeración y conteo | Claude | Completada | 2026-12-21 15:20 | 370 redes, 715 conjuntos |
| F0. Clasificación preliminar | Claude | Completada | 2026-12-21 15:31 | 294 heredadas / 6 inyectivas / 70 únicas por Z3 / 0 nuevas [NO VERIFICADO en Lean] |
| F0. Estimación de F1–F4 | Claude | Completada (aprobada por Luis, alcance B) | 2026-12-21 15:31 | Diario §5 y §8 |
| F1. Testigos: 3 973 redes (2 a 13 reacciones; 294 de cuatro) y 16 átomos | Claude | Completada — **parada: espera aprobación de Luis** | 2026-12-21, de 15:35 a 16:02 | 4 081 teoremas, axiomas estándar, 0 `sorry`; corrida limpia en Actions 50896876347 ✅ |
| F1. Teorema de cobertura (no falta ninguna red) | Claude | Completada | 2026-12-21 16:02 | `CSTR.Coverage.multistationary_of_hasMin` |
| F2a. Unicidad en Lean de las 8 redes abiertas (63, 134, 135, 136, 192, 193, 348, 349) | Claude | Pendiente (**primera de F2**) | — | 9 casos sin certificado; plan B: reducción a una variable |
| F2b. Unicidad en Lean de las otras 68 de cuatro reacciones y de los demás tamaños | Claude | Pendiente | — | 6 inyectivas, 62 con certificado; más los tamaños 1 a 3 y 5 a 7 |
| F3. Completitud de los 16 átomos, minimalidad, herencia y simetría A↔B | Claude | Pendiente | — | Debe ser teorema de Lean; si no cierra, [NO VERIFICADO]. Hoy solo Z3 |
| F4. Compilación completa, `reproducir.sh`, `REVIEW.md`, `GUIA-AUDITORIA.md` | Claude | Pendiente | — | |
| Auditoría | Gemini Hydrogen | Pendiente | — | |
| F5. Paper ES/EN | Claude | Pendiente | — | Después de la auditoría |
