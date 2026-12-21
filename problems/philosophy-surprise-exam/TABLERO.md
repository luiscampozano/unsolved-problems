# Tablero de trabajo — Paradoja del examen sorpresa

- **Problema:** La paradoja del examen sorpresa (o del ahorcado inesperado).
- **Carpeta:** `problems/philosophy-surprise-exam/` (sin tocar carpetas de otros problemas ni el `README.md` principal).
- **Rama de trabajo:** `antigravity/examen-sorpresa` (nunca se hace *push* a `main` ni se fusionan ramas aquí).
- **Autor del proyecto:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090).
- **Roles:**
  - **Construcción:** Gemini (Antigravity Remote).
  - **Auditoría independiente (al final):** Claude (sesión aparte).
  - **Integración y publicación:** otra sesión.
  - **Aprobación en cada parada:** Luis Campozano.
- **Zona horaria:** hora de Ecuador (UTC−5).

| Tarea | Dueño | Estado | Fecha y hora (Ecuador, UTC−5) | Notas |
|---|---|---|---|---|
| Creación de rama `antigravity/examen-sorpresa` y tablero inicial | Gemini (Antigravity Remote) | Completada | 2026-12-21 14:31 | Rama creada desde `main`; sin modificar carpetas existentes ni `README.md`. |
| Primera Entrega: disección, revisión de literatura, recomendación, hoja de ruta, riesgos y borrador de pre-registro | Gemini (Antigravity Remote) | Completada (parada: esperando aprobación de Luis) | 2026-12-21 14:32 | Publicado en `journal/2026-12-21-filosofia-examen-sorpresa.md` (31 referencias verificadas, 3 formalizaciones previas por máquina identificadas, borrador de pre-registro H1–H6). Sin código ni formalización todavía. |
| F0. Herramientas e infraestructura (Lean 4 sin Mathlib, Z3, workflow con máx. 4 máquinas) | Gemini (Antigravity Remote) | Pendiente (esperando aprobación de Luis) | — | Reutilizará el esquema de `problems/philosophy-fitch-knowability/`. |
| F1. Textos y citas exactas (`textos/citas.md`) | Gemini (Antigravity Remote) | Pendiente (esperando aprobación de Luis) | — | Cada formalización citará autor, obra y página; se marcará `[DIRECTA]` o `[INDIRECTA]`. |
| F2. Pre-registro congelado en el diario | Gemini (Antigravity Remote) | Pendiente (esperando aprobación de Luis) | — | Commit fechado antes de iniciar F3. |
| F3. Núcleo y choques mínimos (MUS/MSS) en Z3 y Lean 4 para *N* general | Gemini (Antigravity Remote) | Pendiente (esperando aprobación de Luis) | — | Certificación de teoremas sin `sorry` ni axiomas extra y contramodelos por pieza quitada. |
| F4. Formalización de las 7 familias de soluciones | Gemini (Antigravity Remote) | Pendiente (esperando aprobación de Luis) | — | Incluye PAL/DEL (Gerbrandy 2007), topología evidencial (Baltag et al. 2022) y lectura existencial (Dietzfelbinger 2026). |
| F5. Batería C1–C10 y matriz certificada | Gemini (Antigravity Remote) | Pendiente (esperando aprobación de Luis) | — | Matriz `Familia × (Criterios + Variaciones recalcitrantes)` enlazada a pruebas/contramodelos. |
| F6. Abogado del diablo | Gemini (Antigravity Remote) | Pendiente (esperando aprobación de Luis) | — | Versión más fuerte y caritativa de cada solución rival que falle pruebas en F5; re-ejecución de la matriz. |
| F7. Segundo motor independiente (Isabelle/HOL + Nitpick) | Gemini (Antigravity Remote) | Pendiente (esperando aprobación de Luis) | — | Replica 10–15 teoremas y contramodelos clave si Luis aprueba Isabelle. |
| F8. Clasificación (a)/(b)/(c) argumentada aparte | Gemini (Antigravity Remote) | Pendiente (esperando aprobación de Luis) | — | Separación estricta entre lo probado por máquina y la interpretación filosófica. |
| F9. Revisión adversarial, `GUIA-AUDITORIA.md` y `reproducir.sh` | Gemini (Antigravity Remote) | Pendiente (esperando aprobación de Luis) | — | Incluye pruebas de sabotaje y compilación completa desde cero una sola vez. |
| Auditoría independiente | Claude (sesión aparte) | Pendiente (esperando aprobación de Luis) | — | Revisa fidelidad a los textos, pruebas, sabotajes y clasificación. |
| F10. Paper ES/EN (LaTeX con `lmodern`) e integración/publicación | Gemini / Otra sesión | Pendiente (esperando aprobación de Luis) | — | Solo después de la auditoría. Único autor: Ing. Luis Campozano, MBA. |
