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
| Primera Entrega: disección, revisión de literatura, recomendación, hoja de ruta, riesgos y borrador de pre-registro | Gemini (Antigravity Remote) | Completada (aprobada por Luis) | 2026-12-21 14:47 | Publicado en `journal/2026-12-21-filosofia-examen-sorpresa.md`. Decisiones de Luis: (1) versión completa (7 familias, F0–F10) usando `[INDIRECTA]` declarada si no hay versión abierta; (2) Isabelle/HOL + Nitpick aprobado para F7 (contingencia: documentar y seguir sin él si se complica o consume demasiado); (3) sin acceso institucional, priorizar preprints y repositorios abiertos en F1. |
| F0. Herramientas e infraestructura (Lean 4 sin Mathlib, Z3, workflow con máx. 4 máquinas) | Gemini (Antigravity Remote) | Completada (aprobada por Luis) | 2026-12-21 14:48 | Estructura creada en `problems/philosophy-surprise-exam/` + `.github/workflows/filosofia-examen-sorpresa.yml` (`max-parallel: 4`). Verificado local: `z3-solver==5.4.1.0` (`Z3 version: 5.4.1`, `OK: Z3 operativo`) y Lean 4 `v4.33.1` (`SurpriseExam.prueba_trivial` sin axiomas ni `sorry`). Corrida CI GitHub Actions #50884496610 (3/3 jobs en verde). |
| F1. Textos y citas exactas (`textos/citas.md`) | Gemini (Antigravity Remote) | Completada (aprobada por Luis) | 2026-12-21 15:05 | `textos/citas.md` creado (15 fuentes abiertas `DIRECTA`; 38 entradas: 17 `DIRECTA`, 17 mixtas `DIRECTA / INDIRECTA`, 4 `INDIRECTA` puras; 6/7 familias con fuente primaria directa). Ver §10 del diario (incluye cierre CI #50884496610 de F0 y correcciones a Sorensen 1982 y Chihara 1985). Corrida CI GitHub Actions #50887552037 (3/3 jobs en verde). |
| F2. Pre-registro congelado en el diario | Gemini (Antigravity Remote) | Completada (parada: esperando aprobación de Luis) | 2026-12-21 15:17 | Pre-registro congelado en §11 del diario (incluye cierre CI #50887552037 de F1) y en `textos/citas.md` (39 entradas: 18 `DIRECTA`, 16 mixtas, 5 `INDIRECTA` puras). Aplicadas las 4 correcciones de Luis: `H1a`/`H1b` (`K-Anuncio` innecesario en `H1b`), `H2` (suficiente vs. MUS bajo `K_0(E∧S)+T`), `H6`/`C4` (`FALLO POR DISEÑO` vs. `FALLO DESCUBIERTO`) + `C10a`/`C10b` sin "y/o", y `F3-KB`/`F5-KK`/`F5-NC` como reconstrucción propia desde fuente secundaria (`F5-NC` a apéndice). |
| F3. Núcleo y choques mínimos (MUS/MSS) en Z3 y Lean 4 para *N* general | Gemini (Antigravity Remote) | Pendiente (esperando aprobación de Luis) | — | Certificación de teoremas sin `sorry` ni axiomas extra y contramodelos por pieza quitada. |
| F4. Formalización de las 7 familias de soluciones | Gemini (Antigravity Remote) | Pendiente (esperando aprobación de Luis) | — | Incluye PAL/DEL (Gerbrandy 2007), topología evidencial (Baltag et al. 2022) y lectura existencial (Dietzfelbinger 2026). |
| F5. Batería C1–C10 y matriz certificada | Gemini (Antigravity Remote) | Pendiente (esperando aprobación de Luis) | — | Matriz `Familia × (Criterios + Variaciones recalcitrantes)` enlazada a pruebas/contramodelos. |
| F6. Abogado del diablo | Gemini (Antigravity Remote) | Pendiente (esperando aprobación de Luis) | — | Versión más fuerte y caritativa de cada solución rival que falle pruebas en F5; re-ejecución de la matriz. |
| F7. Segundo motor independiente (Isabelle/HOL + Nitpick) | Gemini (Antigravity Remote) | Pendiente (aprobado por Luis para F7) | — | Replicar 10–15 teoremas y contramodelos clave. Contingencia: si la instalación se complica o consume demasiado, anotarlo aquí y seguir sin él. |
| F8. Clasificación (a)/(b)/(c) argumentada aparte | Gemini (Antigravity Remote) | Pendiente (esperando aprobación de Luis) | — | Separación estricta entre lo probado por máquina y la interpretación filosófica. |
| F9. Revisión adversarial, `GUIA-AUDITORIA.md` y `reproducir.sh` | Gemini (Antigravity Remote) | Pendiente (esperando aprobación de Luis) | — | Incluye pruebas de sabotaje y compilación completa desde cero una sola vez. |
| Auditoría independiente | Claude (sesión aparte) | Pendiente (esperando aprobación de Luis) | — | Revisa fidelidad a los textos, pruebas, sabotajes y clasificación. |
| F10. Paper ES/EN (LaTeX con `lmodern`) e integración/publicación | Gemini / Otra sesión | Pendiente (esperando aprobación de Luis) | — | Solo después de la auditoría. Único autor: Ing. Luis Campozano, MBA. |
