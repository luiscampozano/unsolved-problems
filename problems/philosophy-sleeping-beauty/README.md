# La Bella Durmiente: formalizar para resolver

**Estado (2026-12-14):** fases F0 a F9 hechas. Gemini Hydrogen auditó el trabajo (19 afirmaciones correctas, 6 dudosas y 1 incorrecta, todas atendidas en [`auditoria/`](auditoria/)). Paper listo para publicar: [ES](paper/main_es.pdf) · [EN](paper/main.pdf). Diario: [`journal/2026-12-14-filosofia-bella-durmiente.md`](../../journal/2026-12-14-filosofia-bella-durmiente.md).

**Pregunta** (Elga 2000): al despertar, ¿qué credibilidad debe dar Bella a que la moneda salió cara: 1/2 o 1/3?

**Resultados verificados:**
- **Z3:** con 12 principios, cada uno con su cita, revisó los 4096 subconjuntos. Halló 25 choques mínimos y 20 posiciones coherentes máximas.
- **Lean 4:** 18 teoremas sin `sorry`. Los principales:
  - el núcleo de Elga da 1/3, y el de Lewis da 2/3 después de saber que es lunes;
  - el argumento del sueño de Ackermans (2026) contra Lewis es **válido**;
  - su premisa de independencia sobra;
  - su choque no necesita que la moneda sea justa;
  - el lewisiano tiene exactamente tres salidas coherentes.
- **Clasificación [interpretación]:**
  - debate central: (c), una elección entre axiomas igualmente coherentes;
  - argumento de Ackermans: entre (a) y (c);
  - ninguna (b).
- **No verificado:** el paso sustantivo del argumento de Luna (2020).

| Carpeta | Contenido |
|---|---|
| `textos/` | Principios con cita y página; abogado del diablo y clasificación |
| `z3/` | Mapa de consistencia; cruce con Lean y sabotajes |
| `lean/` | Teoremas (`SleepingBeauty/Principios.lean`) y verificación de axiomas |
| `sim/` | Simulación de frecuencias |
| `resultados/` | Salidas regeneradas en cada corrida de Actions |
| `paper/` | Borrador ES/EN |

**Reproducir:** `bash reproducir.sh`. Ver [`GUIA-AUDITORIA.md`](GUIA-AUDITORIA.md).

**Autor:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090). Claude (Anthropic) hizo la formalización, el código y el borrador bajo su dirección; Gemini Hydrogen (Google) hizo la auditoría independiente.
