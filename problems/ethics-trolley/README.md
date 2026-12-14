# El problema del tranvía: formalizar para resolver (ética)

**Estado (2026-12-14):** sesión 1 hecha: disección, revisión de literatura, recomendación y hoja de ruta. **Todavía no hay resultados formales.** Ver el diario [`journal/2026-12-14-etica-tranvia.md`](../../journal/2026-12-14-etica-tranvia.md).

**Pregunta** (Foot 1967; Thomson 1976, 1985, 2008): casi todos permiten desviar el tranvía (muere 1 en vez de 5), pero no empujar a alguien desde un puente, aunque la cuenta sea la misma. ¿Qué combinaciones de principios reproducen esas intuiciones, cuáles chocan, y existe algún principio que las explique todas sin contradicción?

**Aporte propuesto:** el primer mapa **completo** y verificado por máquina (Lean 4 y Z3) de choques mínimos y posiciones coherentes entre unos 11 principios y unos 12 casos canónicos. Tendrá:
- varias lecturas de los rasgos discutidos, cada una con su cita;
- el costo de cada posición;
- anclaje empírico de qué intuición es "común" (Hauser et al. 2007; Awad et al. 2020), nunca de cuál es correcta.

**Trabajo previo directo** (a citar): `marcodelpin/tollens` (pares de choques en Lean) y `moritzbrantner/formal-logos` (marco causal con varias lecturas).

**Neutralidad:** no se defiende ninguna postura moral; se muestra qué implica y qué cuesta cada una.

**Estructura prevista de la carpeta:**

| Carpeta | Contenido |
|---|---|
| `textos/` | Fichas de casos y principios, con cita y página |
| `z3/` | Mapa de choques mínimos y posiciones coherentes |
| `lean/` | Certificación |

**Autor:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090). El papel de Claude y Gemini Hydrogen se declarará en el paper.
