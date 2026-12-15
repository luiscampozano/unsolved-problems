# El problema del tranvía: formalizar para resolver (ética)

**Estado (2026-12-14):** F0–F7 hechas; falta la auditoría de Gemini Hydrogen y el paper.
- **Mapa completo verificado por máquina** (12 casos, 11 principios, 7 intuiciones, 32 lecturas): 47 choques mínimos (46 pares y una tríada) y 16 posiciones coherentes máximas.
- **Verificación:** Python, Z3 y Lean coinciden; **155 teoremas en Lean sin `sorry`**.
- **Hallazgo:** el principio de desvío de Thomson (1985) **implica** las 7 intuiciones en todas las lecturas. El doble efecto, el triple efecto y el daño permisible de Kamm también, pero solo con una lectura concreta del lazo o de los casos dudosos.
- **Lo que los separa:** solo casos sin datos de encuesta (lazo con avalancha, trampilla, camión, desprendimiento y plataforma).

Diario: [`journal/2026-12-14-etica-tranvia.md`](../../journal/2026-12-14-etica-tranvia.md). Reproducir: `./reproducir.sh`. Auditoría: `GUIA-AUDITORIA.md`.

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
- **Criterio de robustez (F6, diario §22–23):** el principio de Thomson (1985) es el único que implica las 7 intuiciones en las 32 lecturas. Con las dos intuiciones de experta de Kamm, la elección queda atada a dos preguntas: si esas intuiciones cuentan, y si Kamm u Otsuka tienen razón sobre el lazo. Verificado en Python, Z3 y Lean. **F7 (diario §25–26):** la disputa Kamm–Otsuka sobre el lazo equivale a contar las consecuencias por resultado (Otsuka) o por suceso (Kamm, que necesita ese supuesto extra).
