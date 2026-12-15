# Paradoja de la cognoscibilidad de Fitch — "formalizar para resolver"

Autor: Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090). Diario: `journal/2026-12-14-filosofia-fitch.md`.

**Estado (14-dic-2026):**
- paper final en español y en inglés (`paper/`);
- auditada por Gemini Hydrogen (15 correctas, 3 dudosas, 0 incorrectas); respuesta en `auditoria/RESPUESTA.md`;
- Isabelle/HOL confirma los resultados clave (corrida 49427525979);
- §27–§30: se cerraron los bordes abiertos (Tennant sintáctico en dos lecturas, versión intuicionista, semilla general, LP con implicación material). Segunda auditoría de Gemini: 6 de 6 correctas; respuesta en `auditoria/RESPUESTA-2.md`;
- lista para Zenodo (la subida la hace otra sesión).

## Resultados principales (cada uno con su teorema; ver `GUIA-AUDITORIA.md`)

1. **La prueba usa exactamente cinco piezas:** distribución de K, la factividad aplicada a "no se sabe que p", ◇⊥ = ⊥, cognoscibilidad irrestricta y lógica clásica. Cada una es indispensable (Z3 revisa las 64 combinaciones y Lean certifica los contramodelos).
2. **Sin lógica clásica** solo se obtiene p → ¬¬Kp, con una prueba que no usa ningún axioma. Pero KP + ∃p (p ∧ ¬Kp) es inconsistente incluso sin lógica clásica.
3. **Fan (2026):** su contramodelo publicado vale solo en un estado. Z3 halló otro con KP en todos los estados.
4. **Salida paraconsistente:** en la LP de 3 valores no deja verdades desconocidas no contradictorias, ni con la implicación como orden ni como material (esto último para cadenas de cualquier largo). Sí las deja desde 5 valores. En LP con implicación material sí hay verdades desconocidas contradictorias (gluts), como propone Beall.
5. **Williamson contra Tennant:** los dos argumentos son válidos; la disputa depende de qué significa "cartesiana" (salida c).
6. **Tennant con sintaxis: resuelto en dos lecturas (§27).** Tennant (2001, p. 263) define "cartesiana" como "saberla no lleva a contradicción módulo verdades necesarias".
   - Si esas verdades son solo las de la lógica base, la fórmula (p ∧ ¬Kp) ∨ ◇(p ∧ ¬◇Kp) es cartesiana e impide toda verdad desconocida, en modelos de cualquier tamaño y sin lógica clásica. La restricción cae.
   - Si incluyen el propio principio de Tennant, hay un modelo consistente y la restricción sobrevive, a cambio de una definición autorreferente.
   - Las dos lecturas valen igual en lógica intuicionista (§29).
   - **Patrón general (§29):** una restricción cuyo criterio se juzga con una lógica más débil que la que su propio principio genera deja pasar una "semilla disfrazada". Para salvarse, la base tiene que incluir la cognoscibilidad de cada fórmula cartesiana; el parche atómico no basta. LSK y Fan son inmunes porque juzgan su criterio dentro del modelo.
7. **Venganzas:**
   - Brogaard y Salerno, válido: la restricción cartesiana no lo bloquea;
   - idealización, válida sin lógica clásica: LSK y Fan la bloquean;
   - Humberstone: Fan lo bloquea.

Matriz completa salida × prueba: `resultados/matriz.md`. Clasificación (interpretación): `textos/clasificacion.md`.

## Estructura

- `lean/`: Lean 4 (sin Mathlib). Teoremas listados en `lean/teoremas.txt`; sus axiomas están en `resultados/axiomas.txt`.
- `z3/`: búsqueda de contramodelos y subconjuntos mínimos.
- `isabelle/`: segundo motor independiente (Isabelle/HOL + Nitpick).
- `textos/citas.md`: cada fórmula con el texto que formaliza.
- `reproducir.sh`: rehace todo y comprueba que nada cambia.

Workflow: `.github/workflows/filosofia-fitch.yml` (máximo 4 máquinas a la vez).
