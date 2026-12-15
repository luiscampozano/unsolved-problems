# Paradoja de la cognoscibilidad de Fitch — "formalizar para resolver"

Autor: Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090). Diario: `journal/2026-12-14-filosofia-fitch.md`.

**Estado (14-dic-2026):**
- paper final en español y en inglés (`paper/`);
- auditada por Gemini Hydrogen (15 correctas, 3 dudosas, 0 incorrectas); respuesta en `auditoria/RESPUESTA.md`;
- Isabelle/HOL confirma los resultados clave (corrida 49427525979);
- lista para Zenodo (la subida la hace otra sesión).

## Resultados principales (cada uno con su teorema; ver `GUIA-AUDITORIA.md`)

1. **La prueba usa exactamente cinco piezas:** distribución de K, la factividad aplicada a "no se sabe que p", ◇⊥ = ⊥, cognoscibilidad irrestricta y lógica clásica. Cada una es indispensable (Z3 revisa las 64 combinaciones y Lean certifica los contramodelos).
2. **Sin lógica clásica** solo se obtiene p → ¬¬Kp, con una prueba que no usa ningún axioma. Pero KP + ∃p (p ∧ ¬Kp) es inconsistente incluso sin lógica clásica.
3. **Fan (2026):** su contramodelo publicado vale solo en un estado. Z3 halló otro con KP en todos los estados.
4. **Salida paraconsistente:** no funciona en la LP de 3 valores; sí desde 5 valores.
5. **Williamson contra Tennant:** los dos argumentos son válidos; la disputa depende de qué significa "cartesiana" (salida c).
6. **Tennant con sintaxis (lectura clásica): abierto.** Ningún modelo de hasta 6 mundos cumple la restricción hasta profundidad 4 con una verdad desconocida.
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
