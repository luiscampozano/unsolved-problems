# Biestabilidad de redes bimoleculares completamente abiertas con dos especies

**Estado (25-dic-2026): publicado, DOI [10.5281/zenodo.25630696](https://doi.org/10.5281/zenodo.25630696). Prueba compilada en Lean. Auditoría independiente de Gemini Helium: correcto con observaciones (`review/`).**

**Pregunta.** ¿Qué redes, con cualquier número de reacciones, admiten dos estados estacionarios positivos y **estables** con las mismas constantes?

**Respuesta.** Una red es biestable **si y solo si** contiene, salvo intercambio A↔B, una de **162 redes mínimas**. La lista es la misma si las dos especies salen con igual constante (d₁ = d₂).

| Reacciones | 3 | 4 | 5 | Total |
|---|---|---|---|---|
| Sin el complejo 0 | 27 (las de Peng) | 68 | 10 | 105 |
| Con el complejo 0 | 17 | 32 | 8 | 57 |
| **Mínimas** | **44** | **100** | **18** | **162** |

**Autor:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090).

## Por dónde empezar

| Quiero… | Archivo |
|---|---|
| Leer el resultado | [Español](paper/Campozano_2026_biestabilidad_dos_especies_ES.pdf) o [inglés](paper/Campozano_2026_bistability_two_species_EN.pdf) |
| La prueba en dos páginas | `PRUEBA.md` |
| Auditarlo | `GUIA-AUDITORIA.md`, después `REVIEW.md` |
| La auditoría y la respuesta | `review/gemini_review.md`, `review/respuesta.md` |
| Antecedentes | `LITERATURA.md` |
| Reproducirlo | `./reproducir.sh` (`rapido`, `busqueda` o `lean`) |
| La historia, con horas | `../../journal/2026-12-24-cstr-biestabilidad.md` |

## Qué está demostrado, calculado y conjeturado

| | Qué | Dónde |
|---|---|---|
| **Demostrado (Lean)** | La clasificación, la lista completa de mínimas, los tamaños 44/100/18, la herencia, el caso d₁ = d₂, la traza siempre negativa, el significado del jacobiano y de "estable" | `lean/Bistab/` |
| **Calculado** | Cuántas redes son biestables por tamaño (32.159.642 de 33.562.623 redes no vacías, salvo A↔B); los 15 patrones que resumen la lista | `scripts/f6_counts.py`, `scripts/f7_counts.py` (segundo conteo), `scripts/f6_boxes.py` |
| **Conjeturado** | Nada | |
| **No decidido** | Ninguna red de la clase | |

## Lean (`lean/`)

| Archivo | Contenido |
|---|---|
| `Defs.lean` | El modelo, `Stable`, `Bistable`, las 26 reacciones |
| `Poly.lean` | Los balances como polinomios; traza negativa; dos estados difieren en ambas especies |
| `Inherit.lean` | Herencia, también con salidas iguales |
| `Cubic.lean` | El lema del cúbico y las familias K1 a K7 |
| `NoTwo.lean`, `Never.lean` | Ninguno de los 33 conjuntos maximales es biestable |
| `Tables.lean`, `Witness.lean`, `Tree.lean` | Listas, testigos exactos y árbol de cobertura (generados por `scripts/f5_lean.py`) |
| `Main.lean` | Los teoremas finales |
| `Meaning.lean` | Las definiciones significan lo que dicen (derivadas, autovalores) |

Depende por ruta relativa del proyecto `../cstr-four-reactions-two-species/lean` (módulos `Field`, `TwoTanks`, `DirFamilies`). No lo modifica.

## Límites

- Dos especies, complejos de hasta dos moléculas, acción de masas, todo entra y todo sale.
- Dice si **existen** constantes biestables, no qué tan fácil es alcanzarlas en una planta.
- La búsqueda de antecedentes es limitada: hay un manuscrito cercano que no se pudo leer (ver `LITERATURA.md`).
