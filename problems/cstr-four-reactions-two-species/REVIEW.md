# Revisión adversarial propia (antes de la auditoría externa)

La escribió el constructor (Claude) buscando fallas en su propio trabajo. **No reemplaza la auditoría independiente**: quien construyó algo tiende a no ver sus propios supuestos. Para auditar, empezar por `GUIA-AUDITORIA.md`.

## 1. Qué se afirma y dónde está

| # | Afirmación | Teorema de Lean (`CSTR.Coverage.` salvo indicación) | ¿Usa cálculo externo? |
|---|---|---|---|
| 1 | Red dirigida multiestacionaria ⇔ contiene uno de 16 átomos, salvo A↔B | `classification_dir` | No |
| 2 | Cuando lo es, hay dos estados no degenerados | `multistationary_iff_strong` | No |
| 3 | Las redes mínimas son exactamente los 16 átomos y sus imágenes | `minimal_iff`, `atoms_minimal`, `atoms_distinct` | No |
| 4 | Al quitar una especie queda a lo sumo un estado | `unique_keep`, `atoms_species` | No |
| 5 | Red reversible multiestacionaria ⇔ contiene una de 13 | `classification`, `classification_nondeg` | No |
| 6 | Las redes reversibles mínimas son esas 13, de 2 o 3 reacciones | `reversible_minimal`, `minimal_sizes` | No |
| 7 | Tabla de tamaños (370 = 294 + 76, etc.) | `size_table` | No |
| 8 | Herencia para redes de dos especies | `StrongMS.mono` | No |
| 9 | `jacR` es la matriz de derivadas parciales | `jacR_hasDerivAt` | No |
| 10 | 294 + 76 redes de cuatro reacciones, una por una | `CSTR.W4_*`, `CSTR.Unique4.atmostone_4_<id>` | No |

Python, Z3 y programación lineal se usaron solo para **encontrar** testigos, pesos y conjuntos maximales.

## 2. Ataques y resultado

| Ataque | Qué se hizo | Resultado |
|---|---|---|
| ¿El enunciado habla de otra red? | `f2b_check.py` y `f3_check.py` leen los archivos de Lean como texto, sin el generador, y comparan con el catálogo | 76 de 76, 16 de 16, 32 de 32 máscaras |
| ¿Faltan reacciones? | `dirs_complete` y `pairs_complete` en Lean; conteo aparte en Python | 26 dirigidas, 13 pares |
| ¿Falta un conjunto maximal o un átomo? | Se quitó cada uno de los 36 maximales y de los 32 átomos (con sus imágenes) | La cobertura falla las 68 veces |
| ¿Los maximales son correctos? | Recalculados como complementos de conjuntos de choque mínimos, con otro algoritmo | Los mismos 36 |
| ¿El método prueba de más? | Se intentó meter una red multiestacionaria conocida en cada una de las 7 familias | No entra en ninguna |
| ¿Se acepta un testigo falso? | Se cambió una constante de un átomo y de una red de F1 | Lean los rechaza |
| ¿La herencia vale en casos concretos? | 300 redes al azar con un átomo, resueltas con fracciones exactas | 300 de 300 |
| ¿La unicidad se ve en los números? | 216 000 estados en los 36 maximales | Ningún determinante negativo |
| ¿Las tablas del paper dicen lo mismo que Lean? | `f5_check.py` lee el LaTeX de los dos idiomas: átomos, 13 redes, conteos, pesos y testigos; se alteraron cuatro datos | Todo coincide; las cuatro alteraciones se detectan |
| ¿Hay módulos que nadie compila? | `f4_orphans.py` (falla real en la auditoría del paper anterior) | Ninguno |
| ¿Axiomas ocultos? | `AxiomCheck.lean` recorre todas las constantes `CSTR.*` y sus dependencias | Solo `propext`, `Classical.choice`, `Quot.sound` |
| ¿Lean aceptó algo sin pasar por el núcleo? | `leanchecker` repite todas las pruebas | Sin errores |

## 3. Puntos débiles que conviene atacar

1. **Definiciones.** Todo depende de `cx`, `fieldR`, `MultistationaryR`, `dirs` y `HasAtom`. Si una estuviera mal, los teoremas serían ciertos pero hablarían de otra cosa. Son unas 20 líneas; se deben leer a mano.
2. **Constantes como función de la reacción.** En `fieldR` la constante es `k e`. Con repeticiones en la lista, dos copias compartirían constante; por eso los teoremas piden `rx.Nodup`.
3. **Quitar una especie.** `keep` puede dejar reacciones repetidas o de la forma a → a. Las repetidas comparten constante, pero no se pierde generalidad: dos copias con constantes k₁ y k₂ equivalen a dos copias con el promedio.
4. **Definición de átomo.** Se usa "quitar una reacción dirigida o una especie". Conviene compararla con la de Joshi y Shiu (2013).
5. **Herencia restringida.** `StrongMS.mono` pide que los dos estados difieran en ambas especies. Es más débil que el teorema general de la literatura; basta porque los 16 átomos lo cumplen.
6. **"A lo sumo uno" no es "exactamente uno".** Con autocatálisis puede no haber ningún estado. El paper lo dice.
7. **Biestabilidad.** No se decide. El ejemplo del paper (átomo A → A+B ; 2B → A, nunca biestable) es un cálculo a mano, **fuera de Lean**.
8. **Novedad.** Se apoya en una búsqueda bibliográfica. Buscar trabajos previos sobre redes abiertas de dos especies.

## 4. Lo que sigue sin verificar

- **Peng (arXiv:2610.32739).** La lista de sus 27 redes se leyó con una herramienta automática. Falta cotejarla con la Tabla 1 del artículo. No se leyó el texto completo, así que tampoco está confirmado que en su clase todas las especies entren y salgan. No afecta a ningún teorema.
- **Los 681 y 129 del paper** salen de `f1_crosschecks.py`, no de Lean.

## 5. Errores cometidos y corregidos durante el trabajo

- F1: la primera comprobación de cobertura agotaba la memoria; se reescribió con máscaras de bits.
- F2b: en tres casos de borde se eligió mal la desigualdad estricta; Lean los rechazó.
- F2b: se escribió a mano que había 7 redes de una reacción con a lo sumo un estado; son 6. Lean lo rechazó.
- F3: los pesos de F2b cubrían 15 de los 20 conjuntos dirigidos; los otros 5 necesitaron el balance de B sola.
