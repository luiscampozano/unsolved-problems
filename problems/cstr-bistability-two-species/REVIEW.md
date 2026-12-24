# Revisión adversarial propia (antes de la auditoría externa)

La escribió el constructor (Claude) buscando fallas en su propio trabajo. **No reemplaza la auditoría independiente.** Para auditar, empezar por `GUIA-AUDITORIA.md`.

## 1. Qué se afirma y dónde está

| # | Afirmación | Teorema de Lean (`Bistab.`) |
|---|---|---|
| 1 | Biestable ⇔ contiene una de las 162, salvo A↔B | `classification` |
| 2 | Lo mismo con d₁ = d₂ | `classification_eq` |
| 3 | Las mínimas son exactamente las 162 y sus imágenes | `minimal_iff`, `minimal162_minimal`, `antichain` |
| 4 | 44, 100 y 18 redes de 3, 4 y 5 reacciones; 27, 68 y 10 sin el complejo 0 | `minimal_sizes` |
| 5 | Con menos de tres reacciones no hay biestabilidad | `three_le` |
| 6 | Agregar reacciones conserva la biestabilidad | `Bistable.mono`, `BistableEq'.mono` |
| 7 | La traza es siempre negativa | `trace_neg` |
| 8 | Dos estados distintos difieren en las dos especies | `states_ne` |
| 9 | El jacobiano son las derivadas parciales; "estable" es parte real negativa | `jacobian`, `stable_iff` |

Las filas 6, 7 y 8 ya estaban en Peng para su clase; ver `LITERATURA.md`.

**Fuera de Lean:** la tabla de conteos por tamaño, los 15 patrones, el ejemplo hecho a mano y la comparación con la tabla de Peng. Son cálculos en Python o a mano.

## 2. Ataques y resultado

| Ataque | Qué se hizo | Resultado |
|---|---|---|
| ¿El código encuentra lo conocido? | Las 681 redes de Peng, con código propio | Las mismas 27, una por una |
| ¿Se acepta un testigo falso? | Se cambió una constante en `Witness.lean` (7/80 por 7/81) | Lean lo rechaza |
| ¿Se acepta una cobertura incompleta? | Se cambió una hoja del árbol | Lean lo rechaza |
| ¿Las familias prueban de más? | Se intentó meter una red biestable en cada familia | No entra en ninguna |
| ¿Los testigos de Lean son los del catálogo? | `f5_check.py` lee los archivos de Lean como texto y rehace los balances con fracciones | 162 de 162 |
| ¿Las listas son coherentes? | `f3_check.py`, sin código compartido con la búsqueda | 324 testigos; ninguna mínima contiene a otra; cobertura completa |
| ¿Hay biestabilidad escondida en los maximales? | Búsqueda numérica en los 33, hasta 1500 arranques | Ninguna |
| ¿Axiomas ocultos? | `AxiomCheck.lean` recorre todas las constantes | Solo `propext`, `Classical.choice`, `Quot.sound` |
| ¿Lean aceptó algo sin pasar por el núcleo? | `leanchecker` en los 13 módulos y en los 3 heredados | Sin errores |

## 3. Puntos débiles que conviene atacar

1. **Novedad.** Hay un manuscrito cercano sin leer (Lixiviant). Es el punto más débil.
2. **Definiciones.** Todo depende de unas 60 líneas de `Defs.lean`. Si una estuviera mal, los teoremas hablarían de otra cosa.
3. **Constantes como función de la reacción.** La constante es `k e`; por eso los teoremas piden una lista sin repeticiones (`Nodup`).
4. **Estabilidad estricta.** Un estado con determinante cero no cuenta.
5. **Dependencia del trabajo anterior.** 20 de los 33 conjuntos usan los pesos de `CSTR.DirFamilies`. Lean los vuelve a comprobar.
6. **La tabla de conteos** no está en Lean.

## 4. Errores cometidos y corregidos

- La primera búsqueda dio 22 de las 27 redes de Peng: fijaba tres estados al azar y perdía las redes con un solo término no lineal. Se cambió el método.
- Aparecieron testigos falsos por redondeo. Desde entonces solo cuentan los exactos.
- El diario decía que con salidas iguales haría falta la función implícita. No hace falta; se corrigió.
- El borrador auditado no decía que varios hechos generales ya estaban en Peng (Lema 3 y Teorema 2). La auditoría no lo señaló; el constructor lo vio después y lo corrigió.
- Al compilar en Lean hubo errores de escritura (una letra de signo en el lema del cúbico y un intercambio A↔B mal enlazado). Lean los rechazó y se corrigieron.
