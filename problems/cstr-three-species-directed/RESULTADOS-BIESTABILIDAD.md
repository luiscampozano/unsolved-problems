# Resultados: redes biestables mínimas con tres y cuatro reacciones

Autor: Ing. Luis Campozano, MBA. Clase: CSTR de tres especies, reacciones con a lo sumo dos moléculas por lado (84 reacciones dirigidas), acción de masas.
«Mínima»: biestable y ninguna subred propia lo es. Todo se cuenta salvo permutación de las especies. Para auditar: `GUIA-AUDITORIA-BIESTABILIDAD.md`. Paper (DOI [10.5281/zenodo.25661983](https://doi.org/10.5281/zenodo.25661983)): `paper-biestabilidad/`.
Auditoría de Gemini Helium: `review/gemini_review_biestabilidad.md`, y la respuesta en `review/respuesta_gemini_biestabilidad.md`.

## Demostrado en Lean (sin `sorry`, sin `native_decide`, solo axiomas estándar)

1. Una red de la clase con tres reacciones o menos es biestable si y solo si contiene una de 261 redes: 10 de dos reacciones y 251 de tres (`bistable_three_iff`).
2. Las mínimas con tres reacciones son exactamente **251**: 78 átomos y 173 que no lo son (`minimal_three_iff`, `min3_count`, `min3_distinct`). Corrida de Actions 51879447646.
3. Dos estados con determinante negativo que coinciden en alguna especie se cambian por dos que difieren en todas, o que coinciden solo en una especie autónoma (`uncoincide`).
4. Las 6 921 redes de cuatro reacciones de `Four.lean` son biestables, mínimas y distintas entre sí salvo permutación (`min4_minimal`, `min4_count`, `min4_distinct`). Corrida de Actions 51894699999,
   474 módulos. **Lean no dice que sean todas**: que no haya más es un cálculo (abajo).
5. El criterio del punto medio es correcto (`Mid.not_bistable_mid`) y excluye 67 redes de cuatro reacciones (`not_bistable_mid4`, `mid4_count`).
6. El argumento del polinomio en una concentración es correcto para los reactivos A, A+B, 2B, B+C (`Desc.not_bistable_desc`) y excluye 54 redes de cuatro reacciones (`not_bistable_poly4`, `poly4_count`).
   Corrida de Actions de 5 y 6: 51957287997, 520 módulos.

## Calculado con aritmética exacta (no está en Lean)

Las redes biestables mínimas de cuatro reacciones son exactamente **6 921**.

| Grupo | Redes |
|---|---|
| Redes de cuatro reacciones | 322 854 |
| − sin átomo (nunca tienen dos estados estacionarios no degenerados) | 235 482 |
| − átomos de cuatro reacciones (ya decididos: 154 biestables) | 515 |
| − con una subred biestable de dos o tres reacciones (no son mínimas) | 47 765 |
| − con un solo reactivo de dos moléculas | 12 368 |
| **= por examinar** | **26 724** |
| biestables, con testigo exacto | 6 767 |
| no biestables, certificado por conos | 18 616 |
| no biestables, por el polinomio (en Lean: `not_bistable_poly4`) | 54 |
| no biestables, una especie no cambia: catálogo de dos especies | 1 220 |
| no biestables, criterio del punto medio (en Lean: `not_bistable_mid4`) | 67 |
| **no decididas** (`catalog/no_decididas4.txt`, vacío) | **0** |

Total de mínimas con testigo: 154 átomos + 6 767 = 6 921.

Ninguna red queda sin decidir: el total es exacto, condicionado a que los cálculos de abajo sean correctos.

**Las últimas 67.** Hasta el 25 de diciembre quedaban 67 redes sin decidir. Se cerraron el 26 con un método nuevo en este trabajo, el **criterio del punto medio** (`docs/METODO-PUNTO-MEDIO.md`): con reactivos
de a lo sumo dos moléculas la matriz jacobiana es lineal en el estado, y en el punto medio de dos estados anula su diferencia. De ahí sale un polinomio S que tendría que ser negativo si los dos estados fueran
estables, y una identidad exacta prueba que no lo es. Son 1 608 celdas (24 por red) y 1 739 identidades con enteros (1 736 con un peso y 3 con dos). Ninguna de las 67 es biestable. La lista de las 67 está en `catalog/redes_medio4.txt`.

**De qué depende la parte negativa.** De tres piezas que no están en Lean: `verifica_conos4.py`, que comprueba los 18 616 certificados por conos con enteros y no usa el programa que los busca;
la cuenta de `redes4_lista.py`; y la reducción de las 1 220 redes planas al catálogo de dos especies (`redes4_planas.py`). Sí están en Lean el catálogo de dos especies, el paso de «los dos estados difieren en
las tres especies» (`uncoincide`), el criterio del punto medio con sus 67 redes y, desde el 26 de diciembre, el argumento del polinomio con sus 54.

**Segunda comprobación.** El auditor escribió programas propios (`review/gemini/audit_counts4.cpp`, `audit_conos4.py`, `audit_partition_and_witnesses.py`) y rehízo las tres piezas: la cuenta hasta las 26 724, los 18 616 certificados y la
reducción de las 1 220. Sin diferencias. Eso reduce el riesgo de un error de programa, pero no convierte el cálculo en demostración.

**El método del punto medio no sirve para todo.** Es una condición suficiente. No descarta ninguna red biestable (7 004 testigos cumplen exactamente las desigualdades que exige el criterio, y el buscador falla, como debe,
en 45 de 45 redes biestables), pero tampoco sale en todas las que no lo son.

**Búsqueda de contraejemplos.** En 18 611 redes certificadas se buscaron dos estados con determinante negativo (justo lo que el certificado prohíbe): 60 arranques de 800 generaciones por red, ninguno.
Con el mismo esfuerzo se hallan 398 de 400 redes biestables conocidas.

**Controles.** A ciegas, el buscador halló 172 de 173 redes de tres reacciones, 142 de 154 átomos de cuatro y 100 de 100 redes de dos especies. Las 13 que faltaban quedaron
sin certificado (el método no las daba por «no biestables»), y una búsqueda más larga, ya sin ser a ciegas, las halló todas. Ninguna red biestable conocida recibió certificado de lo contrario.

## Cinco reacciones o más

- **Demostrado antes:** hay 110 átomos biestables de cinco reacciones; con dos especies hay 18 mínimas de cinco.
- **Calculado, en una muestra:** de 36 676 redes de cinco reacciones sorteadas (36 653 distintas), 3 000 cumplen las condiciones para examinarlas (contienen un átomo, no son átomos, no contienen ninguna de las
  biestables conocidas de dos, tres o cuatro reacciones, tienen al menos dos reactivos distintos de dos moléculas y cambian las tres especies). En **180** hay testigo exacto de biestabilidad
  (`catalog/biestables5_muestra.txt`, 179 clases). Su minimalidad depende de la lista de cuatro reacciones, que ya está completa.
  Las otras 2 820 no se decidieron.
- **Conjetura:** hay muchas mínimas de cinco reacciones además de los átomos, del orden de 25 000 o más si la muestra es representativa. Es una estimación gruesa por muestreo, no un resultado.
  Con seis o más reacciones no se probó nada.

## Límites

- Nada de esto cubre más de tres especies ni reacciones con más de dos moléculas por lado.
- «Biestable» es la definición `Bistable` de Lean: dos estados estacionarios positivos distintos y linealmente estables para las mismas constantes.
- Lo que se hizo distinto de lo pedido está en el diario, sección «Cambios y omisiones».
