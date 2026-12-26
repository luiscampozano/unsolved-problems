# Revisión adversarial propia (antes de la auditoría externa)

La escribió el constructor (Claude) buscando fallas en su propio trabajo. **No reemplaza la auditoría independiente.** Para auditar, empezar por `GUIA-AUDITORIA.md`.

## 1. Qué se afirma y dónde está

| # | Afirmación | Teorema de Lean (`CSTR3.`) |
|---|---|---|
| 1 | Multiestacionaria ⇔ contiene un átomo, con cualquier número de reacciones | `classification` |
| 2 | Las mínimas son exactamente los 1 292 átomos y sus imágenes | `minimal_iff`, `atom_minimal`, `atom_ms` |
| 3 | No hay dos átomos equivalentes; 22, 397, 515 y 358 | `atom_distinct`, `size_table` |
| 4 | Agregar reacciones conserva la multiestacionariedad | `ms_of_feas`, `Feas.mono`, `MS.mono` |
| 5 | La tabla de 84 reacciones es la clase completa | `isRx_iff`, `rx_length` |
| 6 | Un átomo es biestable si y solo si es uno de 352: 10, 78, 154 y 110 | `bistable_iff`, `bist_sizes`, `partition` |
| 7 | Routh–Hurwitz implica autovalores con parte real negativa | `stable_of_hur` |
| 8 | El jacobiano son las derivadas parciales | `jac_hasDerivAt` |
| 9 | Con un solo reactivo bimolecular no hay biestabilidad; se aplica a 416 átomos | `not_bistable_of_one_source`, `not_bistable_atoms`, `oneSrc_count` |
| 10 | Con dos reacciones, son biestables exactamente 10 redes | `bistable_two_iff`, `Bistable.perm` |
| 11 | 519 átomos no son biestables, por certificados en conos; 4 por especie sin cambio; el 113 aparte | `not_bistable_cones`, `KB.not_bistable_4`, `KB.not_bistable_113` |
| 12 | Las redes biestables mínimas de tres reacciones son exactamente 251, salvo permutación | `bistable_three_iff`, `minimal_three_iff`, `min3_count`, `min3_distinct` |
| 13 | 6 921 redes de cuatro reacciones son biestables, mínimas y distintas salvo permutación (no dice que sean todas) | `min4_minimal`, `min4_count`, `min4_distinct` |
| 14 | El criterio del punto medio es correcto y excluye 67 redes de cuatro reacciones | `Mid.not_bistable_mid`, `not_bistable_mid4`, `mid4_count` |
| 15 | El argumento del polinomio es correcto y excluye otras 54 | `Desc.not_bistable_desc`, `not_bistable_poly4`, `poly4_count` |

**Fuera de Lean:** que no haya más redes biestables mínimas de cuatro reacciones (calculado con aritmética exacta; ninguna sin decidir; 18 616 descartes por conos), no degeneración, redes reversibles mínimas, tamaños máximos, noción E y reparto por número de especies.

## 2. Ataques y resultado

| Ataque | Qué se hizo | Resultado |
|---|---|---|
| ¿El código encuentra lo conocido? | Dos especies: enumeración directa | Los 16 átomos |
| ¿Coincide con el trabajo anterior? | 1 863 redes de tres reversibles, una por una | 1 022 y 841, sin discrepancias |
| ¿Coincide con Joshi y Shiu (2013)? | Átomos que caben en dos pares reversibles, con su noción de contener | Los mismos 11 |
| ¿Son correctos los máximos 48 y 15? | La misma pregunta como fórmula lógica, resuelta con CaDiCaL | Hay redes con 48 y 15; no las hay con 49 ni 16 |
| ¿Hay errores compartidos entre programas? | `verifica.py`, sin código común | Todo pasa |
| ¿Algún contraejemplo? | 600 reactores al azar sin átomos | Ninguno con dos estados; el detector ve los dos en 100 de 100 átomos |
| ¿Algún peso vale de más? | 1 499 pesos en 4 497 puntos racionales | Ninguno |
| ¿Los pesos contradicen a los átomos? | Se buscó un átomo que cupiera en un peso de cada una de las 69 regiones | Ninguno |
| ¿Se acepta un árbol falso? | Se cambió una instrucción de un estrato | Lean lo rechaza |
| ¿Se acepta un peso falso? | Se cambió el signo de un coeficiente; aparte, se agregó una reacción a lo que cubre | Lean rechaza los dos |
| ¿Se acepta un testigo biestable falso? | Se cambió una concentración | Lean lo rechaza |
| ¿Los archivos generados salen del catálogo? | `reproducir.sh rapido` los rehace y compara | Sin diferencias |
| ¿Axiomas ocultos? | `AxiomCheck.lean` recorre todas las constantes | Solo `propext`, `Classical.choice`, `Quot.sound` |
| ¿La búsqueda de biestables ve lo conocido? | Las 162 redes biestables mínimas de dos especies | Las 162 con candidato numérico |
| ¿Se acepta un certificado de conos falso? | Ocho alterados: falta un cono, otra desigualdad, átomo biestable, signo al revés, árbol incompleto, hoja repetida, archivo sin certificados, certificado vacío (`scripts/rechazo_conos.py`) | `verifica_conos.py` rechaza los ocho. Al principio aceptaba dos: ver la sección 4 |
| ¿Y Lean? | Cuatro cambios en `C19_00.lean`: una reacción, un factor, un signo y la máscara de una red | Lean rechaza los cuatro |
| ¿Coinciden las biestables de tres reacciones con el trabajo de dos especies? | Las que usan solo dos especies, red por red (`scripts/control_dos_especies.py`) | Las mismas 44 |
| ¿Alguna red de tres reacciones descartada es biestable? | Búsqueda al azar en las 892, sin mirar cómo se decidieron (`scripts/contraste3.py`) | Encuentra 170 de las 173 biestables y ninguna de las 719 descartadas |
| ¿El criterio del punto medio descarta alguna biestable? | Se evaluó con fracciones en los 7 004 testigos cuyos dos estados difieren en las tres especies, y se dejó al buscador intentar 45 redes biestables | Los 7 004 cumplen lo que el criterio exige; las 45 quedan sin certificado |
| ¿Se acepta un certificado del punto medio falso? | Cinco alteraciones en 80 certificados (`scripts/control_medio.py rechazo`) | Se rechazan todas, salvo 18 que siguen siendo pruebas válidas (celdas vacías) |
| ¿Y Lean? | Seis alteraciones de un certificado del punto medio: un coeficiente, un producto, h = 0, otros signos, otra celda, otra reacción | Lean rechaza las seis y acepta el original |

## 3. Puntos débiles que conviene atacar

1. **Novedad.** Búsqueda corta y casi todo por resumen. Lixiviant sigue sin leer.
2. **Definiciones.** Todo depende de unas 40 líneas de `Base.lean`, `Table.lean` y `Core.lean`.
3. **Noción de contener.** Con otra noción la lista cambia (1 237). Hay que leer siempre "salvo permutación, quitando reacciones".
4. **Máximos 48 y 15.** Dos métodos coinciden, pero no están en Lean, y no se guardó el certificado de CaDiCaL.
5. **Biestabilidad de los átomos.** Está en Lean, pero los certificados son muchos (283 archivos generados). Conviene leer `Bad.lean` (qué es `Bad`), `ConeOK` y `FaceOK` en `Region.lean` y `bistable_iff` en `NoBistAll.lean`.
6. **Redes biestables de tres reacciones (251).** Ya están en Lean (`Three.lean`). Lo más nuevo y menos revisado es `uncoincide` (`Uncoin.lean`), que reemplaza al Lema 14. Sigue siendo recomendable rehacer con otro programa las 36 redes de la cúbica y las 26 de dos especies.
7. **Casi toda la parte negativa de cuatro reacciones sigue fuera de Lean.** De las 19 957 redes descartadas, 121 tienen su prueba en Lean (67 por el punto medio y 54 por el polinomio). El resto depende de `redes4_lista.py`, `verifica_conos4.py` y `redes4_planas.py`. Gemini rehízo las tres cuentas con programas propios, sin diferencias (`review/gemini_review_biestabilidad.md`).
8. **La lista de Joshi y Shiu** se tomó de la transcripción del primer trabajo, no del artículo.

## 4. Errores cometidos y corregidos

- **Dos en el criterio del punto medio.** La primera versión llevaba el signo del polinomio al revés; lo delató un mapa punto a punto, y se rehízo todo. Después, el verificador no rechazaba las redes con una especie autónoma, donde el criterio no dice nada; lo descubrió el control con redes biestables. Ninguna de las 67 redes tiene una.
- **Encontrado por Gemini (hallazgo 1, mayor).** En las 243 redes de tres reacciones descartadas con conos, el programa comprobaba bien el caso en que los dos estados coinciden en una especie, pero ni el paper ni el programa decían por qué esa comprobación basta. Ahora es el Lema 14 del paper, con demostración a mano; desde el 25-dic hay otra prueba, en Lean y sin función implícita (`uncoincide`). La lista de 251 no cambió. Respuesta completa a la auditoría: `review/respuesta_gemini.md`.
- La primera búsqueda con dos especies daba 12 átomos falsos por redondeo del símplex. Se recalcula por sustitución.
- La búsqueda numérica se dio por terminada dos veces antes de tiempo. El último átomo estaba detrás de un peso que las muestras aceptaban y la aritmética exacta rechazó.
- Los primeros 577 pesos cubrían los conos abiertos, pero no todos los bordes. Se pasó a 69 regiones y 1 499 pesos.
- Los testigos de 21 átomos tenían jacobiano singular en uno de los estados. Se buscaron otros; ahora los 1 292 tienen un testigo no degenerado.
- Tres corridas de Actions fallaron mientras se depuraba Lean, y otra (51801759183) porque la revisión de axiomas nombraba teoremas que `CSTR3.lean` aún no importaba. Se corrigió en el commit siguiente.
- La primera búsqueda de biestables se daba por casi completa y no lo estaba: un segundo buscador encontró 23 más en ocho minutos. Se llegó a 352 por la tarde; ahora el número es exacto, porque los otros 940 están descartados.
- **El verificador de conos aceptaba certificados vacíos.** Faltaba exigir que estuvieran todos los conos y tratar el caso en que una especie no participa: su cociente vale siempre 1 y las desigualdades del cono son imposibles, así que el certificado no dice nada. Lo mostró la prueba negativa, a las 13:52. En las redes de tres reacciones afectaba a 75: 44 eran biestables. Entre los átomos no cambió nada: los 523 pasan la comprobación corregida, y en Lean ese caso va aparte (`faces_ok`, `inert`).
- Los márgenes de los dos buscadores tenían signo contrario y el certificador ignoró los primeros candidatos del segundo. Se detectó porque el conteo no cuadraba.
