# Respuesta a la auditoría v2 de Gemini Hydrogen (15-dic-2026)

**Informe:** `2026-12-15-gemini-hydrogen-v2.md`. De 22 afirmaciones: 15 correctas, 6 dudosas y 1 incorrecta. Antes de cambiar nada comprobé cada observación por mi cuenta.

| # | Observación | Verificación propia | Qué se cambió |
|---|---|---|---|
| 4 (incorrecta) | Los comentarios de `Ronda2.lean` y `variantes/unicidad.py` seguían diciendo que la unicidad general "no se formalizó" | **Correcta.** Quedaron desactualizados cuando se agregó `Unicidad.lean` | Ambos comentarios ahora remiten a `Unicidad.caracterizacion`. El diario conserva su texto original, con esta corrección fechada en §12 |
| 20 | El paper decía "todo se pre-registró" y mezclaba análisis exploratorios | **Correcta** | El paper distingue ahora lo pre-registrado (diseño, familias A y B, hipótesis) de lo exploratorio (unicidad general, cruce, distinguibilidad, invariancia). Esto último va marcado "(exploratorio)" |
| 9 | EDT-simétrica solo detecta la simetría a↔b; la equivarianza es redundante | **Correcta.** Repetí el sabotaje en el fragmento 0 de A: sin la restricción, los 9 conteos son idénticos | El paper aclara el alcance. `motor.py` explica que la restricción solo fija el testigo |
| 10 | La regla `lewis` es la generalización SSA (n/N), no algo que Lewis escribiera | **Correcta** | Aclarado en el paper y en `ronda2_abogado_y_clasificacion.md` |
| 16 | La diferencia con Kim (2022) estaba explicada muy escuetamente | **Correcta** | El paper explica ahora que nuestra dominancia es mundo por mundo y que la de Kim añade condiciones evidenciales y de inmodestia: son preguntas distintas |
| 19 | La "(a) condicional sin Conitzer" por invariancia era optimista | **Correcta.** La Regla Mitadista depende por diseño de cómo se individúan las experiencias | Se matizó: es una premisa adicional y fuerte que el doble mitadista puede rechazar |
| 21 | Faltaban dos salidas: planificar desde el domingo y las valoraciones no lineales | **Correcta** | Ambas son ahora objeciones explícitas del abogado del diablo. El teorema de unicidad declara su supuesto de valoración lineal |
| Recomendación 5 | Compilar Lean en CI antes del DOI | **Ya se cumplía.** Las corridas de `filosofia-sb` en e722745f, e9d0cdb6 y 415e987d compilaron `Unicidad.lean` y `Libros.lean`, con 42 de 42 teoremas sin `sorry` | Se vuelve a verificar con este commit |

**Sin cambios:** las 15 afirmaciones correctas, entre ellas todos los teoremas, los conteos de las familias A y B, los libros mínimos, la exactitud, los problemas hermanos y los DOI.
