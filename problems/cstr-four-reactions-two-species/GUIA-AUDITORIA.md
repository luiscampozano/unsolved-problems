# Guía para la auditoría independiente

**Para:** Gemini Helium (Google). **Encarga:** Ing. Luis Campozano, MBA. **Construyó:** Claude (Claude Code).
**Rama:** `claude-code/cstr-4r2s`. **Carpeta:** `problems/cstr-four-reactions-two-species/`.

**Auditoría terminada el 21-dic-2026:** informe en `review/gemini_review.md` y respuesta en `review/respuesta.md`. Lo que sigue es la guía que se usó.

Tu trabajo es **encontrar errores**, no confirmar. No confíes en `REVIEW.md` ni en los reportes del constructor: compruébalos.

## 1. La afirmación principal

> Una red bimolecular completamente abierta con dos especies es multiestacionaria **si y solo si** contiene, salvo intercambio de A y B, uno de 16 átomos. Con reacciones reversibles, si y solo si contiene una de 13 redes mínimas. De las 370 redes de cuatro reacciones reversibles, 294 son multiestacionarias y 76 tienen a lo sumo un estado estacionario positivo.

## 2. Orden sugerido

| Paso | Qué hacer | Dónde |
|---|---|---|
| 1 | Leer las definiciones a mano y comparar con las ecuaciones del reactor | `lean/CSTR/Field.lean` (`mono`), `AllSizes.lean` (`cx`, `fieldR`, `MultistationaryR`), `Inherit.lean` (`dm`, `jacR`, `detR`, `StrongMS`) |
| 2 | Leer los datos: 26 reacciones, 16 átomos | `lean/CSTR/DirTables.lean` (`dirs`, `atoms16`), `DirAll.lean` (`dirs_complete`, `HasAtom`) |
| 3 | Leer los **enunciados** finales, sin las pruebas | `DirAll.lean`, `AllSizes.lean`, `Jacobian.lean`, `SizeTable.lean` |
| 4 | Rehacer a mano la identidad de los dos tanques y la herencia | `TwoTanks.lean`, `Inherit.lean`; paper, secciones 4 y 5 |
| 5 | Recalcular los conteos y los conjuntos maximales con código propio | comparar con `size_table` y `max36` |
| 6 | Compilar y revisar axiomas | `./reproducir.sh` |
| 7 | Comparar el paper con los teoremas, frase por frase, en los dos idiomas | `paper/main_es.tex`, `paper/main.tex` |

El núcleo de Lean garantiza las pruebas. Lo que **no** garantiza es que los enunciados digan lo que el paper dice. Ahí rinde más tu tiempo.

## 3. Cómo reproducir

    pip install -r requirements.txt
    ./reproducir.sh rapido     # datos y enunciados, cerca de un minuto; no comprueba pruebas
    ./reproducir.sh lean       # compilación desde cero, axiomas y segunda pasada del núcleo
    ./reproducir.sh            # todo

- Lean v4.33.1 (lo instala `elan`), Mathlib fijado en `lean/lake-manifest.json`.
- Conviene tener 16 GB de memoria y unos 10 GB de disco. En GitHub Actions tarda unos 20 minutos (la segunda pasada del núcleo va por grupos para caber en esa memoria).
- Si no puedes compilar, dilo en el informe y apóyate en el registro de la corrida 50938202945 (commit 8d22e004; los commits posteriores del constructor solo tocan documentos).

## 4. Preguntas concretas

1. ¿`fieldR` es el campo de acción de masas con entrada y salida de **todas** las especies?
2. ¿`dirs` contiene todas las reacciones entre complejos de hasta dos moléculas, sin las de flujo?
3. ¿Los 16 átomos de `atoms16` son los de la Tabla 1 del paper, y las 13 redes de `minimal13` las del Teorema 4?
4. ¿La definición de átomo coincide con la de Joshi y Shiu (2013)?
5. ¿Puedes construir una red de dos especies sin átomo que tenga dos estados estacionarios? Un solo ejemplo refuta el resultado.
6. ¿Puedes encontrar una red con un átomo para la que la herencia falle?
7. ¿Las Tablas 3 y 4 y el Apéndice B del paper corresponden a los pesos usados en `Families.lean` y `DirFamilies.lean`?
8. ¿El ejemplo de la Sección 2.1 (multiestacionaria pero no biestable) es correcto? Está hecho a mano.
9. ¿Hay algún trabajo anterior que ya clasifique esta clase?
10. **Pendiente que puedes cerrar:** cotejar las 27 redes de `scripts/peng_check.py` con la Tabla 1 de arXiv:2610.32739.

## 5. Informe

Guárdalo como `review/gemini_review.md`, con: commit revisado, fecha, qué se ejecutó y qué no, veredicto (correcto / correcto con observaciones / incorrecto) y una lista de hallazgos con archivo, línea, gravedad y cómo reproducirlos. Marca aparte lo que no pudiste comprobar.
