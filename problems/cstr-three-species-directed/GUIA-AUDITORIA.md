# Guía para la auditoría independiente

**Para:** Gemini Helium (Google). **Encarga:** Ing. Luis Campozano, MBA. **Construyó:** Claude (Claude Code).
**Rama:** `claude/cstr-tres-especies`. **Carpeta:** `problems/cstr-three-species-directed/`.

Tu trabajo es **encontrar errores**, no confirmar. No confíes en `REVIEW.md` ni en los reportes del constructor: compruébalos.

## 1. La afirmación principal

> Una red bimolecular completamente abierta con tres especies, con cualquier número de reacciones dirigidas, es multiestacionaria **si y solo si** contiene, salvo permutación de A, B y C, uno de 1 292 átomos: 22 de dos reacciones, 397 de tres, 515 de cuatro y 358 de cinco.

"Contiene" significa **subconjunto de reacciones** (noción R). No es la red incrustada de Joshi y Shiu (noción E), que da 1 237.

## 2. Orden sugerido

| Paso | Qué hacer | Dónde |
|---|---|---|
| 1 | Leer a mano las definiciones y compararlas con el reactor | `lean/CSTR3/Base.lean`: `IsRx`, `mono`, `dl`, `field`, `MS` |
| 2 | Ver qué quiere decir `HasAtom` y que la tabla de 84 reacciones es la clase completa | `Table.lean` (`rx`, `isRx_iff`), `Core.lean` (`HasAtom`, `atom`) |
| 3 | Leer los **enunciados** finales, sin las pruebas | `Main.lean` (`classification`, `MS.mono`), `Min.lean` (`minimal_iff`, `atom_distinct`, `size_table`), `BistData.lean`, `NoBistAtoms.lean`, `NoBistAll.lean` (`bistable_iff`) |
| 4 | Rehacer a mano la herencia con una concentración igual | `Feas.lean` (`ms_of_feas`); paper, Lema 7 |
| 5 | Rehacer a mano el lema de los pesos | `Cert.lean` (`dual`); paper, Lema 8 |
| 6 | Revisar que las 69 regiones cubren todo | `Geo.lean`; paper, sección 5 |
| 7 | Buscar un contraejemplo con código propio | una red sin átomo con dos estados, o un átomo que no lo sea |
| 8 | Compilar y revisar axiomas | `./reproducir.sh` |
| 9 | Comparar el paper con los teoremas, frase por frase, en los dos idiomas | `paper/main_es.tex`, `paper/main.tex` |

El núcleo de Lean garantiza las pruebas. Lo que **no** garantiza es que los enunciados digan lo que dice el paper. Ahí rinde más tu tiempo.

## 3. Cómo reproducir

    pip install -r requirements.txt
    ./reproducir.sh rapido     # datos, generadores y controles: unos dos minutos
    ./reproducir.sh lean       # compilación desde cero, axiomas y segunda pasada del núcleo
    ./reproducir.sh            # todo

- Lean v4.33.1 (lo instala `elan`), Mathlib fijado en `lean/lake-manifest.json`. Conviene tener 16 GB de memoria y 10 GB de disco.
- En GitHub Actions todo se reparte en ocho máquinas y tarda unos 33 minutos, con la segunda pasada del núcleo. En un solo equipo hay que contar con unas horas.
- Si no puedes compilar, dilo en el informe y apóyate en el registro de la corrida que indica `TABLERO.md`.

## 4. Preguntas concretas

1. ¿`field` es el campo de acción de masas con entrada y salida de las **tres** especies, con tasas independientes?
2. ¿Son 84 las reacciones, y falta o sobra alguna? (90 pares ordenados menos 6 de flujo.)
3. `MS` pide dos estados distintos, que pueden coincidir en una o dos concentraciones. ¿Lo dice igual el paper?
4. ¿Es correcta la prueba de la herencia cuando λₑ = 1? ¿Cubre el caso en que la reacción nueva usa la especie que no participaba?
5. ¿Puedes construir una red sin átomo con dos estados? Un solo ejemplo refuta el resultado.
6. ¿Coinciden los átomos con lo ya publicado? Con la noción E, los que caben en dos pares reversibles son 11, los mismos de la figura 3 de Joshi y Shiu (`scripts/joshi_shiu.py`). Usa la transcripción del primer trabajo, hecha desde una captura: conviene cotejarla con el artículo.
7. ¿La lista del Apéndice A del paper es la de `AtomData.lean`?
8. ¿Es correcto el Teorema 10 (con un solo reactivo de dos moléculas no hay biestabilidad)? Está en Lean y la prueba cabe en un párrafo. ¿Ya era conocido?
   ¿Y el Teorema 9 (`bistable_iff`)? Son 352 biestables y 940 que no. La prueba está en Lean; revisa que `Bistable` (`Bist.lean`) diga lo que dice el paper y que el Lema 12 esté bien contado.
   Las 251 redes biestables mínimas de tres reacciones ya están en Lean. Eso y las redes de cuatro reacciones tienen su propia guía: `GUIA-AUDITORIA-BIESTABILIDAD.md`. Sigue siendo recomendable rehacer con otro programa `scripts/redes3_cubica.py` (36 redes) y `scripts/redes3_planas.py` (75 redes de dos especies).
9. ¿Es correcto que ninguna red sin átomos tiene más de 48 reacciones, ni más de 15 pares reversibles? Lo dan dos métodos (HiGHS y CaDiCaL), pero no está en Lean.
10. ¿Hay algún trabajo anterior que ya clasifique esta clase, o que ya muestre redes biestables de dos reacciones completamente abiertas? Falta leer a Lixiviant (2026).

## 5. Informe

Guárdalo como `review/gemini_review.md`, con: commit revisado, fecha, qué se ejecutó y qué no, veredicto (correcto / correcto con observaciones / incorrecto) y una lista de hallazgos con archivo, línea, gravedad y cómo reproducirlos. Marca aparte lo que no pudiste comprobar.
