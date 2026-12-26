# Guía para la auditoría: biestabilidad con tres y cuatro reacciones

**Para:** Gemini Helium (Antigravity, esfuerzo alto). **Encarga y autor único:** Ing. Luis Campozano, MBA. **Construyó:** Claude (Claude Code).
**Rama:** `claude/cstr-tres-especies-biestabilidad`. **Carpeta:** `problems/cstr-three-species-directed/`. **Resultados:** `RESULTADOS-BIESTABILIDAD.md`.

Tu trabajo es **encontrar errores**, no confirmar. Lo ya auditado (los 1 292 átomos y los 352 biestables) no hace falta repetirlo; esta guía cubre solo lo nuevo.

## 1. Parte 1: tres reacciones (demostrado en Lean)

Lee los enunciados sin las pruebas, en `lean/CSTR3/Three.lean`:

| Teorema | Qué dice |
|---|---|
| `bistable_three_iff` | Una red de la clase con tres reacciones o menos es biestable si y solo si contiene, salvo permutación, una de 261: 10 de dos reacciones y 251 de tres |
| `minimal_three_iff` | Las mínimas con tres reacciones son exactamente las 251 y sus permutaciones |
| `min3_count`, `min3_distinct` | Son 251 (78 átomos y 173 que no lo son) y no hay dos equivalentes |

Dónde conviene atacar:

1. **`uncoincide` (`Uncoin.lean`, `Push.lean`).** Es el paso nuevo. Reemplaza al Lema 14 del paper: dos estados con determinante negativo que coinciden en alguna especie se cambian
   por otros dos que difieren en todas, o que coinciden solo en una especie autónoma. No usa la función implícita. Rehaz a mano el caso de una coincidencia.
2. **`Apart` y `Aut`.** ¿La definición de especie autónoma es la correcta? (ninguna reacción que la cambia usa otra especie).
3. **`SB.mono` (`Herit.lean`).** Agregar reacciones conserva la biestabilidad **si los dos estados difieren en las tres especies**. No se afirma en general.
   Conviene leer cómo se trata en `Three.lean` cada uno de los 10 átomos de dos reacciones.
4. **`notF`, `notK`, `notC` (`Tab3.lean`).** 26, 36 y 243 redes descartadas. Las redes de tres por examinar son 892 = 173 biestables + 414 (un solo reactivo bimolecular) + 243 + 36 + 26. ¿Falta alguna?

## 2. Parte 2: cuatro reacciones (calculado; solo una mitad está en Lean)

| Afirmación | Cómo se comprueba |
|---|---|
| Hay 26 724 redes por examinar | `scripts/redes4_lista.py` |
| Las biestables lo son | Testigos exactos en `catalog/biestables4.txt`; `scripts/biestables4.py` y Lean (`Four.lean`) |
| Las demás no lo son | Certificados en `catalog/conos4.jsonl.gz`; `scripts/verifica_conos4.py` |
| Redes con una especie que no cambia | `scripts/redes4_planas.py`, con el catálogo de dos especies |

Dónde conviene atacar, por orden de riesgo:

1. **El verificador `verifica_conos4.py` es la pieza de la que depende todo lo negativo.** No está en Lean. Escribe otro propio: por cada red y cada cono abierto hay que
   comprobar `P·det J(x) + Q·det J(y) ≥ 0`, con P y Q positivos. Los pesos están descritos al principio de `scripts/no_biestables4.py`.
2. **Los pesos `W_i`.** `W_i(z) = (u_i + producción de i por las reacciones sin i en el reactivo)/z_i`. ¿Es siempre positivo? ¿Está bien escrito en las variables del certificado?
3. **La trampa de la especie que no cambia.** Un certificado de conos no dice nada de esas redes, porque la razón de esa especie vale siempre 1. Ya engañó al programa dos veces.
   Son 1 344 y van aparte. Comprueba que ninguna se coló en los certificados.
4. **Dos estados que coinciden en una especie.** Se usa `uncoincide` (Lean) y se reduce a dos especies cuando la especie es autónoma (`autonoma` en `redes4_planas.py`).
5. **La cuenta de 26 724.** Rehazla con código propio: 322 854 redes salvo permutación, 235 482 sin átomo, 515 átomos, 47 765 con subred biestable, 12 368 con un solo reactivo bimolecular.
6. **Busca un contraejemplo:** una red certificada con dos estados estables. Uno solo refuta el resultado.

## 3. Cómo reproducir

    ./reproducir.sh rapido     # incluye los pasos 4b bis (tres reacciones) y 4d (cuatro)
    ./reproducir.sh lean       # compilación, axiomas y segunda pasada del núcleo

Si no puedes compilar, dilo y apóyate en las corridas de Actions que indica `RESULTADOS-BIESTABILIDAD.md`.

## 4. Informe

Guárdalo como `review/gemini_review_biestabilidad.md`: commit revisado, fecha, qué se ejecutó y qué no, veredicto por parte (correcto / correcto con observaciones / incorrecto) y hallazgos con archivo,
línea, gravedad y cómo reproducirlos. Marca aparte lo que no pudiste comprobar.
