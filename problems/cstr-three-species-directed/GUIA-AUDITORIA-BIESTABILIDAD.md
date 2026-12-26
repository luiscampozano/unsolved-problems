# Guía para la auditoría: biestabilidad con tres y cuatro reacciones

**Para:** Gemini Helium (Antigravity, esfuerzo alto). **Encarga y autor único:** Ing. Luis Campozano, MBA. **Construyó:** Claude (Claude Code).
**Rama:** `claude/cstr-tres-especies-biestabilidad`. **Carpeta:** `problems/cstr-three-species-directed/`. **Resultados:** `RESULTADOS-BIESTABILIDAD.md`.

Tu trabajo es **encontrar errores**, no confirmar. Lo ya auditado (los 1 292 átomos y los 352 biestables) no hace falta repetirlo; esta guía cubre solo lo nuevo.

## 0. Primero: qué se hizo distinto de lo pedido

El diario (`journal/2026-12-25-cstr-tres-especies-biestabilidad.md`) tiene una sección **«Cambios y omisiones»**. Compruébala contra los archivos y contra `git log`, punto por punto:
las horas de los commits, los archivos modificados (`git diff --name-status origin/main...HEAD`), los casos que cada programa descarta y los límites de cada prueba.
Si encuentras un cambio o una omisión que no esté ahí, es un hallazgo **mayor**. Cada programa que transforma datos imprime una línea `BALANCE` (entran, salen, por qué se descartó cada grupo) y se detiene
si no cuadra (`scripts/cuenta.py`). Comprueba que los balances se siguen uno de otro; `scripts/cuentas4.py` hace la cuenta global.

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
| Las demás no lo son | Certificados en `catalog/conos4.jsonl.gz` (`scripts/verifica_conos4.py`) y, en unas pocas, `catalog/polinomio4.json` (`scripts/polinomio4.py comprueba`) |
| Las que no se pudieron decidir | `catalog/no_decididas4.txt`, si no está vacío. No se afirma nada de ellas |
| Redes con una especie que no cambia | `scripts/redes4_planas.py`, con el catálogo de dos especies |

Dónde conviene atacar, por orden de riesgo:

1. **El verificador `verifica_conos4.py` es la pieza de la que depende todo lo negativo.** No está en Lean. Escribe otro propio: por cada red y cada cono abierto hay que
   comprobar `P·det J(x) + Q·det J(y) ≥ 0`, con P y Q no negativos y no los dos nulos. Los pesos están descritos al principio de `scripts/no_biestables4.py`; el peso Delta,
   en `lista_delta` de `scripts/verifica_conos.py`: comprueba que Delta es de verdad positivo en todos los estados y no solo de signo fijo en las variables del buscador.
2. **Los pesos `W_i`.** `W_i(z) = (u_i + producción de i por las reacciones sin i en el reactivo)/z_i`. ¿Es siempre positivo? ¿Está bien escrito en las variables del certificado?
3. **La trampa de la especie que no cambia.** Un certificado de conos no dice nada de esas redes, porque la razón de esa especie vale siempre 1. Ya engañó al programa dos veces.
   Son 1 344 y van aparte. Comprueba que ninguna se coló en los certificados.
4. **Dos estados que coinciden en una especie.** Se usa `uncoincide` (Lean) y se reduce a dos especies cuando la especie es autónoma (`autonoma` en `redes4_planas.py`).
5. **El descarte por polinomio (`polinomio4.py`).** Argumento de media página, escrito al comienzo del programa y **no demostrado en Lean**: si todos los reactivos de dos moléculas comparten una especie,
   los estados son raíces de un polinomio p con p' = ±det J, y dos estados estables exigen tres cambios de signo. Rehaz la identidad p' = ±det J y el caso det J = 0.
6. **La sensibilidad del buscador.** A ciegas no halló 1 de 173 redes de tres reacciones ni 12 de 154 átomos de cuatro. Por eso «no hallada» nunca se cuenta como «no biestable».
7. **La cuenta de 26 724.** Rehazla con código propio: 322 854 redes salvo permutación, 235 482 sin átomo, 515 átomos, 47 765 con subred biestable, 12 368 con un solo reactivo bimolecular.
8. **Busca un contraejemplo:** una red certificada con dos estados estables. Uno solo refuta el resultado.

## 3. Cómo reproducir

    ./reproducir.sh rapido     # incluye los pasos 4b bis (tres reacciones) y 4d (cuatro)
    ./reproducir.sh lean       # compilación, axiomas y segunda pasada del núcleo

Si no puedes compilar, dilo y apóyate en las corridas de Actions que indica `RESULTADOS-BIESTABILIDAD.md`.

## 4. Informe

Guárdalo como `review/gemini_review_biestabilidad.md`: commit revisado, fecha, qué se ejecutó y qué no, veredicto por parte (correcto / correcto con observaciones / incorrecto) y hallazgos con archivo,
línea, gravedad y cómo reproducirlos. Marca aparte lo que no pudiste comprobar.
