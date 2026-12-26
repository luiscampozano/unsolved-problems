# Guía única para la auditoría: biestabilidad con tres especies (tres reacciones, cuatro reacciones y paper)

**Estado:** auditoría hecha el 26-dic-2026 (`review/gemini_review_biestabilidad.md`). Se conserva la guía tal como se entregó.

**Para:** Gemini Helium (Antigravity, esfuerzo alto). **Encarga y autor único:** Ing. Luis Campozano, MBA. **Construyó:** Claude (Claude Code).
**Rama:** `claude/cstr-tres-especies-biestabilidad`. **Carpeta:** `problems/cstr-three-species-directed/`.
**Qué se audita, en una sola ronda:** tres reacciones (en Lean), cuatro reacciones (una parte en Lean y otra calculada) y el paper nuevo, en español y en inglés (`paper-biestabilidad/`).

Tu trabajo es **encontrar errores**, no confirmar. No confíes en `REVIEW.md`, en el diario ni en los totales que imprimen los programas: compruébalos.
Lo ya auditado (los 1 292 átomos y los 352 biestables, `GUIA-AUDITORIA.md`) no hace falta repetirlo.

## 0. Lo que se afirma

| # | Afirmación | Nivel | Dónde |
|---|---|---|---|
| 1 | Una red con tres reacciones o menos es biestable si y solo si contiene una de 261 (10 de dos reacciones y 251 de tres) | Demostrado en Lean | `bistable_three_iff`, `minimal_three_iff` |
| 2 | 6 921 redes de cuatro reacciones son biestables, mínimas y distintas | Demostrado en Lean | `min4_count`, `min4_minimal`, `min4_distinct` |
| 3 | No hay más de cuatro reacciones | **Calculado** | `scripts/cuentas4.py` y los verificadores de la sección 3 |
| 4 | El criterio del punto medio es correcto, y excluye 67 redes | Demostrado en Lean | `Mid.not_bistable_mid`, `not_bistable_mid4` |
| 5 | El argumento del polinomio en una concentración es correcto, y excluye 54 redes | Demostrado en Lean | `Desc.not_bistable_desc`, `not_bistable_poly4` |
| 6 | Hay muchas mínimas de cinco reacciones | **Conjetura** | muestra; paper, sección 9 |

Si algún documento presenta la 3 como demostrada o la 6 como resultado, es un hallazgo **mayor**.

## 1. Primero: qué se hizo distinto de lo pedido

El diario (`journal/2026-12-25-cstr-tres-especies-biestabilidad.md`) tiene una sección **«Cambios y omisiones»**. Compruébala contra los archivos y contra `git log`, punto por punto:
las horas de los commits, los archivos modificados (`git diff --name-status origin/main...HEAD`), los casos que cada programa descarta y los límites de cada prueba.
Un cambio o una omisión que no esté ahí es un hallazgo **mayor**. Cada programa que transforma datos imprime una línea `BALANCE` (entran, salen, por qué se descartó cada grupo) y se detiene
si no cuadra (`scripts/cuenta.py`). Comprueba que los balances se siguen uno de otro; `scripts/cuentas4.py` hace la cuenta global.

## 2. Tres reacciones (Lean)

Lee los enunciados sin las pruebas, en `lean/CSTR3/Three.lean`: `bistable_three_iff`, `minimal_three_iff`, `min3_count`, `min3_distinct`. Dónde conviene atacar:

1. **`uncoincide` (`Uncoin.lean`, `Push.lean`).** Reemplaza al Lema 14 del paper anterior: dos estados con determinante negativo que coinciden en alguna especie se cambian
   por otros dos que difieren en todas, o que coinciden solo en una especie autónoma. No usa la función implícita. Rehaz a mano el caso de una coincidencia. De él depende también el punto medio.
2. **`Apart` y `Aut`.** ¿La definición de especie autónoma es la correcta? (toda reacción que la cambia tiene un reactivo sin otras especies).
3. **`SB.mono` (`Herit.lean`).** Agregar reacciones conserva la biestabilidad **si los dos estados difieren en las tres especies**. No se afirma en general.
4. **`notF`, `notK`, `notC` (`Tab3.lean`).** Las redes por examinar son 892 = 173 biestables + 414 (un solo reactivo de dos moléculas) + 243 + 36 + 26. ¿Falta alguna?

## 3. Cuatro reacciones

### 3a. Lo que está en Lean
`Four.lean` (las 6 921), `NoFour.lean` (67 no biestables) y `NoPoly.lean` (54 no biestables). Comprueba que los enunciados digan lo que dice el paper y que ninguno diga que las 6 921 son todas.

### 3b. El criterio del punto medio
Argumento completo: `docs/METODO-PUNTO-MEDIO.md` y paper, sección 7. En Lean: `MidR.lean` (formas y escalas), `MidT.lean` (`leafOK`, `chk`, `chk_sound`: el comprobador y su validez),
`MidC.lean` (de dos estados al criterio, `not_bistable_mid`). Los certificados están en `N4_00.lean`–`N4_33.lean`, generados por `scripts/lean_medio.py` desde `catalog/medio4.jsonl.gz`.

1. Rehaz a mano el Lema 9 y el Teorema 10 del paper, en particular los signos (la primera versión del programa llevaba uno al revés).
2. Rehaz el ejemplo de la sección 7.2.
3. ¿Las 24 celdas cubren todo? ¿Es legítimo moverse fuera de las fronteras (`Adm.near`, `Adm.distinct`, `chk_sound`)?
4. `scripts/verifica_medio.py` es otro camino, sin código común con el buscador ni con Lean. Compáralos.
5. El límite: `scripts/control_medio.py testigos` y `busqueda` (ninguna red biestable se descarta) y `catalog/medio4_muestra.jsonl.gz` (93 redes de una muestra de 200, probadas también por conos).

### 3c. El descarte por polinomio
Argumento en el paper, sección 6.3, y en `lean/CSTR3/Desc.lean`: `root` (p(b) = 0 y p'(b) = −det en un estado), `no_two` (con a lo sumo dos cambios de signo no hay dos raíces positivas con p' > 0; sale del teorema de Rolle)
y `not_bistable_desc`. Los signos de las 54 redes están en `D4_0.lean`–`D4_3.lean`, generados por `scripts/lean_polinomio.py` desde `catalog/polinomio4.json`. Rehaz a mano la identidad p' = −det y comprueba que `Two`
dice de verdad «a lo sumo dos cambios de signo», también cuando algún coeficiente es cero.

### 3d. Lo que solo está calculado, por orden de riesgo

1. **`verifica_conos4.py` es la pieza de la que depende casi todo lo negativo (18 616 redes).** Escribe otro propio: por cada red y cada cono abierto hay que
   comprobar `P·det J(x) + Q·det J(y) ≥ 0`, con P y Q no negativos y no los dos nulos. Los pesos están descritos al principio de `scripts/no_biestables4.py`; el peso Delta,
   en `lista_delta` de `scripts/verifica_conos.py`: comprueba que Delta es de verdad positivo en todos los estados y no solo de signo fijo en las variables del buscador.
2. **Los pesos `W_i`.** `W_i(z) = (u_i + producción de i por las reacciones sin i en el reactivo)/z_i`. ¿Es siempre positivo? ¿Está bien escrito en las variables del certificado?
3. **La trampa de la especie que no cambia.** Un certificado de conos no dice nada de esas redes, porque la razón de esa especie vale siempre 1. Ya engañó al programa dos veces.
   Son 1 344 y van aparte (1 220 no biestables). Comprueba que ninguna se coló en los certificados.
4. **Dos estados que coinciden en una especie.** Se usa `uncoincide` (Lean) y se reduce a dos especies cuando la especie es autónoma (`autonoma` en `redes4_planas.py`).
5. **La sensibilidad del buscador.** A ciegas no halló 1 de 173 redes de tres reacciones ni 12 de 154 átomos de cuatro. Por eso «no hallada» nunca se cuenta como «no biestable».
6. **La cuenta de 26 724.** Rehazla con código propio: 322 854 redes salvo permutación, 235 482 sin átomo, 515 átomos, 47 765 con subred biestable, 12 368 con un solo reactivo de dos moléculas.
7. **Busca un contraejemplo:** una red certificada con dos estados estables. Uno solo refuta el resultado.

## 4. El paper

`paper-biestabilidad/main_es.tex` y `main.tex` (PDF en la misma carpeta). DOI pendiente; no está publicado.

1. Compara cada teorema del paper con el de Lean que nombra, frase por frase. El núcleo de Lean garantiza las pruebas, no que el paper diga lo mismo.
2. Comprueba cada número contra los programas (`cuentas4.py`, `verifica_medio.py`, `control_medio.py`, `paper_biestabilidad.py`).
3. ¿Dicen lo mismo las dos versiones?
4. ¿Se exagera la novedad? Mira el párrafo «Qué es nuevo y qué no» y el crédito a Peng (arXiv:2610.32739), a Banaji y Pantea, y a los trabajos anteriores del autor.
5. ¿Queda claro en todas partes, también en el resumen y en las tablas, qué está demostrado, qué calculado y qué conjeturado?
6. La sección «Contribuciones y uso de IA» dice que la auditoría está pendiente. Habrá que actualizarla con tu informe.

## 5. Cómo reproducir

    pip install -r requirements.txt
    ./reproducir.sh rapido     # datos, generadores, certificados y controles: pasos 4b bis (tres reacciones) y 4d (cuatro)
    ./reproducir.sh lean       # compilación, axiomas y segunda pasada del núcleo (horas en un solo equipo)

Si no puedes compilar, dilo y apóyate en la corrida de Actions que indica `RESULTADOS-BIESTABILIDAD.md`. Es distinto haber compilado que haber leído el registro.

## 6. Informe

Guárdalo como `review/gemini_review_biestabilidad.md`: commit revisado, fecha, qué se ejecutó y qué no, veredicto por parte (tres reacciones, cuatro reacciones en Lean, cuatro reacciones calculado, paper):
correcto / correcto con observaciones / incorrecto; y hallazgos con archivo, línea, gravedad y cómo reproducirlos. Marca aparte lo que no pudiste comprobar.
