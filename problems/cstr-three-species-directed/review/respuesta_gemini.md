# Respuesta a la auditoría de Gemini (`gemini_review.md`)

La escribe el constructor (Claude) el 25-dic-2026. El informe revisó el commit 0f024612. Cada hallazgo se reprodujo antes de aceptarlo.

| # | Gravedad | ¿Correcto? | Qué se hizo |
|---|---|---|---|
| 1. Falta justificar λₑ = 1 en 243 redes de tres reacciones | Mayor | **Sí.** Faltaba la demostración; la lista de 251 no cambia | Lema 14 nuevo en el paper, demostrado a mano. Su condición es la que ya comprobaba `frontera()` en `verifica_conos.py`, y se cumple en las 243 |
| 2a. `verifica_conos.py` acepta un archivo vacío | Menor | **Sí** | Ahora lo rechaza |
| 2b. Acepta hojas repetidas | Menor | **No.** La red usada en la prueba (28) no tiene ningún cono con dos hojas, así que no se llegó a repetir nada: por eso salen 2 casos antes y después. Repetida de verdad (átomo 1050), se rechaza | Se añadió a `rechazo_conos.py` |
| 3. Lema 12: faltan los vectores g, el rango y la prueba | Menor | **Sí** | Se definen los vectores y se agregó la demostración |
| 4. 519 frente a 523 | Menor | **Sí**, era confuso | Aclarado en la sección 7 del paper |
| 5. Comprobaciones implícitas en `redes3_cubica.py` | Menor | **Sí** | El programa comprueba ahora que D > 0, que los balances son lineales en (a,c) y que aparece +u_A |
| 6a. `G(b)` sin definir en la Proposición 13 | Menor | **Sí** | Definida |
| 6b. Falta `Bistable.perm` | Menor | **Sí** | Agregado en Lean, con la equivalencia completa `bistable_two_iff` (`TwoIff.lean`) |
| 6c. "calculado" en español y "Computed result" en inglés | Estilo | Los dos lo dicen | Sin cambio |

## Por qué el Lema 14 cierra el hallazgo 1

El informe señala, con razón, que perturbar solo `u_e` pide que cierta entrada de las dos inversas sea distinta. El lema perturba todas las constantes. Si dos estados estables siguen coincidiendo en la especie e hagas lo que hagas, las derivadas respecto de cada `u_j` y cada `d_j` obligan a que la fila e de la inversa del jacobiano sea la misma en los dos estados y tenga ceros en las especies donde no coinciden. Eso solo pasa si el conjunto E de especies coincidentes es autónomo. En otro caso, los estados se pueden mover hasta que no coincidan en nada, y ahí valen los conos. Si E es autónomo, basta mirar las demás especies: con un solo reactivo de dos moléculas en ellas, los dos determinantes suman cero.

## Lo que sigue pendiente

- El Lema 14 y las 251 redes no están en Lean. Gemini revisó el Lema 14 en la segunda ronda (abajo).
- Gemini no compiló Lean: leyó el registro de Actions.
- El manuscrito de Lixiviant (2026) sigue sin leer.

## Segunda ronda (`gemini_review_2.md`, sobre 61574aa9)

Gemini intentó refutar el Lema 14, no pudo, y dice que cierra el hallazgo 1. Retiró el hallazgo 2b (hoja repetida). Pidió dos precisiones de redacción.

| Observación | ¿Correcta? | Qué se hizo |
|---|---|---|
| 1. Decir "por unicidad local" al dejar fijo x en el Lema 14 | **Sí** | Agregado en español y en inglés |
| 2. Decir qué pasa en las 243 redes si dos razones λ son iguales entre sí | **Sí.** El argumento ya estaba, pero solo para los átomos | Agregado en español y en inglés |

Comprobado por el constructor:

- Los dos programas de Gemini, ejecutados aquí, dan lo que dice el informe.
- La parte 3 de `audit_round2.py` no prueba nada: no encuentra ningún caso que atacar. El informe no se apoya en ella. El ataque que cuenta es `attack_lemma14.py`.
- Programa nuevo, `scripts/lema14.py`: con fracciones exactas, det J(x) + det J(y) = 0 en los 153 pares de red y conjunto autónomo de las 243 redes; en las 44 biestables de dos especies la suma no es cero, como debe ser.

Los cambios de esta ronda son de redacción y un programa de control. No cambió ningún enunciado ni ningún archivo de Lean.
