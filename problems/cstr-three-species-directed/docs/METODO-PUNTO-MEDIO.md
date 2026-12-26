# El criterio del punto medio

Argumento con el que se prueba que las 67 redes de cuatro reacciones que quedaban sin decidir no son biestables. Buscador: `scripts/punto_medio.py`. Verificador independiente:
`scripts/verifica_medio.py`. Certificados: `catalog/medio4.jsonl.gz`.

## 1. Planteamiento

Tres especies, concentraciones x > 0, reacciones de acción de masas con reactivos de una o dos moléculas y constantes k_r > 0, entradas u_i > 0 y salidas d_i > 0:

    x_i' = f_i(x) + u_i − d_i x_i,      f_i(x) = Σ_r D_ri k_r x^{a_r},      |a_r| ∈ {1, 2}.

Con J = ∂f/∂x y D = diag(d), la matriz del sistema es J(x) − D. En tres dimensiones, un estado estacionario estable no degenerado tiene det(J − D) < 0 (los tres valores propios tienen parte real negativa).
**Biestable** quiere decir que hay dos estados así con los mismos k, u, d.

## 2. Tres reducciones

**(a) Los dos estados difieren en las tres especies.** Es el teorema `KB.uncoincide` de Lean (`lean/CSTR3/Uncoin.lean`), ya usado con tres reacciones: si la red tiene dos estados con determinante negativo,
también los tiene distintos en las tres especies, salvo que una especie sea autónoma (ninguna reacción la afecta más que ella misma). El verificador comprueba en cada red que esa excepción no se da.

**(b) Posición general.** En la definición, u_i > 0 y d_i > 0. Fijados (k, x, y) con y_i ≠ x_i para todo i, los números d_i y u_i quedan determinados por los balances y dependen de forma continua de (k, x, y).
Las condiciones k > 0, d > 0, u > 0 y los dos determinantes negativos son abiertas, así que valen en un entorno abierto del punto. Dentro de él se puede evitar un número finito de ecuaciones algebraicas no triviales
en (x, y): las de las fronteras de las celdas de la sección 5 (|w_i| = |w_j|, una coordenada t_h = 0, θ w_m² igual a un valor de corte). Por eso basta probar el resultado en el **interior** de cada celda.

**(c) Escala.** Cambiando las unidades de cada especie (lo que solo cambia las k), el punto medio (x + y)/2 es (1, 1, 1). Entonces y = 1 + s w, x = 1 − s w, con s > 0 y s |w_i| < 1.

## 3. El criterio

Como |a_r| ≤ 2, f es cuadrática y J es afín. De ahí salen dos hechos exactos:

- f(y) − f(x) = 2 s J(1) w. Restando los balances de los dos estados, d_i w_i = A_i con A_i = (J(1) w)_i, **lineal en w y en k**.
- J(1 ± s w) = J(1) ± s N, con N lineal en w y en k. (J(1) − D) w = 0, luego det(J(1) − D) = 0.

Por tanto, multiplicando la fila i por w_i,

    w_0 w_1 w_2 · det(J(1 ± s w) − D) = ± s R + s² S,       R = a_1 + s² a_3,

donde S es la suma de los tres determinantes con una fila de J(1) − D y dos de N. S es homogéneo en w y no depende de s. Con σ = signo(w_0 w_1 w_2):

> **Criterio.** Si los dos estados tienen determinante negativo, entonces σ S < 0; además σ S < − |R| / s < − |w_m| |R| para cada especie m.

(Sumando y restando las dos desigualdades. La segunda usa s |w_m| < 1.) **Basta entonces probar que σ S ≥ 0 en todo el conjunto admisible.** En una red (10984) no siempre es cierto, y se usa la segunda forma:
una combinación con coeficientes no negativos de σ(S + |w_m| R) y σ(S − |w_m| R) que sea ≥ 0.

## 4. El conjunto admisible

Son ≥ 0, y lineales en k:

- k_r;
- d_i |w_i| = signo(w_i) A_i;
- u_i |w_i| = signo(w_i) (A_i y_i − w_i f_i(y)), que es igual a la misma expresión con x. Vale signo(w_i)(A_i − w_i (f_i(1) + s² Q_i)), con Q_i = Σ_{r bimolecular} D_ri k_r w_a w_b.

La escala entra solo por θ = s², y 0 < θ w_m² < 1 cuando |w_m| es el mayor.

## 5. Celdas

Salvo intercambiar x e y (w → −w), hay cuatro octantes de signos de w y, en cada uno, seis órdenes de |w_0|, |w_1|, |w_2|: 24 celdas por red. En cada una |w| = Σ t_h V_h, con t_h > 0 y tres vectores
V_h enteros, y θ w_m² = (α + β T)/(1 + T), con T > 0, 0 ≤ α < β ≤ 1. Cuando hace falta, una celda se parte:

- `W`: por el punto medio de una arista del triángulo de los V_h;
- `T`: por la mitad del intervalo [α, β];
- `Q`: en Q_i ≥ 0 y Q_i ≤ 0. En cada mitad, ± Q_i es una forma más que es ≥ 0.

Las dos mitades cubren la celda, salvo la frontera común, que se evita por (b).

## 6. El certificado

En cada celda final, una identidad con coeficientes enteros

    h(t,T) · S(t,k) = Σ c_j · t^{e_j} T^{f_j} · H_{a_j} H_{b_j} H_{c_j} + N(t,T,k),

con h y N de coeficientes ≥ 0, h no nulo, c_j > 0 y las H las formas de la sección 4 (y ± Q_i si la celda se partió así). A S se le quitan antes los factores que son positivos en toda la celda
(si se quita una potencia de k, los productos tienen menos formas). Para t, T > 0 el lado derecho es ≥ 0 y h > 0, luego S ≥ 0 y, por el criterio, no hay dos estados estables. ∎

Con dos pesos: h₊ (S + w_m R) + h₋ (S − w_m R) = lo mismo.

## 7. Qué hace cada programa

`punto_medio.py` plantea un programa lineal por celda (HiGHS, números de máquina), pasa la solución a enteros resolviendo de forma exacta las filas nulas y comprueba la identidad con enteros.
`verifica_medio.py` no usa nada de eso. Rehace S, R, A_i, U_i y Q_i **desde la definición** (evalúa f y J en 1 ± s w y calcula los dos determinantes), comprueba que las divisiones son exactas y que
u_i sale igual con x que con y, recorre el árbol de cortes, y expande cada identidad. Exige las 24 celdas de cada red.

## 8. En Lean

El argumento completo está en Lean, y también los certificados de las 67 redes:

- `MidKr.lean`, `MidE.lean`: polinomios de seis variables guardados en un entero, y cuentas con ellos.
- `MidR.lean`: S, R, A, U y Q como funciones reales, y cómo cambian con la escala. `Adm` reúne las desigualdades de la sección 3.
- `MidT.lean`: `leafOK` comprueba una identidad (rehace S y las formas; no las toma del certificado), `chk` recorre los cortes y `chk_sound` prueba que un árbol aceptado hace imposible la celda.
  Las fronteras se evitan moviendo w un poco (`Adm.near`): todas las desigualdades son estrictas.
- `MidC.lean`: de dos estados estables a `Adm` (`adm_of_sts`), las 24 celdas (`signs`, `order`, `Adm.distinct`) y el teorema `not_bistable_mid`.
- `N4_00.lean`–`N4_33.lean`: los certificados, escritos por `scripts/lean_medio.py`. `NoFour.lean`: `not_bistable_mid4`.

`lean_medio.py` cambia la forma de los certificados, no la prueba: devuelve los factores positivos que se quitaron, pone t₀ = 1 y k₀ = 1, y baja los cortes por el signo de Q_i por debajo de los otros
(por eso Lean tiene 1 767 hojas y el catálogo 1 739: 1 736 con un peso y 3 con dos). Lean no confía en ese programa: comprueba el resultado. Con seis alteraciones de un certificado, Lean rechaza las seis.

## 9. Qué no dice

- S ≥ 0 es suficiente para descartar, no necesario. Si no se halla identidad, la red queda sin decidir. En una muestra de 200 redes ya descartadas por conos, el buscador completó 106: 93 valen
  (`catalog/medio4_muestra.jsonl.gz`) y 13 las rechaza el verificador, porque tienen una especie autónoma.
- Solo vale con reactivos de a lo sumo dos moléculas: con tres, J deja de ser afín y el punto medio no anula nada.
