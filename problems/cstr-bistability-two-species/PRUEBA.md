# La prueba, en limpio

Notación: x = concentración de A, y = concentración de B. Entradas a, b > 0; salidas d₁, d₂ > 0; constantes k ≥ 0.
Cada balance es un polinomio de grado 2:

    f = a + A x + B y − C x² − S x y + E y²      (balance de A)
    g = b + L x + G y + H x² + I x y − Q y²      (balance de B)

con a, b > 0 y B, C, E, L, H, Q ≥ 0 (nadie consume lo que no hay, y ningún complejo pasa de dos moléculas).
A, G, S, I pueden tener cualquier signo. Una reacción que sale de 0 solo aumenta a o b.

## 1. La traza siempre es negativa

En un estado estacionario positivo, x·f_x = x·f_x − f = −a − B y − C x² − E y² < 0, y lo mismo con g. Entonces f_x < 0, g_y < 0 y la traza es negativa. **Estable equivale a determinante > 0.**

## 2. Dos estados estables difieren en las dos especies

Con x fija, g(y)/y baja siempre que y sube. Entonces dos estados con la misma x tienen la misma y. Al revés, igual.

## 3. Herencia (agregar reacciones conserva la biestabilidad)

Sean p, q los dos estados estables. Se agregan reacciones con constante ε > 0 y **se dejan p y q donde están**. Para cada especie, las dos ecuaciones "balance en p = 0" y "balance en q = 0" son un sistema lineal 2×2 para su entrada y su salida. Tiene solución única porque p y q difieren en esa especie, y la solución es la anterior más ε por algo fijo. Con ε pequeño, las entradas y salidas siguen positivas, y las trazas y determinantes, que son polinomios en ε, conservan el signo. ∎

En la planta: se abre un poco una válvula nueva y se corrige alimentación y purga para que los dos puntos de operación no se muevan.

**Con salidas iguales (d₁ = d₂).** La igualdad se escribe Σ kⱼwⱼ = 0, donde wⱼ solo depende de la reacción j y de los dos estados. Las reacciones nuevas cambian la suma en un múltiplo de ε; se compensa con la constante de una reacción vieja que tenga w ≠ 0. Las 162 mínimas tienen un testigo con una reacción así. Tampoco aquí hace falta la función implícita.

Consecuencia: ser biestable solo depende de contener alguna de las redes mínimas.

## 4. El lema del cúbico

Sea P(v) = c₃v³ + c₂v² + c₁v + c₀ con P(r) = P(s) = 0, 0 < r < s, P′(r) < 0 y P′(s) < 0. Entonces

    c₃ < 0,  c₂ > 0,  c₁ < 0,  c₀ > 0.

*Prueba.* P = (v−r)(v−s)(c₃v + e). P′(r) < 0 da c₃r + e > 0; P′(s) < 0 da c₃s + e < 0. Restando, c₃ < 0 y por tanto e > 0. Luego c₀ = r s e > 0, c₁ = r s c₃ − (r+s) e < 0 y c₂ = e − (r+s) c₃ > 0. ∎

## 5. Forma normal: E = Q = 0

Si no hay y² en ningún balance, g es lineal en y: y = (b + Lx + Hx²)/w con w = −G − I x > 0. Se sustituye en f:

    P(x) = (a + Ax − Cx²)(−G − Ix) + (B − Sx)(b + Lx + Hx²)
    c₀ = Bb − aG          c₁ = −AG − aI + BL − Sb
    c₂ = CG − AI + BH − SL    c₃ = CI − SH

En un estado estacionario **P′(x) = −det J**. Dos estados estables dan P′ < 0 en las dos raíces, y el lema del cúbico obliga a c₃ < 0, c₂ > 0, c₁ < 0, c₀ > 0. Cada familia contradice alguno:

| Familia | Condiciones | Contradicción |
|---|---|---|
| K1 | (S = I ≥ 0 y H ≤ C), o (H = 0 e I ≥ 0), o (H = C = 0) | c₃ ≥ 0 |
| K2 | H = 0, A < 0, I ≤ S, y (S ≥ 0 o L ≤ −A) | ver abajo |
| K3 | H = 0, L = 0, S = I | ver abajo |
| K4 | A < 0, I ≤ S, (S ≥ 0 o L ≤ −A), y (B = 0, o bien G < 0 con BH ≤ −CG) | ver abajo |
| K5 | 0 ≤ I ≤ S, G < 0, BH ≤ −CG | ver abajo |
| K6 | L = 0, S = I, H ≤ C, G < 0, BH ≤ −CG | ver abajo |

**Cambio de origen (I < 0, G > 0).** Los estados cumplen x > X₀ = −G/I > 0. P(X₀ + v) tiene raíces v > 0, así que c₂ + 3c₃X₀ > 0 y P′(X₀) < 0.

**Cambio de escala (I > 0, G < 0).** Los estados cumplen x < X₀ = −G/I. Con v = x/(X₀ − x) el lema da 3c₀ + c₁X₀ < 0, 3c₀ + 2c₁X₀ + c₂X₀² > 0 y P(X₀) < 0. De los dos primeros, c₁ + c₂X₀ > 0. De P(X₀) < 0 sale B < S X₀. Pero, con γ = −G,

    c₁ + c₂X₀ = −aI − Sb + L(B − S X₀) − (Cγ − BH) X₀ < 0      si S ≥ 0 y BH ≤ Cγ.   (★)

**K2.** c₃ = CI < 0 da I < 0 y C > 0. En c₂ = CG − AI − SL > 0 se tiene −AI ≤ −|A||I|, y −SL ≤ |A||I| (si S ≥ 0 es ≤ 0; si S < 0, |S| ≤ |I| y L ≤ |A|). Entonces G > 0. Cambio de origen: c₂ + 3c₃X₀ = −2CG − AI − SL ≤ −2CG < 0. Contradicción.

**K3.** c₃ = CI < 0 da I < 0. c₂ = CG − AI > 0 y c₁ = −AG + (a+b)|I| < 0 dan AG > 0. Si A, G < 0, c₂ < 0. Si A, G > 0, c₂ + 3c₃X₀ = A|I| − 2CG > 0, y entonces P′(X₀) = AG − CG²/|I| + (a+b)|I| > 0. Contradicción.

**K4.** Si G ≥ 0 (solo con B = 0), c₀ = −aG ≤ 0. Sea G < 0.
- I ≤ 0, S ≥ 0: c₂ = −(Cγ − BH) − AI − SL ≤ 0.
- S < 0 (entonces I ≤ S < 0): c₂ ≤ −|A||I| + |S|L ≤ 0.
- I > 0 (entonces S > 0): vale (★).

**K5.** I = 0: c₂ = −(Cγ − BH) − SL ≤ 0. I > 0: vale (★).

**K6.** I ≥ 0: c₃ = I(C − H) ≥ 0. I < 0: c₂ > 0 obliga a A > 0, y entonces c₁ = Aγ + (a+b)|I| > 0.

## 6. Familia de la recta (K7)

Si toda reacción de origen bimolecular conserva el total de moléculas, f + g = (a+b) + R x + T y es una recta. Si T ≠ 0, sobre la recta f es un polinomio de grado 2 en x cuya derivada en un estado es det/T. Un polinomio de grado 2 no puede tener dos raíces con derivadas del mismo signo. Si T = 0, los dos estados tendrían la misma x, contra el §2.

## 7. Cobertura

- Los conjuntos de reacciones que no contienen ninguna de las 162 mínimas caben en 33 conjuntos máximos (salvo A↔B).
- 20 de los 33 no contienen ningún átomo de multiestacionariedad: tienen a lo sumo un estado (teorema `unique_of_not_hasAtom` del trabajo anterior).
- Los otros 13 son de las familias K1 a K7, a veces después de intercambiar A y B. La asignación la comprueba `scripts/f4_cases.py`, reacción por reacción.
