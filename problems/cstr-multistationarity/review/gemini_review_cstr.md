# Revisión independiente: clasificación CSTR de tres reacciones

- **Repositorio:** [luiscampozano/unsolved-problems](https://github.com/luiscampozano/unsolved-problems) (`problems/cstr-multistationarity/`)
- **Commit revisado:** `4d1ef61e0772fa9e8ac3993cb9c7ccaf9081b32d` (`CSTR: revisión bibliográfica y posicionamiento (LITERATURE.md)`)
- **Fecha:** 2026-12-02
- **Veredicto:** **CORRECTO CON OBSERVACIONES**

## Resumen ejecutivo

La clasificación de las **1.863** redes totalmente abiertas (CFSTR) con tres reacciones reversibles bimoleculares sobre tres especies (**1.022** multiestacionarias y **841** con a lo sumo un estado estacionario positivo) es matemáticamente sólida en su modelo, enumeración, correspondencia con el catálogo y en las cinco demostraciones por reducción a una variable (`1148`, `1275`, `1547`, `1550`, `1568`). La enumeración independiente confirma tanto las 1.863 redes de tres reacciones como las **385** redes de dos reacciones (y la inexistencia de la red 386 de Joshi & Shiu en la partición $(2,1,1,1,1,1)$).

Sin embargo, la auditoría encontró **dos brechas concretas** respecto a la afirmación de que *cada una* de las 1.022 afirmaciones de multiestacionariedad y 841 de unicidad está verificada por el kernel de Lean bajo `lake build CSTR`:

1. **Módulo huérfano (`Cert3_1.lean`):** `lean/CSTR/Cert3_1.lean` contiene 10 teoremas de unicidad (`16, 25, 28, 37, 38, 44, 46, 57, 64, 79`), pero **no está importado** en `lean/CSTR.lean`. Por tanto, `lake build CSTR` (y los flujos de CI `cstr-full-check`) solo verificaron 831 de las 841 redes únicas.
2. **Dos redes sin testigo en Lean (`911` y `1103`):** De las 1.022 redes multiestacionarias, **1.020** tienen testigo formalizado en Lean (`Catalog3Three1..7`, `Catalog3ThreeExtra`, `Catalog3ThreeZ3`), mientras que las redes `911` y `1103` figuran en `catalog/classification_r3_n3.json` con `status: "undecided"`, `inherited: true`, `witness: null` y carecen de teorema en Lean (dependen del teorema de herencia de Joshi & Shiu, no formalizado).

Adicionalmente, no fue posible ejecutar `lake build CSTR` en el entorno de revisión por falta de espacio en disco (54 MB libres en `/home/spark` y `/working_dir`), por lo que la verificación de compilación se apoyó en la auditoría estática de los 1.359 archivos `.lean` (0 `sorry`, 0 `axiom`, 0 `native_decide`) y en los registros `catalog/full_check/*.txt`.

---

## 1. Modelo y enunciados

### Definición del campo (`CSTR.F.field` y `CSTR.Inj.field`)
En `lean/CSTR/Field.lean` (líneas 21–25), el campo vectorial está definido como:
```lean
noncomputable def mono (x : Fin n → ℝ) (a : Fin n → ℕ) : ℝ := ∏ i, x i ^ a i
noncomputable def field (a b : Fin r → Fin n → ℕ) (k : Fin r → ℝ) (u d x : Fin n → ℝ) (i : Fin n) : ℝ :=
  u i - d i * x i + ∑ ρ, k ρ * mono x (a ρ) * ((b ρ i : ℝ) - a ρ i)
```
En `lean/CSTR/Bridge.lean` (línea 8), `CSTR.Bridge.field_eq` demuestra por `rfl` que `CSTR.F.field = CSTR.Inj.field`. Esta definición coincide exactamente con el campo de acción de masas de un CFSTR totalmente abierto: entrada constante $u_i$, salida lineal $-d_i x_i$ y término estequiométrico $\sum_\rho k_\rho x^{a_\rho}(b_{\rho,i} - a_{\rho,i})$ para cada especie $i \in \mathrm{Fin}\,n$.

### Enunciados de unicidad (`atmostone_<id>` y `unique_<id>`)
- **Certificados y pruebas a mano (`Cert3*`, `Tree3*`, `KK*`, `Hand*`):** Todos los teoremas `atmostone_<id>` cuantifican universalmente en el nivel externo sobre `(k : Fin 6 → ℝ) (u d x y : Fin 3 → ℝ)` con las hipótesis `(hk : ∀ q, 0 < k q)`, `(hu : ∀ i, 0 < u i)`, `(hd : ∀ i, 0 < d i)`, `(hx : ∀ i, 0 < x i)`, `(hy : ∀ i, 0 < y i)`, `(hfx : ∀ i, CSTR.F.field a b k u d x i = 0)`, `(hfy : ∀ i, CSTR.F.field a b k u d y i = 0)` y concluyen `x = y`. No hay cuantificadores mal puestos, hipótesis espurias ni parámetros libres.
- **Inyectividad (`Unique3Three.lean`):** Los teoremas `unique_<id>` concluyen `x = y` bajo `field a b k u d x = field a b k u d y` sin requerir `hu : ∀ i, 0 < u i`. Al cancelarse `u` en la diferencia `f(x) - f(y)`, el enunciado es estrictamente más general (inyectividad en todo $\mathbb{R}_{>0}^3$ para cualquier $u \in \mathbb{R}^3$).

### Testigos de multiestacionariedad (`CSTR.Multistationary` y `CSTR.NondegMultistationary`)
En `lean/CSTR/Basic.lean` (líneas 28–39), `Multistationary n rx` exige `∃ k u d x y : List ℚ` con `Pos rx.length k`, `Pos n u`, `Pos n d`, `Pos n x`, `Pos n y`, `x ≠ y` y `rhs n rx k u d x = List.replicate n 0` (y análogamente para `y`). El predicado `Pos m v` fija la longitud exacta `v.length = m` y positividad estricta de cada entrada, evitando lecturas fuera de rango en `getD`. En `lean/CSTR/Nondeg.lean`, `NondegMultistationary` añade `detL n (jac n rx k d x) ≠ 0` y `detL n (jac n rx k d y) ≠ 0`; como el propio `README.md` (línea 159) reconoce, `jac` y `detL` son fórmulas explícitas sobre `List ℚ` no enlazadas formalmente con `Matrix.det` de la derivada de Fréchet en Mathlib (aunque verificadas contra SymPy).

---

## 2. Correspondencia red ↔ teorema

Se verificó programáticamente en Python la correspondencia entre las matrices de reactivos y productos (`a`, `b` o `rx`) de **todos** los teoremas de tres especies en `lean/CSTR/*.lean` y `catalog/classification_r3_n3.json` mediante `classify.directed`. De las 1.863 redes:
- **1.851** redes importadas en `lean/CSTR.lean` coinciden al 100 % (0 discrepancias).
- **10** redes (`16, 25, 28, 37, 38, 44, 46, 57, 64, 79`) coinciden en `lean/CSTR/Cert3_1.lean`, pero ese archivo **no está importado** en `lean/CSTR.lean`.
- **2** redes (`911` y `1103`) no tienen teorema en Lean.

Muestra de 20 redes (las 5 pruebas por reducción + 15 aleatorias):

| id | Red (`classification_r3_n3.json`) | Coincide | Comentario |
|---|---|---|---|
| 1148 | `A ⇄ 2A ; 2A ⇄ B + C ; 2B ⇄ 2C` | Sí | `Hand1148.lean` (`atmostone_1148`), importado en `CSTR.lean` |
| 1275 | `A ⇄ A + B ; 2A ⇄ B ; A + B ⇄ 2C` | Sí | `Hand1275.lean` (`atmostone_1275`), importado en `CSTR.lean` |
| 1547 | `A ⇄ 2B ; 2A ⇄ B ; A + B ⇄ 2C` | Sí | `Hand1547.lean` (`atmostone_1547`), importado en `CSTR.lean` |
| 1550 | `A ⇄ 2B ; 2A ⇄ C ; A + C ⇄ B` | Sí | `Hand1550.lean` (`atmostone_1550`), importado en `CSTR.lean` |
| 1568 | `A ⇄ 2B ; 2A ⇄ C ; B ⇄ 2C` | Sí | `Hand1568.lean` (`atmostone_1568`), importado en `CSTR.lean` |
| 51 | `0 ⇄ 2A ; 0 ⇄ B + C ; 2A ⇄ B` | Sí | `Unique3Three.lean` (`unique_51`), criterio jacobiano |
| 178 | `0 ⇄ 2A ; A + B ⇄ 2B ; B ⇄ C` | Sí | `Cert3LA_3.lean` (`atmostone_178`), certificado |
| 209 | `0 ⇄ 2A ; A + B ⇄ B ; 2B ⇄ C` | Sí | `Unique3Three.lean` (`unique_209`), criterio jacobiano |
| 228 | `0 ⇄ 2A ; A + B ⇄ C ; B ⇄ 2C` | Sí | `Cert3LB_5.lean` (`atmostone_228`), certificado |
| 285 | `0 ⇄ 2A ; 2A ⇄ B + C ; B ⇄ 2C` | Sí | `Unique3Three.lean` (`unique_285`), criterio jacobiano |
| 457 | `0 ⇄ A + B ; A ⇄ A + B ; C ⇄ 2C` | Sí | `Cert3LB_10.lean` (`atmostone_457`), certificado |
| 501 | `0 ⇄ A + B ; A ⇄ 2B ; B ⇄ 2C` | Sí | `Unique3Three.lean` (`unique_501`), criterio jacobiano |
| 563 | `0 ⇄ A + B ; A ⇄ 2C ; 2B ⇄ B + C` | Sí | `Catalog3Three1.lean` (`net_563`), testigo racional |
| 1116 | `A ⇄ 2A ; A + B ⇄ 2B ; 2B ⇄ C` | Sí | `Cert3p5_11.lean` (`atmostone_1116`), certificado |
| 1311 | `A ⇄ A + B ; A + C ⇄ B ; 2B ⇄ 2C` | Sí | `Catalog3Three4.lean` (`net_1311`), testigo racional |
| 1387 | `A ⇄ A + B ; A + B ⇄ 2B ; 2B ⇄ C` | Sí | `Catalog3Three5.lean` (`net_1387`), testigo racional |
| 1510 | `A ⇄ 2B ; A ⇄ B + C ; B ⇄ 2C` | Sí | `Catalog3Three5.lean` (`net_1510`), testigo racional |
| 1518 | `A ⇄ 2B ; A ⇄ B + C ; 2A ⇄ 2C` | Sí | `Catalog3Three5.lean` (`net_1518`), testigo racional |
| 1520 | `A ⇄ 2B ; A ⇄ B + C ; A + B ⇄ 2B` | Sí | `Catalog3Three5.lean` (`net_1520`), testigo racional |
| 1832 | `2A ⇄ A + B ; A + B ⇄ B + C ; 2B ⇄ 2C` | Sí | `Catalog3Three7.lean` (`net_1832`), testigo racional |

*(Nota: fuera de esta muestra aleatoria, `16, 25, 28, 37, 38, 44, 46, 57, 64, 79` coinciden en `Cert3_1.lean` pero faltan en `CSTR.lean`; `911` y `1103` no existen en Lean).*

---

## 3. Enumeración y la red 386

Una reimplementación independiente en Python confirma los conteos y la ausencia de duplicados bajo el grupo simétrico $S_n$:
- **Tres reacciones, tres especies (`scripts/enumerate_r.py`):** Con $n = 3$, hay exactamente 10 complejos a lo sumo bimoleculares ($0, A, B, C, 2A, A+B, A+C, 2B, B+C, 2C$), $\binom{10}{2} - 3 = 42$ reacciones reversibles no de flujo y exactamente **1.863** combinaciones de 3 reacciones distintas que usan las 3 especies salvo permutación en $S_3$ (0 duplicados en `catalog/networks_r3_n3.json`). Esta convención incluye redes desacopladas (cuyas reacciones se particionan en bloques sin especies compartidas), consistente con la Tabla 2 de Joshi & Shiu (2013).
- **Dos reacciones y la red 386 (`scripts/enumerate.py`):** La enumeración exhaustiva para $n = 1,\dots,8$ produce **385** redes (por $n$: 1, 42, 123, 129, 64, 21, 4, 1; por molecularidad total $m$: 12, 41, 107, 123, 102). En $m = 7$, la partición de multiplicidades de especies `(2, 1, 1, 1, 1, 1)` (6 especies, una reacción $(1,2)$ y una $(2,2)$) admite exactamente **6** redes salvo reetiquetado:
  1. `A ⇄ A+B ; C+D ⇄ E+F`
  2. `A ⇄ 2B ; C+D ⇄ E+F`
  3. `A ⇄ B+C ; A+D ⇄ E+F`
  4. `A ⇄ B+C ; B+D ⇄ E+F`
  5. `A ⇄ B+C ; 2D ⇄ E+F`
  6. `A ⇄ B+C ; D+E ⇄ D+F`
  No existe una séptima red en esa partición (aun incluyendo redes desacopladas, que son 4 de las 6). La afirmación de que el total correcto es 385 y que la Tabla 2 de [Joshi & Shiu (2013)](https://arxiv.org/abs/1108.5238) sobrecontó una red en `(2,1,1,1,1,1)` está verificada.

---

## 4. Las 5 pruebas por reducción a una variable

El lema común `CSTR.one_crossing` (`lean/CSTR/HandTop.lean`, líneas 8–90) demuestra que si $f$ es derivable en $[a, b]$ ($a < b$), $f(a) = f(b) = 0$ y $f'(t) > 0$ en todo cero $t \in [a, b]$, se llega a contradicción considerando $c = \inf\{t \in (a, b] \mid f(t) \le 0\}$: la derivada positiva en $a$ da $c > a$, la continuidad da $f(c) = 0$ y la derivada positiva en $c$ da $f(t) < 0$ justo a la izquierda de $c$. La prueba es formal y matemáticamente irreprochable. Asimismo, se verificó simbólicamente con SymPy que los cinco polinomios de `det(-J)` en `Hand*Det.lean` coinciden término a término con $\det(-J)$ calculado del campo.

### Red 1275 (`A ⇄ A+B ; 2A ⇄ B ; A+B ⇄ 2C`)
- **Curva:** Dos combinaciones de balances (`Hand1275Red.lean`) expresan $B = Y(A)$ y $C = Z(A)$ como funciones racionales de $A$ con denominador $d_1 + k_1 A + 3k_3 > 0$, reduciendo los estados estacionarios a ceros admisibles de un polinomio $P(A)$ de grado 6.
- **Identidad y determinante:** En `Hand1275Core.lean` (líneas 39–50) se verifica $P'(A)(d_1 + k_1 A + 3k_3) = 2d_2(d_1 + k_1 A + 3k_3)^2 \det(-J)$ en ceros admisibles. `Hand1275Det.lean` certifica $(d_2 + 4k_5 z)(4xy)\det(-J) > 0$ como suma de términos positivos tras combinar `hA`, `hB`, `hC`.
- **Intervalo admisible:** En `Hand1275.lean` (líneas 34–43), si $a < b$ son admisibles ($Y(a), Z(b) > 0$), todo $t \in [a, b]$ satisface $Y(t) > 0$ (por crecimiento del numerador cuadrático) y $Z(t) > 0$ (identidad para $b \cdot \text{num}_Z(t)$). Argumento completo.

### Red 1550 (`A ⇄ 2B ; 2A ⇄ C ; A+C ⇄ B`)
- **Curva:** `fC = 0` despeja $C$ racionalmente en $A, B$ con denominador $d_2 + k_3 + k_4 A > 0$; la combinación $(d_2 + k_3 + k_4 A)f_B + k_4 A f_C = 0$ da una cuadrática en $B$ con coeficientes $q_a, q_b, q_c > 0$ para todo $A > 0$, fijando una única raíz positiva $B = Y_f(A)$ en todo $(0, \infty)$.
- **Identidad y determinante:** En `Hand1550Curve.lean`, las derivadas $Y_f'(A), Z_f'(A)$ se obtienen diferenciando las dos identidades definitorias (sin manipular la raíz), y `slope_neg` prueba $\Psi'(A) \cdot D = -c \cdot \det(-J) < 0$. `Hand1550Det.lean` certifica $x z \det(-J) > 0$ como combinación positiva de `u0, u1, u2` y monomios positivos. Se aplica `one_crossing` a $-\Psi$.

### Red 1547 (`A ⇄ 2B ; 2A ⇄ B ; A+B ⇄ 2C`)
- **Curva:** $f_A - f_B = 0$ da $3k_1 B^2 + (d_1 + 3k_3)B = h_A(A)$, con $h_A$ estrictamente creciente en $A > 0$; $f_C = 0$ da $2k_5 C^2 + d_2 C = u_2 + 2k_4 A B > 0$. Los valores admisibles ($h_A(A) > 0$) forman una semirrecta (intervalo).
- **Identidad y determinante:** Se reduce a los ceros de $\Psi(A) = f_A + f_C/2$. En `Hand1547Curve.lean` (`slope_neg`), $\Psi'(A)(6k_1 B + d_1 + 3k_3)(4k_5 C + d_2) < 0$ cuando $\Psi(A) = 0$. `Hand1547Det.lean` certifica $(8 d_2 x y + 32 k_5 x y z)\det(-J) > 0$.

### Red 1568 (`A ⇄ 2B ; 2A ⇄ C ; B ⇄ 2C`)
- **Curva y teorema de la función implícita:** $f_C = 0$ da $C = Z_c(A, B)$ positivo. $F(A, B) = f_B(A, B, Z_c(A, B))$ es continua, positiva en $B = 0$, negativa para $B$ grande (`F_exists` por teorema del valor intermedio) y estrictamente decreciente en $B > 0$ (`F_uniq_lt`), definiendo una única raíz positiva $Y_r(A)$ para todo $A > 0$.
- **Uso de `implicitFunctionOfBivariate`:** En `HandImplicit.lean`, `implicit_hasDerivAt` invoca `implicitFunctionOfBivariate` de Mathlib bajo derivabilidad parcial continua en un entorno de $(x_0, Y(x_0))$, $F_y(x_0, Y(x_0)) \neq 0$, $Y(x_0) > 0$ y unicidad positiva local `huniq`. Mediante `tendsto_implicitFunctionOfBivariate` garantiza positividad local de la función implícita $\psi$, la identifica con $Y$ vía `huniq` (`ψ =ᶠ[𝓝 x0] Y`) y transfiere la derivada `-F_x / F_y`. En `Hand1568Curve.lean` (líneas 167–184), `Yr_deriv` verifica todas las hipótesis (`Fy_neg < 0`, continuidad por `fun_prop`, unicidad por `F_uniq`), y `slope_neg` deduce $\Psi'(A) < 0$ desde `Hand1568Det.lean`. El uso es completamente riguroso.

### Red 1148 (`A ⇄ 2A ; 2A ⇄ B+C ; 2B ⇄ 2C`)
- **Curva:** Parametrizada por $B$ (`y`). $f_B - f_C = 0$ fija $C = Z_f(B)$ como raíz positiva de $4k_5 C^2 + d_2 C = r(B)$, y $f_B + f_C = 0$ fija $2k_2 A^2 = N(B)$. Como $r(B)$ y $Z_f(B)$ crecen con $B$, $N(B)$ también crece (`Hand1148.lean`, líneas 35–54), por lo que el dominio admisible es un intervalo.
- **Los 5 casos de signo (`Hand1148Det.lean`):** En las líneas 32–33 se aplica `rcases le_total 0 (k2*x^2 - k3*y*z)` y `rcases le_total 0 (-d1*d2 + d1*k3*y - 4*d1*k5*z + d2*k3*z - 4*d2*k4*y + 8*k3*k4*y^2 + 8*k3*k5*z^2)`, lo que cubre exhaustivamente los 4 cuadrantes $(J \ge 0 \lor J \le 0) \times (W \ge 0 \lor W \le 0)$; el caso $J \ge 0, W \ge 0$ se subdivide mediante `le_total 0 (2*k4*y^2 - 2*k5*z^2)` en 2 subcasos, completando **5 casos exhaustivos** sin huecos. Cada rama certifica $x \cdot \det(-J) > 0$, y `Hand1148Curve.lean` (`slope_neg`) concluye $\Psi'(B) < 0$.

---

## 5. Compilación y axiomas

- **Compilación local (`lake build CSTR`):** No pudo ejecutarse en el entorno de revisión debido a restricciones de almacenamiento: `/home/spark` y `/working_dir` disponían de solo 54 MB libres (y `/tmp` de 3,5 GB), insuficientes para descargar `leanprover/lean4:v4.33.1` (preinstalado solo estaba `v4.36.0`) y la caché de Mathlib4 (`rev 0df444a360eaa60ab8c11dca51a86af692955474`).
- **Auditoría estática y registros de CI:**
  - Se escanearon los **1.359** archivos `.lean` (`lean/CSTR/*.lean` y `lean/CSTR.lean`): **0** ocurrencias de `sorry`, `admit`, `axiom`, `native_decide` o `unsafe`.
  - Los 71 reportes en `catalog/full_check/*.txt` registran `0 problems` en las tres pasadas de GitHub Actions.
  - No obstante, como `Cert3_1.lean` no está importado en `lean/CSTR.lean`, tampoco quedó cubierto por `lake build CSTR`.

---

## 6. Novedad frente a la literatura

La búsqueda bibliográfica confirma en lo esencial el posicionamiento de `LITERATURE.md`:
- [Joshi & Shiu (2013)](https://arxiv.org/abs/1108.5238) clasificaron las redes totalmente abiertas bimoleculares reversibles hasta **dos** reacciones (386 reportadas, 385 reales), y [Joshi (2013)](https://arxiv.org/abs/1207.6018) caracterizó una sola reacción no de flujo.
- [Yao, Sadeghimanesh & England (2025)](https://arxiv.org/abs/2407.01760) construyeron un conjunto de datos de redes totalmente abiertas etiquetando mediante teoría de 1 reacción e herencia desde átomos de 2 reacciones (y entrenando redes neuronales de grafos), sin clasificar exhaustivamente las redes de 3 reacciones no heredadas.
- [Peng (octubre 2026)](https://arxiv.org/abs/2610.32739) clasificó **2 especies** con hasta tres reacciones dirigidas internas y entradas/salidas lineales (681 representantes, 27 biestables) con verificador en aritmética racional (no en un asistente de pruebas).
- En formalización en Lean 4 sobre CRNT, [Chen & Huang (2026, Ripple)](https://arxiv.org/abs/2607.13531) formalizaron computación analógica y protocolos de población con CRNs, no clasificación de multiestacionariedad.

No se encontraron clasificaciones previas completas de redes totalmente abiertas con tres reacciones reversibles bimoleculares sobre tres especies ni verificaciones formales en Lean/Coq/Isabelle de multiestacionariedad de CRNs. `LITERATURE.md` es preciso y honesto al señalar que falta verificar tesis no indexadas en arXiv y consultar a Joshi y Shiu sobre la red 386 antes de publicar la corrección.

---

## 7. Problemas encontrados

| Archivo | Línea | Gravedad | Descripción |
|---|---|---|---|
| `lean/CSTR.lean` | 1–406 | **Alta** | `CSTR.Cert3_1` no está importado en `CSTR.lean`, dejando 10 redes únicas (`16, 25, 28, 37, 38, 44, 46, 57, 64, 79`) fuera de `lake build CSTR` y de `cstr-full-check`. |
| `catalog/classification_r3_n3.json` / `README.md` | 66, 117 | **Alta** | Las redes `911` y `1103` (2 de las 1.022 multiestacionarias) tienen `witness: null` y carecen de teorema en Lean; la afirmación principal sobredimensiona la cobertura verificada por el kernel (1.020 de 1.022). |
| `README.md` | 134 | **Media** | Afirma que 557 redes únicas de 3 especies por certificados están en Lean e incluidas en el chequeo completo, pero 10 de ellas (`Cert3_1`) no están en `CSTR.lean`. |
| `lean/CSTR/Nondeg.lean` | 29–46 | **Baja** | `jac` y `detL` son definiciones computacionales sobre `List ℚ` sin teorema puente que las iguale a `Matrix.det` de la derivada de Fréchet de `CSTR.F.field` (ya documentado en `README.md`). |
| `lean/CSTR/Unique3Three.lean` | 23–25 | **Informativa** | Los teoremas `unique_<id>` omiten `hu : ∀ i, 0 < u i` respecto a `atmostone_<id>` (enunciado más fuerte, válido porque `u` se cancela). |
