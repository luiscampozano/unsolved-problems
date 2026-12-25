# Segunda auditoría independiente (ronda 2) — `cstr-three-species-directed`

- **Repositorio:** `luiscampozano/unsolved-problems`
- **Rama auditada:** `claude/cstr-tres-especies`, commit `61574aa94ca32894f5895fab106e88f2356101f4` (comparado contra `0f0246123be1bd583decf3b91f70fd2bf02d7c9b`)
- **Rama de auditoría:** `gemini/auditoria-cstr-tres-especies`
- **Fecha:** 25 de diciembre de 2026
- **Modelo auditor:** Gemini (ronda 2 de auditoría independiente; no es autor)
- **Director y único autor del trabajo:** Ing. Luis Campozano, MBA

Esta ronda revisa **únicamente lo nuevo** en `61574aa9`: el **Lema 14** (`lem:coin`), la **demostración y enunciado del Lema 12** (`lem:cone`), el archivo [`lean/CSTR3/TwoIff.lean`](file:///home/antigravity/luiscampozano/unsolved-problems/problems/cstr-three-species-directed/lean/CSTR3/TwoIff.lean) (junto con sus registros de integración) y [`review/respuesta_gemini.md`](file:///home/antigravity/luiscampozano/unsolved-problems/problems/cstr-three-species-directed/review/respuesta_gemini.md), además de comprobar el fallo propio en la prueba de «hoja repetida» de la ronda 1. No se modificó ningún archivo del trabajo (`paper/`, `lean/`, `scripts/` ni `catalog/`).

---

## 1. Resumen ejecutivo

| Elemento revisado | Veredicto | Notas |
|---|---|---|
| **Lema 14 (`lem:coin`)** | **Correcto (con observaciones menores de redacción)** | Intenté refutarlo paso a paso y con código propio. No encontré contraejemplo ni hueco lógico. **Cierra matemáticamente el Hallazgo 1 de la ronda 1** (en el paper/cálculo, fuera de Lean). |
| **Lema 12 (`lem:cone`) — enunciado y prueba** | **Correcto** | Tanto en español como en inglés el enunciado define los vectores $g_{ij}$ y $g_z$ y la prueba es válida (rango $n$, descomposición no negativa y sustitución). |
| **`lean/CSTR3/TwoIff.lean`** | **Correcto según lectura y registro de CI (NO compilado localmente)** | Las pruebas de [`jac_perm_eq`](file:///home/antigravity/luiscampozano/unsolved-problems/problems/cstr-three-species-directed/lean/CSTR3/TwoIff.lean#L14-L23), [`Stable.submatrix`](file:///home/antigravity/luiscampozano/unsolved-problems/problems/cstr-three-species-directed/lean/CSTR3/TwoIff.lean#L25-L31), [`Bistable.perm`](file:///home/antigravity/luiscampozano/unsolved-problems/problems/cstr-three-species-directed/lean/CSTR3/TwoIff.lean#L34-L43) y [`bistable_two_iff`](file:///home/antigravity/luiscampozano/unsolved-problems/problems/cstr-three-species-directed/lean/CSTR3/TwoIff.lean#L47-L51) son correctas a la vista. La corrida `51842680725` de GitHub Actions muestra los 9 trabajos en verde, `leanchecker` revisó 413 módulos y solo aparecen axiomas estándar. **No compilé Lean localmente.** |
| **`review/respuesta_gemini.md`** | **Exacto y honesto** | Sus respuestas coinciden con lo comprobado. **Confirmó un error mío de la ronda 1 (Hallazgo 2b, «hoja repetida»).** |
| **Prueba propia «hoja repetida» (ronda 1)** | **FALSO POSITIVO PROPIO — retractado** | En [`attack_verifica_conos.py`](file:///home/antigravity/luiscampozano/unsolved-problems/problems/cstr-three-species-directed/review/gemini/attack_verifica_conos.py#L99-L105) elegí la línea 0 de `conos3.jsonl` (`id=28`), cuyos conos tienen `[1, 1]` hojas; la condición `if len(item[2]) >= 2:` nunca se ejecutó. Al duplicar una hoja **de verdad** (átomo 1050), tanto `0f024612` como `61574aa9` la rechazan. |

---

## 2. Qué se ejecutó y qué solo se leyó

### 2.1 Ejecutado (con comando y salida real)

1. **Inspección de `git diff --stat 0f024612..61574aa9` y lectura de archivos de `61574aa9`:**
   - Comando: `git diff --stat 0f024612..61574aa9`
   - Salida resumida: `26 files changed, 2153 insertions(+), 21 deletions(-)` (los cambios sustantivos fuera de `review/gemini*` están en `lean/CSTR3/TwoIff.lean`, `lean/AxiomCheck.lean`, `lean/CSTR3.lean`, `paper/main.tex`, `paper/main_es.tex`, PDFs, `scripts/verifica_conos.py`, `scripts/rechazo_conos.py`, `scripts/redes3_cubica.py`, `scripts/lean_datos.py`, `reproducir.sh`, workflow, `README.md`, `REVIEW.md`, `TABLERO.md`, diario y `review/respuesta_gemini.md`).

2. **Revisión de la corrida `51842680725` de GitHub Actions (NO es compilación local):**
   - Comando:
     ```bash
     gh run view 51842680725 --repo luiscampozano/unsolved-problems --json headSha,status,conclusion,jobs --jq '{headSha,status,conclusion,jobs:[.jobs[]|{name,conclusion}]}'
     ```
   - Salida: `headSha: 61574aa94ca32894f5895fab106e88f2356101f4`, `status: completed`, `conclusion: success`, los 9 trabajos (`parte (0)`..`parte (7)` y `final`) en `success`.
   - Comando de registro:
     ```bash
     gh run view 51842680725 --repo luiscampozano/unsolved-problems --log 2>&1 | grep -E "CSTR3:|bistable_two_iff|Bistable\.perm|módulos revisados|axioms" | tail -n 20
     ```
   - Salida relevante:
     - `'CSTR3.Bistable.perm' depends on axioms: [propext, Classical.choice, Quot.sound]`
     - `'CSTR3.bistable_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound]`
     - `módulos revisados: 413, todos`

3. **Auditoría de mi propia prueba «hoja repetida» y comprobación independiente de la condición del Lema 14:**
   - Script: [`review/gemini/audit_round2.py`](file:///home/antigravity/luiscampozano/unsolved-problems/problems/cstr-three-species-directed/review/gemini/audit_round2.py)
   - Comando: `python3 problems/cstr-three-species-directed/review/gemini/audit_round2.py`
   - Salida real:
     ```text
     === 1. Self-audit of duplicate_leaf ===
     conos3.jsonl line 0: id=28, cones=2, leaf counts=[1, 1]
     CONFIRMED: line 0 had NO cone with >= 2 leaves, so round-1 duplicate_leaf modified NOTHING!
     atom 1050 found: cones=2, first multi-leaf cone idx=0, leaves=2
       [0f024612] valid atom 1050           : rc=(0, 'átomos con certificado de conos correcto: 1 de 1 | casos: 4')
       [0f024612] REAL dup leaf atom 1050   : rc=(1, '    raise self._value // IndexError: list index out of range')
       [0f024612] REAL dup leaf atom 1050    : rc=(1, '    raise self._value // IndexError: list index out of range')
       [61574aa9] valid atom 1050           : rc=(0, 'átomos con certificado de conos correcto: 1 de 1 | casos: 4')
       [61574aa9] REAL dup leaf atom 1050   : rc=(1, '    raise self._value // IndexError: list index out of range')
       [61574aa9] REAL dup leaf atom 1050    : rc=(1, '    raise self._value // IndexError: list index out of range')
       [61574aa9] empty jsonl                : rc=(1, '           ^^ // AssertionError: archivo vacío')
       [61574aa9] extra deeper leaf atom 1050: rc=(1, '    raise self._value // ValueError: too many values to unpack (expected 2)')

     === 2. Independent Lemma 14 condition check on conos3.jsonl (243) ===
     conos3.jsonl blocked by Lemma 14: 243/243, failures=[]
     Sanity check on 44 bistable planar nets: blocked=0 (should be 0)
     Networks in conos3.jsonl with a nonempty autonomous E (all have <=1 bim reactant in F): 137
     ```
   - *(Nota: por diseño del script, la búsqueda del segundo caso multi-hoja también cayó en el átomo 1050, por lo que las dos líneas de `REAL dup leaf atom 1050` probaron el mismo átomo.)*

4. **Ataque numérico y estructural dedicado contra el Lema 14:**
   - Script: [`review/gemini/attack_lemma14.py`](file:///home/antigravity/luiscampozano/unsolved-problems/problems/cstr-three-species-directed/review/gemini/attack_lemma14.py)
   - Comando: `python3 problems/cstr-three-species-directed/review/gemini/attack_lemma14.py`
   - Salida real:
     ```text
     === TEST 1: Non-inert autonomous E={C} with bistable F={A,B} ===
     Base planar bistable id=1: A → 2A; 2A → 0; A+B → 0 -> permuted + 2C->0 + C->A+C
     Found bistable non-inert autonomous E={2}: x=[1. 1. 1.], y=[0.15638146 4.77154908 1.        ]
       max Re eig(Jx)=-0.1357, max Re eig(Jy)=-0.0209
       ||row2(Jx^-1) - row2(Jy^-1)|| = 0.000e+00
       max |row2(Jx^-1)[0:2]| = 0.000e+00
       max |Jx[2, :2]| = 0.000e+00
       After 1e-3 random perturbation of (k,u,d): |sx[2]-sy[2]|=0.000e+00, |sx[0]-sy[0]|=7.351e-01

     === TEST 2: Non-autonomous E={2} with engineered J_20=0 cancellation at p* ===
     Engineered cancellation network (adds A->A+C and A+C->A with ka=kb=0.05):
       ||f(x)||=1.651e-15, ||f(y)||=6.245e-16
       max Re eig(Jx)=-0.1357, max Re eig(Jy)=-0.0209
       x[2]-y[2] = 0.000e+00
       J(x)[2,0] = 0.000e+00, J(y)[2,0] = 0.000e+00
       (Both zero AT this fine-tuned parameter point despite E={2} NOT being autonomous!)
       ||row2(Jx^-1) - row2(Jy^-1)|| = 6.399e-03
       After Step 5 shift t=0.0001 on k[A->A+C] (adjusting u_2 to hold x fixed):
         ||sx - x|| = 0.000e+00 (local uniqueness holds x fixed)
         J(sx)[2,0] = 1.000000e-04 (equals t = 1.000000e-04!)
         |sx[2] - sy[2]| = 3.312931e-05 (E={2} IMMEDIATELY splits to empty!)
       Keeping ka=kb and shifting u_0 by 1e-4 (c=1 stays a root of (ka-kb*c)*a=0):
         |sx2[2] - sy2[2]| = 0.000e+00
       Keeping ka=kb and shifting d_2 by 1e-4 (moves c off 1 so a enters f_2):
         |sx3[2] - sy3[2]| = 6.398433e-07 (splits!)

     === TEST 3: Step 6 identity with negative effective inflow u_tilde_f < 0 ===
       Trial 0: u_eff=[ 12.86 -36.05], ||f(x)||=1.1e-15, ||f(y)||=4.0e-15, det J_FF(x)+det J_FF(y) = 1.421e-14
       Trial 1: u_eff=[27.25 10.52], ||f(x)||=1.4e-15, ||f(y)||=3.6e-15, det J_FF(x)+det J_FF(y) = 0.000e+00
       Trial 2: u_eff=[-33.42 -23.26], ||f(x)||=8.9e-16, ||f(y)||=0.0e+00, det J_FF(x)+det J_FF(y) = 1.332e-14

     === TEST 4: Independent Lemma 14 check on conos3, biestables3 (173), and planas3 (44) ===
       conos3.jsonl (243 nets): blocked=243/243, fails=[]
         max autonomous |E| distribution: {0: 106, 1: 88, 2: 49}
       biestables3.json count: 173 (type=list)
       biestables3 boundary-blocked (meaning NO persistent E!=empty allowed): 129/173
       biestables3 witness E stats: empty=129, auto_allowed=44, auto_disallowed=0, nonauto_pointwise=0
       planas3 bistable blocked by Lemma 14 (should be 0): 0/44
       cubica3.json count: 31
     ```

### 2.2 Solo leído (NO ejecutado)

- `paper/main_es.tex` (líneas 201–296 en `61574aa9`) y `paper/main.tex` (líneas 180–290 en `61574aa9`).
- `lean/CSTR3/TwoIff.lean` completo (líneas 1–53 en `61574aa9`).
- Diffs de `lean/AxiomCheck.lean`, `lean/CSTR3.lean`, `scripts/verifica_conos.py`, `scripts/rechazo_conos.py` (parte visible del diff) y `scripts/redes3_cubica.py`.
- `review/respuesta_gemini.md` completo (líneas 1–25 en `61574aa9`).
- `scripts/verifica_conos.py` (líneas 9–130 en `61574aa9`).
- **No compilé Lean localmente** ni ejecuté `./reproducir.sh rapido` de nuevo sobre `61574aa9` ni `scripts/rechazo_conos.py` ni `scripts/redes3_cubica.py`.

---

## 3. Auditoría paso a paso del Lema 14 (`lem:coin`)

### 3.1 Revisión de cada paso de la demostración (`main_es.tex:260-268`, `main.tex:258-266`)

1. **Existencia local de las dos ramas estables.**
   En un estado estable, todos los autovalores de $J$ tienen parte real estrictamente negativa, así que $J$ es invertible. Como las constantes $(k_r, u_i, d_i)$ son estrictamente positivas (un conjunto abierto), el teorema de la función implícita da un entorno abierto $U$ de las constantes dadas —que puede tomarse dentro de cualquier bola pequeña— con dos funciones diferenciables $x(p), y(p) > 0$, distintas y estables. **Correcto.**

2. **Elección de $p^*$ minimizando $|E|$ y constancia de $E$ en un entorno.**
   Como $x(p) \neq y(p)$, se tiene $|E(p)| \in \{0, 1, 2\}$. El mínimo se alcanza en algún $p^* \in U$. Para toda $f \notin E(p^*)$, se cumple $x_f(p^*) \neq y_f(p^*)$; por continuidad, siguen siendo distintas en un entorno abierto $W \subseteq U$ de $p^*$, luego $E(p) \subseteq E(p^*)$ en $W$. Por minimalidad, $E(p) = E(p^*) =: E$ en todo $W$. **Correcto.**

3. **Derivadas respecto de $u_j$ y $d_j$.**
   Diferenciando $f(p, x(p)) = 0$ con $f_i = u_i - d_i x_i + \sum_r k_r \delta_{r,i} x^{a_r}$ se obtiene $\partial x/\partial \theta = -J(x)^{-1} (\partial f/\partial \theta)$.
   - Para $\theta = u_j$: $\partial f/\partial u_j = e_j$, luego $\partial x_e/\partial u_j = -w_j$ y $\partial y_e/\partial u_j = -w'_j$. Como $x_e = y_e$ en $W$, $w = w'$.
   - Para $\theta = d_j$: $\partial f/\partial d_j = -x_j e_j$, luego $\partial x_e/\partial d_j = x_j w_j$ y $\partial y_e/\partial d_j = y_j w'_j = y_j w_j$. Como $x_e = y_e$ en $W$, $w_j(x_j - y_j) = 0$.
   - Si $j \notin E$, entonces $x_j \neq y_j$ en $W$, por lo que $w_j = 0$ en todo $W$.
   Signos y álgebra verificados. **Correcto.**

4. **Bloque triangular de $J(x)^{-1}$ y de $J(x)$.**
   Ordenando las especies como $(E, F)$ con $F = \{1, 2, 3\} \setminus E$, el bloque $E \times F$ de $J(x)^{-1}$ es nulo. Como $J(x)^{-1}$ es invertible y triangular inferior por bloques (tanto para $|E|=1$ como para $|E|=2$), su inversa $J(x)$ también tiene nulo el bloque $E \times F$. Como $e \neq f$, el término $-d_e x_e$ no aporta a $J_{ef}$ y queda $\sum_r k_r \delta_{r,e}\,\partial x^{a_r}/\partial x_f = 0$ en todo $W$. **Correcto.**

5. **Perturbación de cada $k_r$ dejando fijos $x$ y $d$ y ajustando $u$.**
   Fijado $p^* = (k^*, u^*, d^*) \in W$, $x^* = x(p^*) > 0$ y una reacción $r_0$, definimos para $|t|$ pequeño:
   $$k_{r_0}(t) = k_{r_0}^* + t, \quad u_i(t) = u_i^* - t\,\delta_{r_0, i} (x^*)^{a_{r_0}}, \quad d(t) = d^*,$$
   dejando fijas las demás $k_r$. Como $W$ es abierto, $p(t) \in W$ para $|t|$ pequeño; se cumple $f(p(t), x^*) = f(p^*, x^*) = 0$ idénticamente. Por la **unicidad local** del teorema de la función implícita, la rama es $x(p(t)) = x^*$. (No hace falta que $y(p(t))$ permanezca fijo.) Derivando $J(p(t), x^*)_{ef} = 0$ en $t = 0$ queda $\delta_{r_0, e}\,\partial x^{a_{r_0}}/\partial x_f|_{x^*} = 0$. Como $x^* > 0$, si $\delta_{r_0, e} \neq 0$ entonces $a_{r_0, f} = 0$ para todo $f \in F$. El caso del complejo cero $a_{r_0} = 0$ también lo cumple. **Correcto.** *(Observación menor: conviene mencionar explícitamente «por unicidad local» al decir que $x$ queda fijo.)*

6. **Caso $E$ autónomo y no vacío.**
   Si $E$ es autónomo, $J_{EF} = 0$ y $J_{EE}$ solo depende de las concentraciones en $E$. Como $x_E = y_E$, ambos jacobianos comparten el bloque $J_{EE}$ y $\det J(x) + \det J(y) = \det J_{EE} \cdot (\det J_{FF}(x) + \det J_{FF}(y))$. Sobre $F$, con $z_E$ fijo, el campo sigue siendo cuadrático; las reacciones con $|a_{r,F}| = 1$ (aunque vengan de complejos como $A+B$ con $A \in E, B \in F$) pasan a ser lineales y se cancelan en $J_{FF}(y) - J_{FF}(x)$. Si hay a lo sumo un complejo bimolecular en $F$ (note que si $|E|=2$, entonces $|F|=1$ y siempre hay a lo sumo uno, $2f$), la matriz $J_{FF}(y) - J_{FF}(x)$ tiene rango a lo sumo 1, y la prueba del Teorema 10 da $\det J_{FF}(x) + \det J_{FF}(y) = 0$.
   - Verifiqué además una posible objeción: al fijar $z_E$, el término constante efectivo $\tilde u_f$ o los términos lineales en $F$ podrían no cumplir positividad de un CSTR estándar, pero la prueba del Teorema 10 **no usa** signos de $\tilde u_f$ ni de los términos lineales (solo que $f$ sea cuadrático y $J_{FF}(y)-J_{FF}(x)$ tenga rango $\le 1$). Mi Test 3 lo confirmó incluso con $\tilde u_f < 0$.
   - Como ambos estados son estables en $\mathbb{R}^3$, $\det J(x) < 0$ y $\det J(y) < 0$, luego $\det J(x) + \det J(y) < 0 \neq 0$. Contradicción. **Correcto.**

### 3.2 Intento de contraejemplo

En `attack_lemma14.py` construí explícitamente:
- **Test 1:** una red con $E = \{C\}$ autónomo **no inerte** (`2C → 0`, `C → A+C`) y $F = \{A, B\}$ biestable. Todo coincide con el Lema 14: `w = w'`, `w_F = 0`, `J_{EF} = 0` y $x_C = y_C$ sobrevive a perturbaciones aleatorias de $(k, u, d)$.
- **Test 2:** un intento deliberado de romper el Paso 5 en una red **no autónoma**, añadiendo `A → A+C` y `A+C → A` con constantes ajustadas $k_a = k_b = 0.05$. Ahí se logra simultáneamente $x_2 = y_2 = 1$ **y** $J_{20}(x) = J_{20}(y) = 0$. Sin embargo, `||row2(Jx^-1) - row2(Jy^-1)|| = 6.399e-03 != 0`, el desplazamiento del Paso 5 ($k_a + 10^{-4}$ ajustando $u_2$) rompe inmediatamente $J_{20} = 10^{-4}$ y separa $x_2 \neq y_2$ en `3.31e-05`, y hasta manteniendo $k_a = k_b$ basta mover $d_2$ en $10^{-4}$ para separar $x_2 \neq y_2$ en `6.40e-07`. No hay contraejemplo.
- **Test 4:** en las **243** redes de `conos3.jsonl`, mi comprobación independiente confirma **243/243** sin ningún $E$ autónomo con $\ge 2$ complejos bimoleculares en $F$ (`max |E|` autónomo: 106 con 0, 88 con 1 y 49 con 2). En las **173** redes de `biestables3.json`, exactamente **129** tienen $E = \emptyset$ (y están bloqueadas en frontera por el Lema 14) y **44** tienen un $E$ autónomo permitido (las 44 planas biestables); `0` testigos caen en un $E$ autónomo prohibido o no autónomo puntual. En `planas3`, `0/44` biestables quedan bloqueadas en frontera.

### 3.3 ¿Cierra el Lema 14 tu Hallazgo 1 de la ronda 1?

**Sí, lo cierra matemáticamente en el nivel del paper (resultado calculado).**
La cadena lógica completa para cada una de las 243 redes de `conos3.jsonl` es:
1. Si tuviera dos estados estables distintos, el Lema 14 da dos estados estables cercanos cuyo conjunto $E = \{e : x_e = y_e\}$ es vacío o autónomo con $\ge 2$ reactivos bimoleculares en $F$.
2. Ninguna de las 243 redes tiene tal $E$ autónomo (243/243 comprobadas independientemente), luego $E = \emptyset$ ($\lambda_i \neq 1$ para todo $i$).
3. Si $\lambda$ cae en el borde entre dos conos abiertos (alguna $\lambda_i = \lambda_j$, todas $\neq 1$), las desigualdades estrictas ($K, u, d > 0$, $\det J(1,1,1) < 0$, $\det J(\lambda) < 0$) se conservan al mover $\lambda$ un poco hacia un cono abierto (mismo argumento de `Bad.push`).
4. En cada uno de los 20 conos abiertos, o bien un peso excluye dos estados o bien el certificado del Lema 12 da $F = \det J(1,1,1) + \det J(\lambda) \ge 0$, contradicción.

*Dos aclaraciones honestas:*
- El Lema 14 y las 251 redes **no están en Lean**.
- **(Hallazgo menor de redacción)** En [`paper/main_es.tex:274`](file:///home/antigravity/luiscampozano/unsolved-problems/problems/cstr-three-species-directed/paper/main_es.tex) y [`paper/main.tex:272`](file:///home/antigravity/luiscampozano/unsolved-problems/problems/cstr-three-species-directed/paper/main.tex), la frase de `comp:three` dice que con el Lema 14 y los conos abiertos ya basta, sin mencionar explícitamente el paso tipo `Bad.push` para cuando todas $\lambda_i \neq 1$ pero dos razones coinciden ($\lambda_i = \lambda_j$ en el borde entre conos abiertos). El argumento ya está explicado en la línea 242 (ES) / 240 (EN) y aplica igual a cualquier red, pero citarlo ahí dejaría el puente completamente explícito.

---

## 4. Auditoría del Lema 12 (`lem:cone`) — enunciado y prueba

Revisé [`paper/main_es.tex:232-238`](file:///home/antigravity/luiscampozano/unsolved-problems/problems/cstr-three-species-directed/paper/main_es.tex) y [`paper/main.tex:230-236`](file:///home/antigravity/luiscampozano/unsolved-problems/problems/cstr-three-species-directed/paper/main.tex). Ambos idiomas coinciden frase por frase.

- **Rango $n$:** Si algún $\alpha_j \neq 0$, el menor correspondiente es no nulo, luego las $n$ formas restantes tienen rango $n$. En particular, el vector $K$ queda determinado de manera única por $(c_0(K), \dots, c_n(K))$, sujeto a la única relación $\sum_j \alpha_j c_j = 0$. **Correcto.**
- **Caso imposible:** Con todos $c_j > 0$, si todos los $\alpha_j \neq 0$ tienen el mismo signo y hay al menos uno, $\sum_j \alpha_j c_j \neq 0$. **Correcto.**
- **Existencia y buena definición de $g_{ij}$ y $g_z$:**
  - Para $\alpha_i > 0 > \alpha_j$, al anular las $n-1$ formas distintas de $c_i, c_j$, la matriz tiene rango $n-1$ (porque quitar $c_i$ deja rango $n$ ya que $\alpha_i \neq 0$, y quitar una fila más deja rango $n-1$). La relación fuerza $\alpha_i c_i = |\alpha_j| c_j$, así que $c_j > 0 \iff c_i > 0$.
  - Para $i_0$ fijo con $\alpha_{i_0} > 0$ y $z$ con $\alpha_z = 0$, al anular todas las formas excepto $c_{i_0}$ y $c_z$, la relación $\sum \alpha_j c_j = 0$ reduce a $\alpha_{i_0} c_{i_0} = 0 \implies c_{i_0} = 0$, de modo que solo $c_z$ es distinta de cero (y positiva). Esto coincide con [`scripts/verifica_conos.py:93`](file:///home/antigravity/luiscampozano/unsolved-problems/problems/cstr-three-species-directed/scripts/verifica_conos.py) (`[(I[0], t) for t in Z]`). **Correcto.**
- **Descomposición no negativa:** Con $S = \sum_{\alpha_i > 0} \alpha_i c_i = \sum_{\alpha_j < 0} |\alpha_j| c_j > 0$, poniendo pesos $m_{ij} = c_i c_j / S \ge 0$ sobre los vectores con entradas $c_i = |\alpha_j|$ y $c_j = \alpha_i$ se recupera exactamente cada $c_i$ y cada $c_j$; y cada $c_z > 0$ se cubre con $g_z$. Coincide con la explicación de «repartir el lado izquierdo entre los sumandos del derecho» (y los factores positivos se absorben en $m_p$). **Correcto.**
- **Conclusión sobre $F$:** Como $F$ es homogénea de grado 3 en $K$, sustituir $K = \sum_p m_p g_p$ da un polinomio en las $m_p \ge 0$; si todos sus coeficientes son $\ge 0$, entonces $F \ge 0$. **Correcto.**

No encontré errores en el Lema 12.

---

## 5. Auditoría de `lean/CSTR3/TwoIff.lean`

Revisado por lectura completa (`61574aa9`, líneas 1–53) junto con los diffs de `AxiomCheck.lean` y `CSTR3.lean`:

- [`jac_perm_eq`](file:///home/antigravity/luiscampozano/unsolved-problems/problems/cstr-three-species-directed/lean/CSTR3/TwoIff.lean#L14-L23): demuestra que el jacobiano de la red permutada `N.image (pmr s)` con constantes y concentraciones permutadas (`K (pmr s⁻¹ r)`, `d ∘ s`, `z ∘ s`) es `(jac N K d z).submatrix s s`. Usa `sum_image` con la inyectividad de `pmr s`, `if_neg` con `s.injective`, `dl_pmr` y `dmono_pm`. **Correcto a la vista.**
- [`Stable.submatrix`](file:///home/antigravity/luiscampozano/unsolved-problems/problems/cstr-three-species-directed/lean/CSTR3/TwoIff.lean#L25-L31): demuestra que permutar simultáneamente filas y columnas preserva `Stable` usando `Matrix.det_submatrix_equiv_self s`, ya que `(1 : Matrix) = 1.submatrix s s` por inyectividad de `s`. **Correcto a la vista.**
- [`Bistable.perm`](file:///home/antigravity/luiscampozano/unsolved-problems/problems/cstr-three-species-directed/lean/CSTR3/TwoIff.lean#L34-L43): traslada todos los testigos de positividad, distinción (`s.surjective.injective_comp_right`), balances (`field_pm`) y estabilidad (`jac_perm_eq` + `Stable.submatrix`). **Correcto a la vista.**
- [`bistable_two_iff`](file:///home/antigravity/luiscampozano/unsolved-problems/problems/cstr-three-species-directed/lean/CSTR3/TwoIff.lean#L47-L51): combina `bistable_two_reactions hN hc` (ida) con `(bistable_atoms q (two_bist q hq)).perm s` (vuelta). Enunciado limpio, sin hipótesis escondidas. **Correcto a la vista.**
- `AxiomCheck.lean` añade `#print axioms CSTR3.Bistable.perm` y `#print axioms CSTR3.bistable_two_iff`, y `CSTR3.lean` importa `CSTR3.TwoIff`. Según el registro de la corrida `51842680725` de GitHub Actions, ambos dependen solo de `[propext, Classical.choice, Quot.sound]`, y `leanchecker` revisó `413` módulos. **Recordatorio:** no compilé Lean en esta máquina.

---

## 6. Revisión de `review/respuesta_gemini.md` y retractación de mi Hallazgo 2b

Revisé la tabla y el texto de `review/respuesta_gemini.md` (`61574aa9`, líneas 1–25):

1. **Hallazgo 2b («hoja repetida») — Retractación:**
   El constructor tenía razón. En mi script de la ronda 1 ([`attack_verifica_conos.py:99-105`](file:///home/antigravity/luiscampozano/unsolved-problems/problems/cstr-three-species-directed/review/gemini/attack_verifica_conos.py#L99-L105)), `conos3.jsonl` línea 0 (`id=28`) tiene conteo de hojas `[1, 1]`. Como mi bucle exigía `len(item[2]) >= 2`, nunca entró en el `if` y probó el certificado **sin modificar**.
   Al repetir una hoja **real** (en el átomo `1050`, cuyo cono `0` sí tiene `2` hojas), mi script [`audit_round2.py`](file:///home/antigravity/luiscampozano/unsolved-problems/problems/cstr-three-species-directed/review/gemini/audit_round2.py) confirma que **tanto `0f024612` como `61574aa9` rechazan el certificado** (`rc=1`, `IndexError: list index out of range` en `cubre()`). Además, en `61574aa9`, el archivo vacío ahora falla limpiamente con `AssertionError: archivo vacío` (`rc=1`).
   **Retracto formalmente el Hallazgo 2b de la ronda 1.**

2. **Resto de `respuesta_gemini.md`:**
   - La descripción del cierre del Hallazgo 1 (Lema 14) es fiel al enunciado y demostración del paper.
   - Las correcciones de `verifica_conos.py` (archivo vacío), `redes3_cubica.py` (verificaciones explícitas de linealidad en $(a,c)$, $D > 0$ y término constante positivo — solo leídas, no ejecutadas en esta ronda), Prop. 13 (`G(b)` definida) y la aclaración `519` vs `523` coinciden con los diffs vistos.
   - La sección «Lo que sigue pendiente» es transparente y precisa.

---

## 7. Hallazgos de la ronda 2

No hay hallazgos críticos ni mayores. Solo dos observaciones menores de redacción:

1. **(Menor — `paper/main_es.tex:265`, `paper/main.tex:263`, Lema 14):** En el Paso 5 de la prueba, al mover $k_r$ y ajustar $u$ para mantener $f(p(t), x^*) = 0$, conviene escribir explícitamente que $x$ sigue siendo el mismo **«por la unicidad local del teorema de la función implícita»**.
2. **(Menor — `paper/main_es.tex:274`, `paper/main.tex:272`, Resultado `comp:three`):** Al cerrar las 243 redes de `conos3.jsonl`, conviene mencionar explícitamente el argumento ya introducido en la línea 242 (ES) / 240 (EN) (`Bad.push`) para cubrir los puntos con $E = \emptyset$ donde dos razones coinciden ($\lambda_i = \lambda_j$, todas $\neq 1$).

*(También, como observación menor en mi propio código de auditoría: `audit_round2.py` repitió la prueba del átomo `1050` dos veces y `attack_lemma14.py` usó una perturbación de `u_0` que deja fijo `c = 1` en la red sintética de cancelación, como quedó documentado en su propia salida.)*

---

## 8. Lo que no se pudo comprobar

- **Compilación local de Lean 4:** solo se verificó el estado y registro de la corrida `51842680725` de GitHub Actions (`headSha = 61574aa9`).
- **Ejecución de `scripts/rechazo_conos.py` y `scripts/redes3_cubica.py` en `61574aa9`:** solo se leyeron sus diffs.
- **Lema 14 y las 251 redes biestables mínimas en Lean:** siguen fuera de Lean (y el paper lo dice).
- **Lixiviant (2026):** sigue sin leerse (fuera del alcance de los cambios de `61574aa9`).

---

## 9. Veredicto sobre si está listo para publicar

**Sí** respecto a los cambios de `61574aa9` (con las dos precisiones menores de redacción del apartado 7, opcionales pero recomendables). El Hallazgo mayor #1 de la ronda 1 queda **cerrado matemáticamente** por el Lema 14, el Lema 12 está correctamente enunciado y demostrado, `TwoIff.lean` completa la equivalencia de dos reacciones en Lean (verificado por lectura y por el registro de CI `51842680725`) y mi Hallazgo #2b de la ronda 1 queda retractado como falso positivo propio.
