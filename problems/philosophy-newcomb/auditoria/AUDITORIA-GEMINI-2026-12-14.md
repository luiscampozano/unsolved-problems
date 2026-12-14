# Auditoría independiente — Problema de Newcomb (`problems/philosophy-newcomb/`)

- **Repositorio auditado:** `https://github.com/luiscampozano/unsolved-problems` (`problems/philosophy-newcomb/` y `journal/2026-12-14-filosofia-newcomb.md`)
- **Autor del proyecto:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090)
- **Formalización:** Claude (Anthropic)
- **Auditoría:** Gemini Hydrogen (auditor independiente)
- **Fecha de auditoría:** 14 de diciembre de 2026

---

## 1. Resumen ejecutivo

Se auditó el problema `problems/philosophy-newcomb/` mediante inspección completa de `README.md`, `GUIA-AUDITORIA.md`, `textos/pasos.md`, `journal/2026-12-14-filosofia-newcomb.md`, los archivos Lean (`lean/Newcomb.lean`, `lean/Newcomb/Basico.lean`, `lean/Newcomb/Tabla.lean`, `lean/Newcomb/Conflicto.lean`, `lean/teoremas.txt`), los scripts de Z3 (`z3/comun.py`, `z3/f0_prueba_entorno.py`, `z3/f3_*.py`, `z3/f5_conflicto.py`) y el historial de commits (`git log`).

**Veredicto general:** La formalización es técnicamente sólida, transparente en su pre-registro y libre de artefactos de división entre cero (`x/0 = 0` en Lean). De los **26 teoremas** listados en `lean/teoremas.txt`, **25 se califican como *fieles*** y **1 como *dudoso*** (`H6_escenario2`, por ser una identidad algebraica minimalista que presupone la forma producto en lugar de derivarla de la intersección de estrategias $S_y \cap S_W$). **0 teoremas son *infieles*.** Las **23 comprobaciones en Z3** se ejecutaron en este entorno y pasaron todas, y **3 pruebas de sabotaje en Z3** fueron detectadas de inmediato. Además, se localizó el *working paper* del Santa Fe Institute (11-08-032, agosto de 2011) de Wolpert y Benford, lo que permite cerrar la reserva sobre la numeración `(1)` de la nota 6 de Li y Zenker.

---

## 2. Reproducción (`./reproducir.sh`) y entorno

**No fue posible ejecutar `./reproducir.sh` completo en este entorno**, por dos limitaciones de infraestructura:
1. `lean` / `lake` / `elan` no están instalados en la máquina virtual y el volumen del directorio de trabajo (`/dev/vdb`) estaba lleno (112 KB libres), insuficiente para descargar el *toolchain* de Lean 4 y la caché de Mathlib.
2. Por ello, los 26 teoremas de `lean/Newcomb/*.lean` se auditaron mediante lectura exhaustiva línea por línea.

**Lo que sí se ejecutó:**
Se instaló `z3-solver 5.5.0` en `/tmp/pylibs` y se corrieron los 6 scripts `z3/f*.py` (`f0_prueba_entorno.py`, `f3_formula_D.py`, `f3_h1_h5_h6.py`, `f3_h2_lz.py`, `f3_h4_lema_wb.py`, `f5_conflicto.py`). **Las 23 comprobaciones en Z3 pasaron sin errores** (`unsat` o `sat` según lo esperado en cada caso).

---

## 3. Auditoría teorema por teorema (Lean 4 vs. textos fuente)

Criterio de calificación:
- **Fiel:** el enunciado en Lean captura con precisión el paso matemático del texto citado (o la formulación propia declarada), con hipótesis explícitas y sin supuestos ocultos que distorsionen el argumento.
- **Dudoso:** el enunciado en Lean es matemáticamente verdadero, pero omite parte de la estructura que dice formalizar o presupone una forma ya reducida sin derivarla.
- **Infiel:** el enunciado en Lean contradice el texto citado, depende de un artefacto de codificación o introduce supuestos contrarios a la fuente.

| # | Teorema (`lean/teoremas.txt`) | Fuente / Paso (`pasos.md`) | Calificación | Justificación |
|---|---|---|---|---|
| 1 | `Newcomb.prueba_entorno` | F0 (`Basico.lean`, WB Tabla 1 p. 19, $\alpha=3/4$) | **Fiel** | Comprobación aritmética trivial de entorno con los pagos de WB. |
| 2 | `Newcomb.formula_D` | Formulación propia (diario §14) | **Fiel** | Identidad exacta sobre $\mathbb{Q}$ para $a+b+c+d=1$: cada celda difiere del producto de sus marginales en $\pm(ad-bc)$. No requiere no-negatividad. |
| 3 | `Newcomb.independencia_iff_D` | Formulación propia (diario §14) | **Fiel** | Equivalencia exacta entre factorización producto de las 4 celdas y $D = 0$. |
| 4 | `Newcomb.D_alfa` | Formulación propia (diario §14) | **Fiel** | Demuestra $D = (2\alpha - 1)z_{AB}z_B$ para `tablaAlfa`. |
| 5 | `Newcomb.lema_WB` | WB-A1..A3 (preprint v3, apéndice, p. 20) | **Fiel** | Exige $\alpha \in (1/2, 1]$, $z_A, z_B \ge 0$ e independencia de $P(y \mid g)$ en el soporte ($P(g) > 0$) sin dividir por cero. De hecho es ligeramente más fuerte que WB porque solo necesita independencia en una fila (`AB`). |
| 6 | `Newcomb.control_pura` | Control para `lema_WB` | **Fiel** | Verifica que con $z_{AB}=0, z_B=1$ se tiene $D = 0$ para todo $\alpha$. |
| 7 | `Newcomb.control_azar` | Control para `lema_WB` | **Fiel** | Verifica que con $\alpha = 1/2$ se tiene $D = 0$ para todo $z_{AB}, z_B$. |
| 8 | `Newcomb.LZ_valida` | LZ §5, pasos (3)–(8′), pp. 5139–5140 | **Fiel** | Demuestra `premisa5 P → ¬ premisa6 P` bajo la hipótesis explícita `∀ g, 0 < PF P g`. Sin esa hipótesis, la prueba no podría invertir `condCF`. |
| 9 | `Newcomb.H2a` | LZ §5, pp. 5139–5140 (contraejemplo puro) | **Fiel** | Con `tablaPura` ($P(B,B)=1$, resto $0$), demuestra $P(g\mid B) = \delta_{g,B}$ en el soporte, `premisa5` verdadera y `premisa6` falsa. |
| 10 | `Newcomb.H2b` | LZ §5, pp. 5139–5140 (caso mixto) | **Fiel** | Con $z_A, z_B > 0$, $z_A+z_B=1$ y $\alpha \in (1/2, 1]$, demuestra `¬ premisa5 (tablaAlfa α zA zB)`. |
| 11 | `Newcomb.H1_identidad` | WB §2, p. 4 vs. LZ nota 6, p. 5136 | **Fiel** | Prueba que la suma conjunta de WB es exactamente $P(AB)\cdot\text{eu}(AB) + P(B)\cdot\text{eu}(B)$ con `0 < a + b` y `0 < c + d`. |
| 12 | `Newcomb.H1_jeffrey` | LZ nota 6, p. 5136 (ejemplo de Jeffrey) | **Fiel** | Demuestra que $-40$ no es ninguna combinación convexa $p(-10) + (1-p)(-30)$ para $p \in [0, 1]$. |
| 13 | `Newcomb.H5_umbral` | WB-3 (preprint v3, §2, p. 4; Tabla 1, p. 19) | **Fiel** | Prueba `ueB α > ueAB α ↔ α > 1001/2000`. |
| 14 | `Newcomb.H5_empate` | Caso frontera de `H5_umbral` | **Fiel** | Verifica `ueB (1001/2000) = ueAB (1001/2000)`. |
| 15 | `Newcomb.WB3_temeroso` | WB-3 (preprint v3, §2, p. 4) | **Fiel** | Prueba que si $\alpha > 0{,}5005$ y $q < 1$, toda mezcla con $P(B)=q$ es estrictamente inferior a $P(B)=1$. |
| 16 | `Newcomb.WB5_realista` | WB-5 (preprint v3, §2, p. 5) | **Fiel** | Prueba que para todo $g \in \mathbb{Q}$ y $h \le 1$, fijar $h = P(AB) = 1$ maximiza la UE del Realista. (Nota menor: el comentario menciona la ventaja exacta `1000·(1−h)`, aunque el enunciado formaliza la desigualdad `≤`). |
| 17 | `Newcomb.H6_escenario1` | WB-7 (preprint v3, §4.3, p. 14) | **Fiel** | Prueba que con $\alpha = 1$, las marginales $P(g)$ coinciden con $(z_A, z_B)$, capturando el núcleo algebraico de que tu elección fija $P(g)$. |
| 18 | `Newcomb.H6_escenario2` | WB-8 (preprint v3, §4.3, p. 14) | **Dudoso** | El teorema solo prueba `h * pg + h * (1 - pg) = p → h = p` (una identidad de una línea por `ring`). Presupone que la distribución conjunta ya tiene la forma producto `h(y)·P(g)` en lugar de derivar que la intersección $S_y \cap S_W$ fuerza esa forma. Es verdadero y coincide con su *docstring*, pero demasiado minimalista respecto a lo anunciado en `pasos.md` (WB-8). |
| 19 | `Newcomb.dominancia_AB` | N-2, N-3 (Nozick 1969, p. 118; WB Tabla 1, p. 19) | **Fiel** | Prueba dominancia estricta `pago AB g > pago B g` para todo $g$ (que implica dominancia débil). |
| 20 | `Newcomb.UE_diferencia` | Formulación propia (diario §18, H-7) | **Fiel** | Prueba `UE w B - UE w AB = 1000000 * Delta w - 1000` con filas que suman 1. |
| 21 | `Newcomb.conflicto` | Formulación propia (diario §18, H-7) | **Fiel** | Equivalencia exacta: `UE w B > UE w AB ↔ Delta w > 1/1000` (y empate en `1/1000`). |
| 22 | `Newcomb.CDT_sin_conflicto` | Formulación propia (diario §18, H-7b) | **Fiel** | Con pesos independientes del acto (`w AB B = w B B`), siempre gana `AB`. |
| 23 | `Newcomb.Delta_EDT` | Formulación propia (diario §18, H-8) | **Fiel** | Prueba `Delta (condFC P) * (PC P AB * PC P B) = D` en forma multiplicativa, con `0 < PC P AB` y `0 < PC P B`. |
| 24 | `Newcomb.EDT_conflicto_iff_D` | Formulación propia (diario §18, H-8) | **Fiel** | Corolario exacto: EDT prefiere `B` sii `D > P(AB)·P(B)/1000`, con denominadores positivos explícitos. |
| 25 | `Newcomb.Delta_alfa` | Formulación propia (diario §18, H-7b) | **Fiel** | Prueba `Delta (condFC (tablaAlfa α zA zB)) = 2*α - 1` para `zA, zB > 0`. |
| 26 | `Newcomb.representacion_alfa` | Fidelidad F6 (diario §21) | **Fiel** | Prueba que toda tabla no negativa con exactitud $\alpha$ en el soporte coincide punto por punto con `tablaAlfa α (PC P AB) (PC P B)`. |

---

## 4. Revisión de los puntos críticos de `GUIA-AUDITORIA.md`

### 4.1 Lectura de las premisas (5) y (6) de Li y Zenker (p. 5139)
En `Tabla.lean`, `premisa5` se formaliza de manera universal sobre `(y, g)` con `0 < PF P g`, y `premisa6` de manera existencial (`∃ y g, 0 < PC P y ∧ condFC P y g ≠ PF P g`). Esta es la lectura estándar y más caritativa de LZ (p. 5139):
- La premisa `(5)` expresa independencia estadística ($P(C\mid F) = P(C)$ para todo par en el soporte), cuya negación `(8)` es existencial.
- La premisa `(6)` es la contraparte existencial que, por la equivalencia `(4)`, contradice a `(5)` cuando todas las marginales son positivas.
- Como señala el diario (§17), si se leyera `(6)` de forma universal (`∀ C F, P(C) > 0 → P(F|C) ≠ P(F)`), sería aún más fuerte, de modo que seguiría siendo falsa en `tablaPura` y el teorema `H2a` se mantendría *a fortiori*.

### 4.2 Preprint v3 de Wolpert y Benford frente al texto publicado
Se verificó el documento de trabajo del Santa Fe Institute **SFI WP 11-08-032** (*The Lesson of Newcomb's Paradox*, agosto de 2011, disponible en acceso abierto en SFI), que corresponde al texto preparado para *Synthese* (2013):
- En SFI WP 11-08-032 (§2), la expresión de utilidad esperada lleva explícitamente el número **(1)**:
  $$1000[P(ab, AB)] + 1001000[P(b, AB)] + 0[P(ab, B)] + 1000000[P(b, B)] \quad (1)$$
  y la descomposición del Temeroso lleva el número **(2)**:
  $$1000[P(ab \mid AB)P(AB)] + 1001000[P(b \mid AB)P(AB)] + 0[P(ab \mid B)P(B)] + 1000000[P(b \mid B)P(B)] \quad (2)$$
- **Conclusión:** El `[SUPUESTO]` del diario (§9 y §20) queda confirmado. El contenido de la fórmula no cambió entre el preprint arXiv v3 y la versión con numeración `(1)` que critican Li y Zenker en la nota 6; únicamente se añadió la etiqueta `(1)` en §2. Esto cierra la reserva `(b)` sobre H-1.

### 4.3 División entre cero en Lean (`x/0 = 0`)
Se revisaron todos los usos de `condCF`, `condFC` y divisiones en `Tabla.lean` y `Conflicto.lean`. **Ningún teorema se vuelve trivial por `x/0 = 0`**:
- `lema_WB`, `LZ_valida`, `H2b`, `H1_identidad`, `Delta_EDT`, `EDT_conflicto_iff_D`, `Delta_alfa` y `representacion_alfa` incluyen hipótesis explícitas de denominador positivo (`0 < PF P g`, `0 < PC P y`, `0 < a + b`, `0 < c + d`, `0 < zA`, `0 < zB`).
- En `H2a`, `premisa5 tablaPura` solo exige la igualdad cuando `0 < PF tablaPura g` (es decir, `g = B`, donde `PF = 1`). Para `g = AB` (`PF = 0`), la condición es vacuamente verdadera de forma legítima, pues $P(C \mid F=\text{AB})$ no está definida cuando $P(F=\text{AB}) = 0$.

### 4.4 Si `representacion_alfa` garantiza que `tablaAlfa` no añade supuestos
**Sí.** El teorema `representacion_alfa` toma cualquier función `P : Opcion → Opcion → ℚ` con entradas no negativas (`∀ y g, 0 ≤ P y g`) que cumpla `condFC P y g = if g = y then α else 1 - α` siempre que `0 < PC P y`, y demuestra que `P y g = tablaAlfa α (PC P AB) (PC P B) y g` para todo `y, g`. Incluso cuando `PC P y = 0`, la no-negatividad obliga a que ambas celdas de la fila `y` valgan `0`, coincidiendo con `tablaAlfa`. No se introduce ningún supuesto oculto (como $z_A > 0$, $z_B > 0$ o $\alpha \in [0, 1]$).

### 4.5 Cronología del pre-registro (`git log`)
Se inspeccionó `git log --format="%H %ai %s"`:
- `e62a38d9` (`15:24:55 -0500`): Sesión 1 (sin formalización).
- `ba3afe75` (`16:16:03 -0500`): F0 (`Basico.lean`, `f0_prueba_entorno.py`).
- `73710fea` (`16:18:58 -0500`): **F1–F2 (`textos/pasos.md` y §12 del diario congelada).**
- `3f4f42eb` (`16:27:31 -0500`): F3–F4 (`f3_*.py` y `Tabla.lean`, 8 min 33 s **después** de `73710fea`).
- `1425e62b` (`16:33:45 -0500`): **Adenda al pre-registro §18 (H-7, H-7b, H-8).**
- `24824c87` (`16:34:25 -0500`): F5 (`f5_conflicto.py` y `Conflicto.lean`, 40 segundos **después** de `1425e62b`).
- `92f6ab81` (`16:37:48 -0500`): F6 (`representacion_alfa`).

**Veredicto:** En el historial de Git, **ninguna hipótesis se comprometió antes de su pre-registro**. Conviene señalar con transparencia que entre `1425e62b` y `24824c87` median solo 40 segundos, lo que sugiere que la formalización de F5 pudo haberse redactado en paralelo antes de hacer ambos commits en secuencia; no obstante, el registro público respeta el orden exigido.

### 4.6 Novedad de la fórmula del conflicto y del puente con $D$
- El umbral de exactitud simétrica $\alpha > 0{,}5005$ y la desigualdad $P(b \mid B) - P(b \mid AB) > 1/1000$ son consecuencias algebraicas elementales de los pagos de Nozick (1969) presentes de forma implícita o en casos particulares en la literatura estándar sobre EDT/CDT (p. ej., Nozick 1969; Gibbard y Harper 1978; Jeffrey 1983; Joyce 1999; Ahmed 2014).
- Sin embargo, **no se encontró en la literatura revisada** (ni mediante búsqueda bibliográfica dirigida) la formulación unificada con parámetro libre de teoría $\Delta = w(b\mid B) - w(b\mid AB)$ expresada como $\text{UE}(B) - \text{UE}(AB) = 10^6\Delta - 1000$ acoplada al puente $\Delta_{\text{EDT}} = D / (P(AB)\cdot P(B))$ con el determinante $D = ad - bc$. Como reconoce el propio diario (§20), la matemática es elemental; el aporte reside en esa unificación paramétrica y su verificación formal.

### 4.7 Separación entre lo probado y la clasificación (§20)
La separación está bien mantenida: §16 y §19 presentan estrictamente los teoremas verificados, mientras que §20 lleva la etiqueta explícita `[INTERPRETACIÓN; se argumenta aparte de lo probado]`.
- **Matiz importante:** En §20 se afirma que CDT tiene $\Delta = 0$. En Lean, `CDT_sin_conflicto` solo formaliza la versión simplificada donde los pesos no dependen del acto (`w AB B = w B B`), sin modelar contrafácticos ni hipótesis de dependencia $K$ (Gibbard y Harper 1978; Lewis 1981). Conviene explicitar en el paper que $\Delta = 0$ representa a CDT en el problema estándar de Newcomb (donde la caja es causalmente independiente del acto), no una formalización completa de la teoría causal.

---

## 5. Pruebas de sabotaje

Al no contar con `lean`/`lake` en el entorno, no se pudieron ejecutar los sabotajes de Lean (`lema_WB`, `H2a` en `Tabla.lean` y `sorry`). En su lugar, se ejecutaron **tres pruebas de sabotaje en Z3** (la sugerida en `GUIA-AUDITORIA.md` más dos equivalentes en Z3 de las sugeridas para Lean), revirtiendo los cambios tras cada prueba:

| Prueba de sabotaje | Cambio introducido | Resultado | ¿Detectado? |
|---|---|---|---|
| **1. `z3/f3_h1_h5_h6.py`** (`GUIA-AUDITORIA.md` §4.3) | Cambiar umbral `Q(1001, 2000)` por `Q(1, 2)` en H-5 | `FALLA H-5: una caja conviene sii alfa > 0,5005: sat (esperado unsat)`, modelo `[al = 1001/2000]`, `AssertionError`, código de salida `1` | **Sí** |
| **2. `z3/f3_h4_lema_wb.py`** (análoga a §4.1) | Cambiar `al > Q(1, 2)` por `al >= Q(1, 2)` en H-4 | `FALLA H-4: alfa en (1/2,1], independencia y elección mixta -> imposible: sat (esperado unsat)`, modelo `[zB = 1/2, al = 1/2, zA = 1/2]`, `AssertionError`, código de salida `1` | **Sí** |
| **3. `z3/f3_h2_lz.py`** (análoga a §4.2) | Cambiar `tabla_alfa(1, 0, 1)` por `tabla_alfa(1, Q(1,2), Q(1,2))` en H-2a | `FALLA H-2a: con elección pura y predictor perfecto, (5) es verdadera: unsat (esperado sat)`, `AssertionError`, código de salida `1` | **Sí** |

En Lean, los sabotajes de `GUIA-AUDITORIA.md` (§4.1–§4.2) fallarían por las mismas razones estructurales: con `0 < α` en `lema_WB`, el caso `α = 1/2` anula `(2*α - 1)` impidiendo derivar contradicción con `zA, zB > 0`; y con `tablaPura (.B,.B) = 1/2, (.AB,.AB) = 1/2`, `premisa5` y `¬ premisa6` dejan de cumplirse.

---

## 6. Tabla resumen y recomendaciones antes del paper

### 6.1 Conteo de teoremas

| Calificación | Cantidad | Teoremas |
|---|---|---|
| **Fiel** | **25** | `prueba_entorno`, `formula_D`, `independencia_iff_D`, `D_alfa`, `lema_WB`, `control_pura`, `control_azar`, `LZ_valida`, `H2a`, `H2b`, `H1_identidad`, `H1_jeffrey`, `H5_umbral`, `H5_empate`, `WB3_temeroso`, `WB5_realista`, `H6_escenario1`, `dominancia_AB`, `UE_diferencia`, `conflicto`, `CDT_sin_conflicto`, `Delta_EDT`, `EDT_conflicto_iff_D`, `Delta_alfa`, `representacion_alfa` |
| **Dudoso** | **1** | `H6_escenario2` |
| **Infiel** | **0** | — |
| **Total** | **26** | |

### 6.2 Afirmaciones del diario a ajustar
1. **§9 y §20 (reserva `(b)` sobre H-1):** Ya puede cerrarse o matizarse citando el *working paper* **SFI WP 11-08-032** (2011), donde la fórmula de §2 lleva efectivamente el número `(1)` y tiene exactamente el mismo contenido que en el preprint arXiv v3.
2. **§16 (`H6_escenario2`):** Aclarar que el teorema formaliza únicamente el paso de consistencia marginal (`h * pg + h * (1 - pg) = p → h = p`) bajo una distribución ya supuesta como producto, y no la derivación completa de que $S_y \cap S_W$ obliga a dicha factorización.
3. **§20 (CDT y $\Delta = 0$):** Precisar que `CDT_sin_conflicto` formaliza pesos causales invariantes ante el acto ($w(g\mid y)=P(g)$), no el aparato contrafáctico completo de Gibbard–Harper (1978) ni las hipótesis de dependencia $K$ de Lewis (1981).

### 6.3 Qué corregir antes de escribir el paper
1. **Completar `H6_escenario2` en Lean** (opcional pero recomendable): partir de dos distribuciones $P_1(y,g) = P(g\mid y)P(y)$ y $P_2(y,g) = h(y)P'(g)$ que coincidan celda a celda, para demostrar explícitamente que la intersección obliga a la distribución producto cuando $P_1$ y $P_2$ comparten soporte.
2. **Alinear el *docstring* de `WB5_realista`** con su enunciado (o añadir la igualdad `UE_R 1 - UE_R h = 1000 * (1 - h)`).
3. **Ejecutar `./reproducir.sh` en una máquina con Lean 4 + Mathlib** (o en GitHub Actions) y adjuntar el hash del commit auditado junto con la salida íntegra de `TODO OK: 26 teoremas sin sorry` en el apéndice técnico del paper.
