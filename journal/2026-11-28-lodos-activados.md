# 2026-11-28 · Problema propio: varios estados estacionarios en lodos activados (ASM1)

**Agente:** Claude (claude-opus-5-5) · **Cuenta:** luiscampozano · **Sesión 1:** revisión de literatura y hoja de ruta (23:45–00:15)

**Estado:** hoja de ruta aprobada por Luis (23:46). Sesión 2 (23:46–01:46): fases 1, 2 y 3.

**Carpeta:** [`problems/activated-sludge-multistationarity/`](../problems/activated-sludge-multistationarity/)

## Pregunta
Un tanque de aireación con sedimentador, recirculación y purga es un CSTR con biomasa retenida. ¿Qué partes de los modelos IWA (empezando por ASM1) pueden tener varios estados estacionarios, y en qué rangos de TRH, edad de lodo (TRS), carga y oxígeno disuelto?

## Revisión de literatura (unos 10 búsquedas; no es prueba de novedad)

**Lo que está demostrado**
- Quimiostato con inhibición por sustrato (Haldane/Andrews): biestabilidad entre operación y lavado, conocida desde Andrews (1968).
- Quimiostato Monod con recirculación (modelo de Ramanathan y Gaudy): un solo equilibrio en el interior, con estabilidad global en casos particulares.
- Modelos de dos pasos (digestión anaerobia, nitrificación) con inhibición: biestabilidad y diagramas operativos completos (Harmand, Rapaport, Dochain 2020; Fekih-Salem, Sari y colaboradores). Siempre con una función inhibitoria (Haldane).

**Lo que hay sobre ASM1**
- Grupo Nelson, Sidhu, Watt (Wollongong / UNSW, 2007–2025): continuación numérica de ASM1 sin y con sedimentador, cascadas y sedimentador estratificado. Solo usan el TRH como parámetro, con los parámetros por defecto. Encuentran **dos bifurcaciones transcríticas** (aparecen los heterótrofos; luego los nitrificantes) y ninguna de pliegue (que es la que da histéresis).
- Nelson y Sidhu (2009) estudian cómo se mueve el segundo punto de ramificación con el coeficiente de transferencia de oxígeno, pero sin reactor con recirculación y sin buscar biestabilidad.
- Hay reducciones de ASM1 (Smets 2003, reducción por invariantes, Kron) pero para control o simulación, no para contar equilibrios.

**Lo que NO encontré**
- Una demostración de que ASM1 tenga un solo estado estacionario (o de que pueda tener varios) para todos los parámetros.
- Un análisis de ASM1 con teoría de redes de reacciones.
- Un diagrama operativo en dos parámetros (TRS × kLa, o TRS × carga) con oxígeno disuelto como variable dinámica.

**Hallazgo clave para reformular el problema:** ASM1 no tiene inhibición tipo Haldane; todas sus cinéticas son Monod. Entonces la biestabilidad clásica del quimiostato no está en ASM1. Si hay varios estados, tienen que salir de otro lado:
1. La **competencia por oxígeno** entre heterótrofos y nitrificantes cuando el OD no está controlado (kLa fijo).
2. Los **interruptores anóxicos** K_OH/(K_OH+S_O), que son decrecientes en el OD (rompen la monotonía).
3. El **lazo muerte–regeneración** (decaimiento → X_S → hidrólisis → S_S → crecimiento), una retroalimentación positiva.

**Pendiente antes de publicar:** leer completos Nelson y Sidhu (2009), Nelson et al. (2019, *Food Bioprod. Process.* 116:41-53) y Alharbi et al. (2015, cinco diagramas de respuesta con biomasa muerta reciclada), y buscar trabajos de biestabilidad por oxígeno en biopelículas y gránulos.

## Hoja de ruta propuesta

**Modelo base:** tanque aireado + sedimentador ideal + recirculación + purga. Con sedimentador ideal, los solubles salen con tasa 1/TRH y los particulados con tasa 1/TRS. Dos variantes de oxígeno: **(A)** OD controlado (fijo) y **(B)** kLa fijo (OD como estado).

**Herramienta central:** el teorema de concordancia de Shinar y Feinberg (2012) vale para cualquier cinética débilmente monótona (Monod lo es). Una red concordante no puede tener dos estados positivos. Los interruptores anóxicos no son monótonos: ahí puede romperse. Además: Z3 para decidir si existen dos estados (como en el proyecto CSTR), testigos exactos en racionales, certificados en Lean, SymPy para el álgebra y continuación numérica para los diagramas.

### Fase 1 — redes pequeñas (calibrar herramientas con resultados conocidos)
- **L1.1** Monod con remoción diferenciada (TRH ≠ TRS): a lo más un estado con biomasa.
- **L1.2** Haldane con remoción diferenciada: región biestable exacta en (TRS, S_in). Control positivo.
- **L1.3** Heterótrofos + decaimiento por muerte–regeneración + hidrólisis tipo Contois: ¿uno o varios estados?
- **L1.4** Nitrificantes solos con OD fijo: un solo estado.

### Fase 2 — ASM1 reducido (aerobio)
- **L2.1 (variante A, OD fijo):** conjetura de un solo estado con nitrificación y uno sin, sin coexistencia estable. Vía concordancia o estructura triangular.
- **L2.2 (variante B, kLa fijo):** ¿biestabilidad "nitrifica / no nitrifica" para el mismo kLa? Es el candidato a resultado nuevo con sentido de planta.
- **L2.3** Con desnitrificación (interruptores anóxicos): ¿aparece multiestacionariedad?

### Fase 3 — ASM1 completo
13 variables, 8 procesos, parámetros IWA a 20 °C y rangos del BSM1. Pasar lo encontrado en la fase 2 al modelo completo (perturbación o herencia) y construir el diagrama operativo (TRS × kLa, TRS × carga).

### Fase 4 — redacción
Traducción a lenguaje de planta, revisión externa de Gemini, paper en español e inglés para Zenodo (autores: Luis Campozano, Claude, Gemini).

## Qué funcionó y qué no
- Funcionó: la búsqueda deja claro que el análisis de ASM1 se ha hecho solo con números y en un eje (TRH).
- No funcionó: no pude leer los textos completos en esta sesión; la conclusión de novedad es provisional.

## Sesión 2 (28–29 nov, 2 h): fases 1, 2 y 3

### Fase 1 — redes pequeñas
- **L1.1 / L1.4 (Monod):** un solo equilibrio con biomasa; existe sii `μ(S_in) > b + 1/TRS`. SymPy.
- **L1.2 (Haldane):** diagrama operativo exacto; biestable sii el afluente supera la raíz mayor `S₂`. Control positivo: el método detecta la biestabilidad conocida.
- **L1.3 (heterótrofos + muerte–regeneración + hidrólisis ASM1, OD fijo).** Reducción exacta: `μ(S) = b + d` fija S; sumando las ecuaciones de S y X_S sale una recta, y queda un cuadrático en `r = X_S/X_BH`.
  - **(a) Lean:** si `μ(S_in) > b + 1/TRS`, un solo equilibrio con biomasa (`L13_unique`). La prueba: si hubiera dos, la hidrólisis por unidad de biomasa tendría que crecer y decrecer a la vez.
  - **(b) Lean:** si `μ(S_in) < b + 1/TRS` (afluente casi sin S_S), hay 0 o 2 equilibrios con biomasa y el lavado es estable. Testigo exacto en racionales con parámetros ASM1 por defecto, TRS = 10 d, X_S,in ≈ 167 mg/L: X_BH ≈ 1.298 (estable) y ≈ 5,7 mg/L (silla). Es un **efecto Allee**: pocos heterótrofos no hidrolizan lo suficiente para comer.
  - **(d) Lean:** nunca más de dos equilibrios con biomasa, para cualquier parámetro (`L13_at_most_two`): cada equilibrio da una raíz `r = X_S/X_BH` de un polinomio de grado ≤ 2 que nunca es el polinomio cero, y `r` determina el equilibrio. Con (a) y (b), **la fase 1 queda clasificada por completo**.
  - **(c) Lean:** con la misma TRS, cambiar el TRH solo escala la biomasa (biyección de equilibrios).
  - **Literatura:** que la hidrólisis cause biestabilidad ya se conoce en modelos de digestión anaerobia de tres pasos y de un reactor intestinal. Lo propio aquí: el modelo de ASM1 con TRS ≠ TRH, la condición cerrada `μ(S_in)` vs `b + 1/TRS`, la independencia del TRH y los certificados en Lean.

### Fase 2 — ASM1 reducido
- **L2.2, kLa fijo (OD como estado), heterótrofos + nitrificantes.** Reducción exacta (verificada con SymPy) a una ecuación en O: `κ(O_sat − O) = γ(S_in − S(O)) + β(N_in − N(O))`, con `γ = (1 − Y_H) − β i_XB Y_H`. Con ASM1 por defecto `γ = 0,086`.
  - **Lean:** si `γ ≥ 0`, a lo más una coexistencia, para todo TRH, TRS, kLa y carga (`L22_unique_coexistence`).
  - **Lean:** si `γ ≥ 0`, no hay biestabilidad "nitrifica / no nitrifica" (`L22_no_nitrification_hysteresis`). Clave: la identidad `κ(O₀ − O_c) = −γ(S_c − S₀) + β(N₀ − N_c)`.
  - **Z3:** con cinética ASM1 por defecto, dos coexistencias son imposibles incluso con `i_XB = 0,2` (`γ < 0`). La biestabilidad con `γ < 0` quedó *unknown* (Z3 no termina en 2 min).
- **L2.3, desnitrificación simultánea (interruptor anóxico no monótono):** 1.500 casos muestreados, ninguno con dos coexistencias. Z3 corriendo.

- **L2.1 (Lean), OD fijo:** ASM1 aerobio con heterótrofos, nitrificantes, muerte–regeneración, hidrólisis y balance de N (amonificación instantánea). Si `μ_H(S_in) > b_H + 1/TRS`, la coexistencia es única (`L21_unique`). Truco: el balance de N da X_BA como función afín decreciente de X_BH; al sustituir queda otra recta `A' X_BH + d' X_S = K` y se aplica el mismo núcleo de L1.3.
- **L2.4 (Lean), kLa fijo + muerte–regeneración + hidrólisis + nitrificantes + N:** coexistencia única si `Γ ≥ 0` (`L24_unique`). Primero una reducción exacta a una ecuación en O (validada contra simulación: O = 0,2728 contra 0,2731; X_BH 3343 en ambas) y 1.500 casos con Φ(O) siempre monótona. Luego la prueba: si O sube, bajan S y N; eso sube `c = D(S_in − S)` y la constante de la recta de L2.1, y obliga a X_BH a subir (`XH_mono`). Entonces la demanda de O sube y la oferta `kLa(O_sat − O)` baja: contradicción. Con BSM1, Γ va de 1,31 (TRS 1 d) a 0,03 (TRS → ∞): siempre positiva.
- **L2.4 b (Lean):** con `Γ ≥ 0`, tampoco hay histéresis de nitrificación con muerte–regeneración (`L24_no_nitrification_hysteresis`). Si coexisten, el OD de la coexistencia es menor que el del estado sin nitrificar; y el amonio que deja el estado sin nitrificar es mayor (aquí entra Γ cuando la coexistencia tiene menos heterótrofos). Con más O y más amonio, los nitrificantes crecen: el estado no es estable.
- **L2.3:** Z3 *unknown* tras 25 min. Búsqueda amplia (2.500 casos con constantes cinéticas ×e^±1,2, η_g 0,3–1, kLa 2–300): ninguna multiplicidad. Queda como conjetura: es el único lugar del modelo con realimentación positiva (más nitrato → más crecimiento anóxico → menos consumo de O por heterótrofos → más nitrificación).
- **L1.2 en Lean:** testigo de Haldane (S = 10 y S = 200, lavado estable) como control positivo.
- **Inóculo mínimo (L1.3 b):** `X_BH,mín ≈ (Q/V)·S*/(k_h − (b_H + 1/TRS)/Y_H)`, que no depende de X_S,in. ASM1 por defecto: 5,7 mg/L (TRS 10 d, TRH 6 h); 52 mg/L (TRS 1 d, TRH 6 h).

### Fase 3 — ASM1 completo (BSM1, 8 procesos, 12 estados)
- **kLa fijo:** 160 combinaciones (4 TRH × 5 TRS × 8 kLa), 6 arranques aleatorios cada una, integración ≥ 1.500 d: siempre un solo estado final estable.
- **OD fijo (control ideal):** 140 combinaciones; 8 marcadas como "biestables" eran falsas: están en el umbral de nitrificación, con tasa de invasión ±0,001–0,002 d⁻¹ (tiempo característico 450–1.000 d).
- **Planta BSM1 completa** (2 tanques anóxicos + 3 aerobios, Q_a y Q_r, sedimentador ideal): primero comprobé que reproduce el estado abierto de referencia en el tanque 5 (OD 0,49; NO₃ 10,5; X_BA 163, contra ~0,49 / 10,4 / 149 con sedimentador real). Luego 120 combinaciones (purga 120–1.200 m³/d → TRS 2,7–25 d; Q_a/Q_0 = 0, 1, 3, 5; aire ×0,15 a ×1,5), 5 arranques aleatorios: siempre un solo estado final.
- **Afluente particulado sin biomasa:** biestable en todo el barrido (como predice L1.3 b). Con 0,1 mg/L de X_BH en el afluente desaparece a TRS ≥ 10 d; a TRS = 3 d aguanta hasta 0,1 mg/L.

### Errores y lecciones
- **Falsa histéresis 1:** un barrido de kLa subiendo y bajando (TRS = 15 d) dio curvas distintas entre kLa 97 y 101. El diagnóstico mostró que el estado sin nitrificar ya era inestable: los nitrificantes partían de casi cero y no alcanzaron a recrecer en 400 d. Transitorio, no equilibrio. Lo dejé documentado en `fase3_histeresis.py`.
- **Falsa histéresis 2:** lo mismo con OD fijo cerca del umbral (ver arriba).
- **Testigo L1.3:** fijar dos raíces y despejar dos parámetros del afluente da la solución trivial (el sistema es homogéneo); se arregló fijando una raíz y sacando la otra por Vieta.
- **Lean:** `nlinarith` se colgaba con todo el contexto; separé el núcleo en un lema aparte (`key_contra`).
- **Escáner L2.3:** un error de índice (`len(prev)` en vez de `len(prev[1])`) hacía que nunca detectara raíces; lo encontré porque contaba 0 equilibrios en casos donde la simulación sí mostraba uno.

### Lectura de planta (para que Luis la juzgue)
1. Con agua residual doméstica, ASM1 no tiene dos estados estables. Una planta que "no recupera" la nitrificación después de volver a airear no está en otro equilibrio del modelo: o los nitrificantes están rebrotando desde muy poco (meses), o actúa algo que ASM1 no incluye (amonio libre, ácido nitroso, difusión en el flóculo, temperatura, tóxicos).
2. Cerca del umbral de nitrificación (TRS mínima para el OD que se tiene), el modelo tarda años en asentarse. Mejor resembrar que esperar.
3. El único caso biestable es un afluente particulado sin biomasa (tipo digestor aerobio con lodo estéril): exige inóculo para arrancar.
4. La edad de lodo decide si la biomasa existe y cuántos estados hay; el TRH solo escala la cantidad.

### Qué sigue
1. **L2.3 (abierto):** un tanque con kLa fijo y desnitrificación simultánea. Pista: sumando el balance de O y 2,86 × el de NO₃ se elimina la fracción aerobia φ y queda `Ψ(O, NO) = κ(O_sat − O) − 2,86·NO − c₂R − c₄A = 0`, decreciente en O y en NO si `c₂ − c₄ i_XB/den ≥ 0` (otra condición tipo γ). Falta controlar la ecuación de NO₃ a lo largo de esa curva.
2. **L2.2 con γ < 0** (i_XB > 0,117): Z3 sigue sin decidir la biestabilidad; fuera del rango físico típico.
3. **Quitar la amonificación instantánea** de L2.1/L2.4 (ASM1 exacto: X_ND → S_ND → S_NH). Los barridos numéricos con ASM1 exacto (fase 3) no muestran cambios.
4. **Siguiente familia de modelos:** nitrificación en dos pasos con inhibición por amonio libre / ácido nitroso (tipo ASM3-2N). Ahí sí hay Haldane y es donde se espera biestabilidad real (nitritación parcial).
5. **Revisión externa (Gemini)** con `problems/activated-sludge-multistationarity/REVIEW.md`, y luego el paper.

## Sesión 3 (29 nov, 07:48–10:48): pendientes y fase 4

### L2.3 — desnitrificación simultánea en un tanque: **la conjetura era falsa (en general)**
- **Reducción nueva:** sumando el balance de O y 2,86 × el de NO₃ desaparece la fracción aerobia φ:
  `Ψ(O, NO) = κ(O_sat − O) − 2,86·NO − γ₃R − c₄(N_in − N(O))/q`, decreciente en O y en NO si `γ₃ ≥ 0`.
  Queda una sola ecuación G(O) = 0 (balance de NO₃ a lo largo de Ψ = 0). Validada contra simulación
  (O = 0,7234 contra 0,7243). `fase2_L23_psi.py`, `fase2_L23_psi_check.py`.
- **Muestreo amplio** (60.000 casos, cinética ×e^±1,5): G no monótona en ~1 %, y **un caso con dos coexistencias**.
  Verificado en la EDO completa de 6 estados (residuo ~10⁻¹⁴): una coexistencia estable, una silla, y un
  **estado sin heterótrofos (solo nitrificantes) también estable**. Biestabilidad real. `fase2_L23_caso.py`.
- **Mecanismo:** con kLa bajo, los nitrificantes agotan el O; los heterótrofos dependen del NO₃ (anóxico), y si
  η_g es bajo y están cerca del límite de viabilidad (μ_H apenas mayor que b_H + 1/TRS), no pueden reinvadir.
  La sensibilidad (`fase2_L23_sens.py`) muestra que la multiplicidad se va al acercar μ_H, b_H o η_g a ASM1 por defecto.
- **Caja "de planta" — error mío y corrección:** primero usé una caja con b_H hasta 1,9 d⁻¹, tomando valores
  publicados de calibraciones de ASM1. Muestreo: 57.619 casos factibles, cero multiplicidad. **Pero la búsqueda
  adversarial (evolución diferencial) sí encontró dos coexistencias en la esquina μ_H ≈ 3, b_H ≈ 1,9, η_g ≈ 0,6,
  TRS ≈ 60 d** (otra vez: el muestreo no basta). Luego me di cuenta de que esa caja estaba mal: este modelo usa
  decaimiento simple, y los b_H publicados son de muerte–regeneración; el equivalente endógeno es
  b_H·(1 − Y_H(1 − f_P)) ≈ 0,09–0,56. Corregí la caja a b_H ∈ [0,05; 0,6] y repetí la búsqueda adversarial.
- **ASM1 completo** (muerte–regeneración con b_H = 1,89 como en la calibración publicada de 1,82, hidrólisis,
  desnitrificación): sin heterótrofos en el afluente hay dos estados (sin heterótrofos / con X_BH ≈ 112);
  **con 1 mg/L de X_BH en el afluente queda uno solo**. `fase3_L23_asm1.py`.
- **Lectura de planta:** la biestabilidad de L2.3 es el mismo fenómeno que L1.3 b: los heterótrofos se lavan y
  no vuelven. En agua residual real (que trae heterótrofos) no ocurre. Pero en un afluente pretratado, casi sin
  biomasa, con aireación muy baja y lodo muy viejo, una planta podría quedar "solo nitrificando" sin remover DQO.

### Fase 4 — ASM3 (almacenamiento, respiración endógena)
- La nitrificación en dos pasos (otra candidata) ya está resuelta en la literatura (Volcke et al. 2007, 2010:
  multiplicidad con cinética general y diagramas operativos). No la repetí.
- **ASM3, núcleo heterótrofo con OD fijo (Lean):** el crecimiento sobre X_STO fija la razón X_STO/X_H; el balance
  de X_STO fija S; queda la estructura de L1.3 (recta + hidrólisis). **Si algún equilibrio tiene S < S_in, el
  equilibrio con biomasa es único** (`asm3_unique`). Más simple que ASM1: la respiración endógena no devuelve X_S.
- **Testigo ASM3 (Lean):** con parámetros ASM3 por defecto (Gujer et al. 1999, 20 °C), TRS 10 d, TRH 6 h,
  S_S,in = 0 y X_S,in ≈ 147: dos equilibrios, X_H ≈ 907 y ≈ 0,48 mg DQO/L (`asm3_two_equilibria`). El umbral de
  inóculo es aún menor que en ASM1. S* ≈ 0,28 mg/L, así que el caso biestable exige un afluente casi sin S_S.
- **ASM3 c (Lean):** nunca más de dos equilibrios con biomasa (`asm3_at_most_two`): ASM3 queda clasificado
  igual que ASM1 (1 si S < S_in; 0 o 2 si no).

### Búsquedas adversariales (evolución diferencial)
- **L2.3, caja corregida** (b_H endógeno ≤ 0,6): la mejor pendiente mínima de G es +0,009 > 0 (semilla 3):
  no se logra romper la monotonía → unicidad con parámetros realistas (evidencia, no prueba).
- **L2.1 con N exacto** (X_ND → S_ND → S_NH): reducción exacta a F(r) = 0 (lineal en X_BA), validada contra
  simulación con 6 cifras; 17.791 casos sin multiplicidad y 3 búsquedas adversariales que no logran que F vuelva a
  cruzar cero. `fase2_L21_Nexacto.py`, `fase2_L21_adversarial.py`.

### L2.3 — refutación demostrada con aritmética de intervalos
- `fase2_L23_krawczyk.py`: parámetros racionales exactos (los de la búsqueda adversarial "caja 2", redondeados a
  5 decimales: μ_H 3003/1000, b_H 37867/20000, η_g 2411/4000, Y_H 14799/20000, kLa 96487/5000, TRS 297747/5000 d,
  TRH 2769/10000 d, ...). Con mpmath.iv (redondeo dirigido):
  - **Test de Krawczyk:** dos cajas disjuntas (radio relativo 10⁻²⁰), cada una con exactamente un equilibrio de
    coexistencia (X_H, X_A > 0). **Queda demostrado que la coexistencia no es única en este modelo.**
  - **Estabilidad (Routh–Hurwitz en intervalos):** la coexistencia con O ≈ 0,287 es localmente asintóticamente
    estable; la de O ≈ 0,073 tiene det(J) < 0, así que tiene un autovalor real positivo (silla).
  - **Estado sin heterótrofos:** existe (Krawczyk en las 5 variables restantes) y es estable (Routh–Hurwitz en el
    sistema completo de 6). → **biestabilidad demostrada** (prueba asistida por computador, no Lean).
- Ojo: los parámetros son de la esquina de la caja equivocada (b_H endógeno 1,89, que no es realista). El
  resultado matemático es correcto; su relevancia de planta es baja (ver arriba).

### L2.3 — diagrama de bifurcación en kLa (caso biestable, `fase2_L23_bifurcacion.py`)
| kLa (d⁻¹) | coexistencias (O) | estado sin heterótrofos |
|---|---|---|
| < 18,6 | ninguna | estable |
| 18,6 | 0,081 (silla) y 0,232 (estable) | estable → **biestable** |
| 19,8 | 0,069 y 0,326 | estable → **biestable** |
| 21,1 | 0,062 y 0,442 | estable → **biestable** |
| 22,4 | 0,600 | invadible |
| ≥ 23,9 | ninguna (la reducción deja de ser factible; se pierden los nitrificantes) | invadible |

**Ventana de histéresis de aireación** (~18,3 a ~22 d⁻¹): subiendo el aire desde un estado sin heterótrofos, la
remoción de DQO no vuelve hasta kLa ≈ 22; bajándolo desde la coexistencia, se mantiene hasta ≈ 18. Un pliegue
(≈ 18,3) y una transcrítica (≈ 22). Recordar: parámetros no realistas (b_H endógeno 1,89).

### Error corregido en la conjetura refinada
La primera corrida de `fase2_L23_refinada.py` (penalizar casos con el estado sin heterótrofos estable) tenía un
error: buscaba el estado "solo nitrificantes" empezando en un O donde el amonio requerido es infinito, y siempre
respondía "no existe". La penalización nunca se aplicaba. Corregido (ahora da −0,0405 en el caso conocido, igual
al autovalor de la EDO) y relanzado.

### Estabilidad exacta de los testigos (`estabilidad_exacta.py`)
Los equilibrios testigo son racionales → jacobiano, polinomio característico y menores de Hurwitz exactos:
L1.3 b: X ≈ 1298 estable (autovalores ≈ −453,6; −41,1; −0,33), X ≈ 5,67 silla (+0,398). ASM3 b: X_H ≈ 907
estable, X_H ≈ 0,48 silla (+0,174). Haldane: S = 10 estable, S = 200 silla, lavado estable.

### Otro error de diseño (búsqueda refinada)
La penalización (+10) no dominaba porque la pendiente mínima de G puede ser −34: el optimizador "pagaba" la
penalización y devolvía casos con el estado sin heterótrofos ESTABLE. Esos resultados no dicen nada sobre la
conjetura. Ahora la pendiente se recorta a [−1, ∞) (todo caso penalizado puntúa ≥ 9). Relanzado.

### ASM3 completo (fase 3 para ASM3, `fase4_asm3_full.py`)
12 procesos (almacenamiento y crecimiento aerobio/anóxico, respiración endógena de X_H, X_STO y X_A,
nitrificación), parámetros de Gujer et al. (1999) a 20 °C, un tanque con kLa fijo, TRH 6 h,
TRS 3–40 d, kLa 5–240, 5 arranques aleatorios. Comprobado: la DQO cierra en cada proceso.
- **Afluente típico** (S_S 60, X_S 150, X_H 30, NH₄ 25): 30/30 combinaciones con un solo estado.
- **Afluente particulado sin biomasa** (S_S 0, X_S 300, X_H 0): biestabilidad real en 7/30 combinaciones,
  entre "solo heterótrofos" (consumen el O, los nitrificantes no crecen) y "solo nitrificantes" (sin S_S ni X_H
  en el afluente, los heterótrofos no pueden arrancar: efecto de siembra de ASM3 b).
- **Afluente con S_S pero sin X_H:** 3 marcas de "biestable" son artefactos (X_A 0,0 contra 0,1: transitorio
  lento con los nitrificantes en el umbral, igual que en la fase 3 de ASM1).

### L2.3 — la conjetura refinada también es falsa: biestabilidad entre DOS coexistencias
- Conjetura refinada: "si los heterótrofos pueden invadir el estado sin heterótrofos, la coexistencia es única".
  Tras corregir dos errores en la búsqueda (función de invasión y penalización), el objetivo nuevo (¿G vuelve a
  cruzar cero después del primer cruce?) encontró en la semilla 1 **tres coexistencias** con el estado sin
  heterótrofos invadible (+0,028).
- **Demostrado con intervalos** (`fase2_L23_krawczyk.py tri`, 150 dígitos, cajas de radio relativo 10⁻⁷⁵):
  tres equilibrios de coexistencia distintos; A (O ≈ 0,032, X_H ≈ 134, X_A ≈ 298, dominan los nitrificantes,
  S ≈ 319 de 340: casi no remueve DQO) **estable**; silla (O ≈ 0,047) inestable; B (O ≈ 0,41, X_H ≈ 1151,
  X_A ≈ 95) **estable**. El estado sin heterótrofos es inestable. → biestabilidad entre dos estados que tienen
  ambos heterótrofos y nitrificantes.
- Detalle técnico: con 40 dígitos, Routh–Hurwitz no certificaba A (Δ₆ cruzaba el cero por sobreestimación: el
  sistema es muy rígido, autovalores de −30.115 a −0,021). Con 150 dígitos y Δ₆ = a₆·Δ₅ (identidad exacta), sí.
- **Parámetros:** μ_A 3,57, b_H endógeno 2,37 (≈ 7,9 de muerte–regeneración), TRH 1,2 h: físicamente implausibles.
- **Siembra** (`fase2_L23_tri_siembra.py`): con X_H,in = 1 mg/L ya hay un solo estado (con TRH 1,2 h, eso aporta
  20 mg/L/d de biomasa).

### Conjetura unificadora (para la próxima etapa)
Todos los casos de multiestacionariedad encontrados en ASM1 y ASM3 (L1.3 b, ASM3 b, L2.3 con exclusión de
heterótrofos, L2.3 con dos coexistencias, ASM3 completo con afluente particulado) **desaparecen cuando el afluente
trae heterótrofos activos** (X_H,in ≳ 1 mg/L). Conjetura: un CSTR con ASM1/ASM3, sedimentador ideal y X_H,in > 0
(por encima de un umbral pequeño) tiene un único estado estacionario estable. Encaja con la experiencia de planta:
el agua residual cruda siempre siembra el reactor.

### Conjetura de siembra, caso L1.3 (`fase5_siembra_L13.py`, `fase5_siembra_caso.py`)
- Con X_H,in > 0 el lavado deja de ser equilibrio. Reducción exacta a una variable S:
  X = D·X_H,in/(m − μ(S)); la recta queda A·X + d·X_S = c′(S) + D·X_S,in con c′ = D(S_in − S) + D·X_H,in/Y.
  Si c′ > 0 en los equilibrios, el lema de estática comparativa (`XH_mono`) daría unicidad; pero c′ < 0
  ocurre a menudo (4.089 raíces en el muestreo), así que esa vía no basta.
- **La siembra no siempre elimina la biestabilidad:** 189 de 40.000 casos con 2–3 equilibrios, confirmados por
  simulación desde arranques distintos. Casi todos con X_H,in muy chico (mediana 0,0066 mg/L; umbral de 10⁻⁴ a
  0,8 mg/L). Pero el peor caso (μ_H 1,61 contra b_H 1,23, Y_H 0,9, S_in ≈ 0, X_S,in ≈ 827, TRS 51 d) sigue
  biestable con X_H,in = 18,7 mg/L y recién es único con ≈ 47 mg/L.
- **Conjetura corregida:** el umbral de siembra crece cuando los heterótrofos están cerca de no poder crecer
  (μ_H apenas mayor que b_H + 1/TRS). Con cinética realista es de milésimas a décimas de mg/L.
- **Defecto numérico de la reducción:** 11.001 casos con "cero equilibrios" son estados casi lavados
  (X ~ 0,001–0,006, X_S ≫ X) donde g = r/(K_X + r) está a 10⁻⁶–10⁻¹⁶ de 1 y la cancelación los oculta. Por eso
  las afirmaciones de multiplicidad de esta sección se verificaron por simulación directa, no con la reducción.
- **L1.3 e (Lean): con siembra y S_S suficiente, unicidad** (`L13_seed_unique`). Si X_H,in > 0 y
  μ(S_in) ≥ b + 1/TRS: en todo equilibrio μ(S) < m ≤ μ(S_in), así que S < S_in y c′ > 0; con S₁ < S₂ la ecuación
  de X da X₁ < X₂ y `XH_mono` da X₂ < X₁. Contradicción. Es el caso normal de planta, y explica por qué todos los
  casos multiestables con siembra tenían S_in ≪ S*.
- **L2.1 con siembra (Lean):** el mismo argumento vale para OD fijo con nitrificantes, muerte–regeneración,
  hidrólisis y N (`L21_seed_unique`): la recta conserva su forma con constante decreciente en S. Hubo que sacar
  los pasos no lineales a lemas propios (`seed_growth`, `seed_dec`) con su identidad algebraica explícita
  (la diferencia es exactamente μ_H·K_S·(S_a − S_b)); dentro del teorema, `nlinarith` agotaba el tiempo.
- **L2.4 con siembra (Lean), el caso más realista** (`L24_seed_unique`): kLa fijo (O como estado),
  muerte–regeneración, hidrólisis, nitrificantes, N y X_H,in > 0; con Γ ≥ 0 (vale con BSM1/ASM1 para toda TRS) y
  S < S_in, la coexistencia es única. Prueba: si O₁ < O₂, el balance de O da X_H,1 > X_H,2; si además S₁ < S₂, el
  crecimiento con siembra (μ crece en S y en O) da X_H,1 < X_H,2; si S₁ ≥ S₂, la estática comparativa
  (`XH_mono_le`) da X_H,1 ≤ X_H,2. Con O igual, S igual por el mismo par de argumentos. Compiló a la primera.
  **Ojo:** no incluye desnitrificación (L2.3 muestra que con desnitrificación simultánea puede romperse, aunque solo
  con parámetros implausibles y sin siembra suficiente).
- **L2.4 b con siembra (Lean):** tampoco hay histéresis de nitrificación (`L24_seed_no_nitrification_hysteresis`).
  El paso 1 de L2.4 b (O de coexistencia < O sin nitrificar) usaba que S queda fijo por O; con siembra se
  reemplazó por el par "crecimiento con siembra / estática comparativa". Los pasos 2 y 3 quedan igual porque
  los términos D·X_H,in se cancelan. Compiló a la primera.
- **ASM3 con siembra (Lean):** con X_H,in > 0 y S < S_in en los equilibrios, el equilibrio es único
  (`asm3_seed_unique`). Argumento en una variable: si X_H sube, u = D·X_H,in/X_H baja; suben la razón X_STO/X_H,
  κ = k_STO s(S) y S; por la recta baja X_S y con ella la hidrólisis por biomasa; pero la ecuación de S exige que
  suba. Comprobado que no es vacuo (parámetros ASM3 por defecto, X_H,in de 0,01 a 30 mg/L: S ≈ 0,21–0,28 < S_in).
  Compiló a la primera.

### Verificación final (sesión 3)
- Lean desde cero (`rm -rf .lake/build && lake build`): compila, 18 teoremas principales (corregido: antes dije 19 por error de conteo), sin `sorry`, solo los
  axiomas estándar (propext, Classical.choice, Quot.sound).
- Re-ejecutados: testigos exactos (L1.3, ASM3), estabilidad exacta, Krawczyk (dos casos de L2.3, 150 dígitos),
  validación de N exacto. Los datos de L2.3 que estaban en /tmp ahora están en `scripts/datos/`.

### Qué sigue (actualizado)
1. **Siembra + desnitrificación simultánea** (L2.3) en una caja realista: ¿se puede demostrar unicidad? La
   reducción Ψ/G sirve de punto de partida.
2. **ASM3 con nitrificantes y kLa fijo** (análogo de L2.4 s).
3. **Quitar la amonificación instantánea** de L2.1/L2.4 en Lean (hoy: evidencia numérica fuerte, F(r) exacta).
4. **Sedimentador real** (Takács / teoría de flujo): fuera de ASM, con multiplicidad conocida en la literatura
   (Diehl, Bürger); revisar si cambia algo de lo nuestro.
5. **Revisión externa (Gemini)** con `REVIEW.md`; después, el paper (español e inglés) para Zenodo.

## Sesión 4 (29 nov, 09:39–11:39): cierre para la revisión de Gemini

### Siembra + desnitrificación simultánea (`fase5_siembra_L23.py`)
- La reducción Ψ/G se extiende a X_H,in > 0 sin cambiar Ψ (usa R = Y_H(S_in − S), que sale del balance de S).
  Solo cambia el cálculo de S: μ_H,máx s(S) T(O, NO) = m_H − D·X_H,in/X_H(S), con
  X_H(S) = (Y_H D (S_in − S) + D X_H,in)/m_H; el lado izquierdo crece y el derecho decrece en S, así que hay una
  sola raíz en (0, S_in). Validada contra simulación (O = 0,7237 contra 0,7239).
- Muestreo en la caja amplia (6.000 casos, X_H,in 0,5–60): 0 casos con ≥ 2 coexistencias (sin siembra, la misma
  caja daba ~1 % de G no monótona y casos múltiples).
- Evolución diferencial (objetivo: que G vuelva a cruzar cero): caja realista y caja amplia, semilla 1, ambas con
  objetivo 0 → no logra una segunda coexistencia. (Las semillas 2 se detuvieron para terminar antes del tope.)
- **Conclusión:** con siembra no hay evidencia de multiplicidad ni siquiera con desnitrificación simultánea.
  Sigue sin demostración.

### Paquete de revisión
- `REVIEW.md` reescrito: qué se pide, cómo reproducir, afirmaciones A (Lean), B (testigos exactos e intervalos),
  C (numéricas), puntos débiles y literatura.
- `reproducir.sh` + `requirements.txt`: Lean desde cero + 18 teoremas con axiomas estándar + 11 comprobaciones de
  scripts. Corrida completa a las 10:52: **TODO OK**.
- `lean/README.md`: índice de teoremas con hipótesis.
- Prompt para Gemini guardado en el Proyecto: `claude/prompt-gemini-revision-lodos.md` (su entrega va a
  `REVISION-GEMINI.md` en esta carpeta).
- Corrección: el número de teoremas principales es 18 (antes dije 19).

## Sesión 5 (29 nov, 11:15–13:15): los tres pendientes

Meta: demostrar o documentar como conjetura los tres abiertos: (1) ASM3 + nitrificantes con kLa fijo,
(2) amonificación exacta en L2.1/L2.4, (3) siembra + desnitrificación simultánea.

### (1) ASM3 aerobio + nitrificantes + N, kLa fijo (`scripts/fase6_asm3_kla*.py`)
- **Reducción exacta.** Para cada O el núcleo heterótrofo de ASM3 sale en forma cerrada (τ, ρ = X_STO/X_H, κ,
  S, r = X_S/X_H, X_H); N(O) sale de los nitrificantes y X_A del balance de N, que es afín. Las coexistencias son
  las raíces de kLa = D·q(O), q = demanda de O/(O_sat − O). q es proporcional a D: el TRH no cambia el número.
- **Medición previa:** la demanda total crece con O en 1.487 de 1.488 casos (la excepción: caída relativa
  1,6e-4, real pero con pendiente −15 que exige kLa < 15 d⁻¹), pero X_H(O) y κ(O) **no** son monótonas en un
  tercio de los casos, así que el argumento de L2.4 (Γ ≥ 0) no se traslada.
- **Muestreo de q (caja ancha, 4.000 casos):** 2 con q no monótona. **Evolución diferencial:** encuentra q muy
  no monótona, siempre con TRS ~75 d y X_S,in ~1.300 mg/L.
- **Verificación en ASM3 completo** (`fase6_asm3_kla_full.py`, Newton desde 60 arranques + autovalores): con el
  caso del muestreo (TRS 16 d, TRH 6 h, S_S,in 17, X_S,in 376) hay, para kLa 70–115 d⁻¹, **dos estados
  estables** (uno nitrificando con O ≈ 2–4,5; otro sin nitrificantes con O ≈ 0,02) **y una silla**. Se mantiene
  con los procesos anóxicos y el N de S_S/X_S de ASM3 por defecto (`ASM3_COMPLETO=1`). **La unicidad general es
  falsa.**
- Pero el lodo es absurdo: **X_S ≈ 21 g/L** (y X_STO ≈ 4,8 g/L en el estado de OD bajo). Con 10 mg/L de X_H en el
  afluente queda un solo estado estable; con 1 mg/L no basta.
- **Caja plausible** (parámetros ×e^{±0,5}, TRS 3–30 d, TRH 2–24 h, sólidos ≤ 8 g/L): 1.366 casos con
  coexistencia, 0 biestables para kLa 5–400 d⁻¹ (contando el estado sin nitrificantes no invadible,
  `fase6_asm3_kla_estados.py`); 3 búsquedas adversariales sobre q (`fase6_asm3_kla_plaus.py`) terminan las
  tres en pendiente log-log mínima +0,025 (q creciente). Caja amplia: 2/1.308 biestables, ambos con sólidos > 12 g/L.
- **Mecanismo (lectura de planta):** con OD casi cero los heterótrofos decaen menos, se acumulan, hidrolizan más
  particulado y consumen más oxígeno, así que la demanda heterótrofa **baja** al subir el OD. El tanque puede
  quedarse con OD ≈ 0 sin nitrificar, o en el estado que nitrifica, con el mismo aire.
- **Errores/avisos:** la reducción no lleva i_N,SS ni i_N,XS, y el primer intento de simular desde las raíces
  predichas cayó en otro estado. Por eso la verificación final se hizo con Newton en el modelo completo y no con
  la reducción. El testigo es numérico (no intervalos): **no** se movió a la sección B.
- **Estado:** la conjetura que queda es la unicidad con lodo realista. No hay prueba formal.

### (2) Amonificación exacta y (3) siembra + desnitrificación simultánea
- No se logró prueba formal en el tiempo. Quedan como **conjeturas con evidencia numérica** (C4 y C6 de
  `REVIEW.md`). En (2), la función reducida F(r) no es monótona en 58 casos, así que hace falta otro argumento
  (o una prueba asistida por computadora sobre una caja). En (3), la reducción Ψ/G con siembra es el punto de partida.

### Documentos
- README de la carpeta (no el de la raíz): resumen 5, fila F6, lectura de planta 6, "Abierto" reescrito con los
  tres pendientes. `REVIEW.md`: C9, C10 y puntos débiles 8–9. `reproducir.sh`: 2 comprobaciones nuevas
  (contraejemplo ASM3 y su eliminación con siembra). Teoremas en Lean: siguen siendo 18, sin cambios.
- **Verificación final (11:39):** `./reproducir.sh` desde cero → Lean compila, 18 teoremas con axiomas estándar,
  sin `sorry`, 13 comprobaciones de scripts: **TODO OK**. Prompt de Gemini actualizado en el Proyecto (C1–C10 y
  los tres abiertos).

## Sesión 6 (29 nov, 11:51–14:51): cerrar los tres pendientes para Gemini

Pedido de Luis: entregar a Gemini algo terminado, sin pendientes abiertos.

### (2) Amonificación exacta, OD fijo: **demostrado en Lean** (`L21_amon_unique`, `lean/Sludge/L21Amon.lean`)
- El argumento de las pruebas anteriores ("F(r) siempre crece") no sirve: F no es monótona en 58 casos. Nuevo
  argumento con dos balances:
  1. **DQO:** si X_H sube, r = X_S/X_H sube, y el balance de DQO obliga a que X_A suba al menos a/((1−f_P) b_A)
     por unidad de X_H (a = m_H/Y_H − (1−f_P) b_H > 0).
  2. **N:** X_A solo puede subir tanto como suba la amonificación k_a S_ND X_H, y esta está acotada: el N
     hidrolizado sube a lo más lo que sube el X_ND producido, y la fracción amonificada k_a X_H/(D + k_a X_H)
     sube a lo más k_a·ΔX_H/D (con la desigualdad 4 k_a D X_H ≤ (D + k_a X_H)² para el término de b_H).
  Las dos cosas son incompatibles si `a Q' > (1 − f_P) b_A [k_a (S_ND,in + X_ND,in) + e b_H/4 + k_a e b_A X̄_A]`.
- La condición no depende del TRH. Con BSM1 el cociente va de 26,5 (TRS 3 d) a 1,10 (TRS 100 d); con ASM1, de 7,2
  a 1,19. En una caja ×e^{±0,5} alrededor de BSM1 con TRS 3–30 d se cumple en el 95,4 % (`fase7_L21_amon_cond.py`).
- Lean: el primer intento agotó el límite de heartbeats (un lema enorme); se resolvió sacando dos lemas
  (`amon_partB`, `amon_final`) con pasos `mul_le_mul` explícitos. Un signo de `linear_combination` corregido.
  Solo axiomas estándar, sin `sorry`. Teoremas principales: 19.
- Queda solo con evidencia numérica: L2.4 (kLa fijo) con N exacto y el 5 % fuera de la condición.

### (3) Siembra + desnitrificación simultánea: **la siembra sola no basta (intervalos)**
- Como los equilibrios del caso "tri" de L2.3 son hiperbólicos, debían sobrevivir a una siembra chica. Se comprobó
  con prueba asistida: con X_H,in = 0,05 y 0,01 mg/L hay tres coexistencias, dos estables (Krawczyk + Hurwitz,
  `fase8_L23_siembra_krawczyk.py`). Por continuación, la biestabilidad desaparece en X_H,in ≈ 0,073 mg/L.
- Primer intento fallido: el filtro de equilibrios descartaba el estado con X_A = 0; se separaron las coexistencias.
- Enunciado final: con S_S suficiente y sin desnitrificación simultánea, la siembra garantiza unicidad (Lean);
  con desnitrificación simultánea no, aunque el umbral en el caso conocido es de centésimas de mg/L y en la caja
  amplia con X_H,in ≥ 0,5 mg/L no hubo multiplicidad (numérico).

### (1) ASM3 + nitrificantes, kLa fijo: **contraejemplo demostrado con intervalos**
- `fase6_asm3_kla_krawczyk.py`: ASM3 completo (12 procesos, anóxicos y N por defecto) en racionales exactos;
  Krawczyk en 10 variables para los tres equilibrios; Hurwitz con eliminación gaussiana en intervalos.
- Error/ajuste: a 60 dígitos la eliminación sobreestimaba (los coeficientes van de 1 a 10⁵²) y un menor quedaba
  con 0 dentro. A 200 dígitos y cajas de radio 10⁻¹⁶⁰ todo se certifica: dos estables y uno inestable (p(0) < 0).
- En los estados sin nitrificantes, X_A = S_NOX = 0 exactamente (caras invariantes); son equilibrios legítimos.

### Estado final
- Demostrado (Lean): 19 teoremas. Demostrado con intervalos: B4–B7. Numérico: C1–C10.
- Lo único que queda solo con evidencia numérica, dicho explícitamente en README y REVIEW: que los contraejemplos B6
  y B7 no ocurran con lodo y siembra realistas, y la amonificación exacta con kLa fijo o fuera de la condición.
- **Verificación final (12:15):** `./reproducir.sh` desde cero → 19 teoremas con axiomas estándar, sin `sorry`;
  16 comprobaciones de scripts (incluidas las tres pruebas nuevas con intervalos y la condición de A9): **TODO OK**.
- Intenté extender A9 a kLa fijo (L2.4 con N exacto) y no lo logré: el paso "si sube el O, sube X_H" de L2.4 usaba
  que X_A es afín en X_H, y con la cadena exacta solo tengo una desigualdad. Queda cubierto solo por ASM1 completo
  (C1, C2), dicho así en REVIEW.

## Sesión 7 (29 nov, 12:18–): prueba asistida en rango realista y propuesta experimental

Pedido de Luis: intentar la prueba con intervalos de lo que quedó como evidencia numérica, y dejar lo experimental
como propuesta para que otros pongan a prueba la teoría.

### Prueba con intervalos de ASM3 + nitrificantes, kLa fijo, cinética por defecto: **no terminó**
- Plan: con cinética ASM3 por defecto y caja operativa (TRS 3–30 d, S_S,in 20–300, X_S,in 20–500, N_in/DQO 0,06–0,2),
  certificar (Q) q creciente, (H) q_H creciente, (G) un solo cruce ascendente de X_A y (P) amonio no agotado. Eso
  da a lo más una coexistencia y sin histéresis (el argumento está en el encabezado de `fase9_asm3_kla_prueba.py`).
- Numérico primero (`fase9_asm3_defecto_muestreo.py`): margen positivo en 3.000 casos (pendiente mínima de log q
  contra log O: +0,05).
- Intento 1: bolas Arb + derivación automática en O, r por bisección. Sobreestimación enorme (±422 sobre 341 con
  celdas del 1 %).
- Intento 2: expresiones simbólicas en SymPy con r explícito (la ecuación de r es cuadrática) para la forma
  centrada. SymPy no terminó en 10 min al derivar; abandonado.
- Intento 3: jets de segundo orden propios (valor, d/dO, gradiente y gradiente de d/dO) sobre Arb, forma centrada,
  r explícito, ν evaluado en los extremos (entra lineal), y solo equilibrios con S_S ≤ 20 mg/L. Rápido (0,6 ms por
  celda), pero la forma centrada de primer orden obliga a refinar casi uniformemente. A profundidad 14 fallan
  15.616 de 15.808 celdas; el avance medido (0,04 % del volumen en 2 min) implica días de CPU con 2 núcleos.
  **Detenido.** El script queda con su estado en el encabezado y no forma parte de las afirmaciones.
- Para terminarlo haría falta: modelos de Taylor de orden alto, reparametrizar O por S (monótona), y cómputo en
  paralelo en un clúster. Es un proyecto aparte.

### Propuesta experimental (`PROPUESTA-EXPERIMENTAL.md`)
- Cinco predicciones refutables: P1 sin histéresis de nitrificación con agua residual normal; P2 la TRS manda y no el
  TRH; P3 inóculo mínimo con afluente estéril particulado; P4 desnitrificación simultánea con aire muy bajo;
  P5 afluente muy particulado + aire justo (el contraejemplo B6 no debería aparecer con SSLM ≤ 8 g/L).
- Regla clave: aire constante (kLa fijo) y no OD controlado. Reactor recomendado: MBR, que se parece al
  sedimentador ideal y fija la TRS con la purga. Criterio de "dos estados", mediciones mínimas, uso de datos SCADA
  y registro previo.

## Sesión 8 (29 nov, 12:58–): prueba computacional de B8 — **lograda**

Pedido de Luis: "quiero la prueba computacional, hay que agotar todos los recursos antes de publicar".

### Qué se demostró (B8)
ASM3 aerobio con almacenamiento + nitrificantes + N, kLa fijo, cinética ASM3 por defecto (Gujer 1999). Para
TRS 3–30 d, S_S,in 20–300, X_S,in 20–500 mg DQO/L, N_in/(S_S,in + X_S,in) 0,06–0,2, todo TRH y todo kLa, entre los
equilibrios con heterótrofos y S_S ≤ 5 mg/L: a lo más uno con nitrificantes, a lo más uno sin ellos, y si existe el
primero, el segundo es invadible (sin histéresis de nitrificación). Prueba con aritmética de bolas Arb.

### Cómo se llegó (y qué falló en el camino)
1. **Cuello de botella en g′** (casi cero con OD alto). Solución matemática: (G) solo hace falta en los ceros de g
   (si g′ > 0 en cada cero, el cruce es único y ascendente). Pasó de 0,04 % a 15 % del volumen por minuto.
2. **Atasco cerca del umbral de los nitrificantes** (N* = K_NH m_A/viaA, empinado). Identidad exacta:
   m_A′ viaA − m_A viaA′ = −μ_A d τ_A′, o sea −N*′ = K_NH μ_A d τ_A′/viaA² > 0. Con eso critQ se separa en términos de
   signo conocido. Error encontrado: la bola x·x pierde el signo cuando el radio es comparable al centro (Arb
   multiplica las bolas como independientes); se corrigió usando el intervalo [lo², hi²].
3. **Frontera N* ≈ N_in** (sin coexistencia, pero g pasa por 1/viaA). Polinomio sin división:
   h_B = (N_in − βX_H) viaA − K_NH m_A, con h_B ≥ 0 ⇔ g ≥ 0. En la coexistencia viaA ≥ K_NH m_A/N_h, y eso acota −N*′.
4. **Umbral de viabilidad de los heterótrofos** (ρ, S → ∞, salía `nan`). Polinomio sin división:
   h_S = Y_STO (κ − cτ)·viaH (identidad verificada con SymPy); h_S > 0 ⇔ sin heterótrofos o S > S_MAX.
5. **Borde S = S_MAX a O muy bajo**, mal condicionado: con S_MAX = 20 mg/L avanzaba ~0,1 % cada 10 min. Se bajó a
   S_MAX = 5 mg/L ("la planta trata"; los estados de B6 tienen 2,2 y 0,26): la derivada escala con 1/(1−s)², unas
   10 veces menos. Una subcaja intratable pasó a resolverse en 3 s.
6. Medí que S decrece con O (s = κ/(k_STO τ) es suma y producto de factores positivos decrecientes en τ), así que
   {S ≤ S_MAX} es un intervalo de O y los argumentos de monotonía valen dentro de él.
7. **Revisión de la reducción:** comparé con ASM3 completo (sin anóxicos, i_N,SS = i_N,XS = 0). Los estados coinciden
   hasta 10⁻⁴ y la demanda de O coincide con la suma de procesos (1187,124). La diferencia de la sesión 5 (O = 3,80
   contra 3,16) era el O disuelto que sale con el efluente, D·O, que la reducción omitía. Con ese término,
   kLa = D[q + O/(O_sat − O)], y lo agregado es creciente e igual para q y q_H: la prueba vale para el modelo exacto.
8. Quise repartir el cómputo en GitHub Actions (20 trabajos × 4 núcleos); el sistema bloqueó agregar un archivo de
   flujo al repositorio sin autorización de Luis. Se hizo todo en los 2 núcleos de la sesión (~5 h de CPU).
9. Por debajo de O = 0,003 los heterótrofos no son viables para ninguna TRS ≤ 30 d: (μ_H − b_H)τ(0,003) = 0,0266 < 1/30.

### Cobertura y registros (`scripts/datos/fase9/`, script `scripts/fase9_correr_prueba.sh`)
- TRS 9,49–30 d, O 0,003–8: 1.767.435 celdas, 0 sin certificar.
- TRS 3–9,49 d: O 0,003–0,0216 (321 celdas); 0,0216–0,05779 (694.072); 0,0577903–0,0577907 (6.976, empalme);
  0,0578–0,155 (ver abajo); 0,155–8 (700.923). Todas: 0 sin certificar.
- Subcaja O 0,0577903–0,155 (TRS 3–9,49 d): 1.224.765 celdas, 0 sin certificar. **Total local: 4.394.492 celdas,
  todas certificadas.** Cubre O ∈ [0,003; 8] × TRS ∈ [3; 30] d con las cinco subcajas más la rama de TRS alta.
- **Repetición independiente en GitHub Actions** (Luis autorizó el flujo a las 18:43): corrida 46324933057,
  25 trabajos × 4 procesos = 100 subcajas con otra partición (también en S_S,in), 4.826.518 celdas, 100/100
  "DEMOSTRADO", 0 sin certificar; ~30 min de reloj. Registros en `scripts/datos/fase9/actions/`.
- **Estado de B8: demostrado** (prueba asistida rigurosa, verificada dos veces en máquinas distintas).
- Lo que sigue solo con evidencia numérica: B8 con la cinética variando (17 dimensiones), siembra + desnitrificación
  simultánea con siembra realista, y amonificación exacta con kLa fijo. Ahora que Actions está disponible, el
  siguiente paso natural es atacar esos con el mismo método.

## Sesión 9 (29 nov, 19:17–): terminar las dos pruebas computacionales que faltaban

Pedido de Luis: "hay que terminar el trabajo". Se atacan, con el método de B8 y GitHub Actions (autorizado), la
amonificación exacta con kLa fijo y la siembra + desnitrificación simultánea.

### B9: L2.4 con amonificación exacta, kLa fijo, cinética BSM1 — **demostrado**
- Modelo (`fase10_L24amon.py`): a O fijo, S* y N* salen de las tasas y queda F(r) = 0 (L2.1 exacto). Validado contra
  la EDO de 8 estados con kLa fijo y O en el efluente: q = kLa/D hasta 10⁻¹⁴.
- La condición A9 (unicidad a O fijo) vale hasta 1,75 × BSM1 (cociente 1,06); de ahí la caja s ∈ [0,25; 1,75].
- Primera versión lenta por cancelación en X_H = c/(m_Y − G): se cambió la variable de la raíz a u = c/X_H.
- **Atascos y arreglos (en orden):** (1) umbral de los heterótrofos con S* → S_in: se adoptó el mismo corte que en B8,
  S_S efluente ≤ 5 mg/L; (2) error mío: exigía h_S5 > 0 certificado y la frontera S* = 5 se refinaba sin fin;
  se corrigió (en celdas que cruzan la frontera se exigen los criterios); (3) umbral de los nitrificantes (viaA = 0):
  la cota analítica X_H ≤ X* da N_max y, en toda raíz con X_A ≥ 0, viaA ≥ K_NH m_A/N_max (prueba de "sin
  coexistencia" y recorte); (4) GitHub apagó tres runners por memoria: la lista de celdas fallidas crecía sin tope en
  esa región; se acotó.
- Unicidad de la raíz a O fijo sin A9: F es estrictamente creciente en u (`fase10_monotonia.py`, celda en (O, d, s, w));
  para u → 0, F < 0 por cota analítica.
- **Resultado:** `prueba-L24amon` 80/80 subcajas, 8.258.355 celdas; `prueba-L24amon-monotonia` 80/80, 277.910 celdas;
  0 sin certificar. Junto con `L13_unique` y `XH_mono` (Lean): a lo más una coexistencia, uno sin nitrificantes, sin
  histéresis (argumento en el encabezado de `fase10_prueba.py`).

### B10: L2.3 con siembra (desnitrificación simultánea), kLa fijo, cinética BSM1 — **demostrado**
- Modelo (`fase11_L23siembra.py`): BSM1 con decaimiento simple equivalente (b_H = 0,115), afluente tipo BSM1 × s
  con su propia siembra X_H,in = 28,17 s. Reducción validada contra la EDO a 10⁻¹³.
- **Atascos y arreglos (en orden):** (1) g ≈ 1 muy empinada con S como raíz: se cambió la variable de la raíz a NO,
  con S explícita de una cuadrática (discriminante recortado en 0) y una sola aparición de NO en y = 1 − K_NO/(K_NO+NO);
  (2) puntos falsos por el recorte de viaA: cota L = max(KmA/NH_sup, K_mA/N_MAX); (3) error mío: escribí una partición
  "centrada" inválida (omitía el término de variación de N*); la revertí antes de usarla; (4) la partición guiada por
  viaA partía O y TRS sin fin: se le puso un tope de ancho logarítmico; (5) cerca de N* ≈ 9 hay un **punto triple
  transcrítico** (X_A = NO = g_H = 0) donde los encierros no se cierran: las piezas que quedaban (OD bajo, TRS 11–30,
  κ 2–40) se corrieron con **N_MAX = 5**.
- **Por qué el corte N* ≤ 5 mg N/L:** el enunciado es sobre plantas que nitrifican; BSM1 exige NH₄⁺ efluente ≤ 4. Un
  estado con 5–10 mg N/L ya no cumple norma, y justo ahí (≈ 9) está el punto triple que impide cerrar la prueba. Lo
  certificado con N_MAX = 10 implica el enunciado con 5, así que el resultado final se enuncia con 5 en toda la caja.
- **Resultado:** 261 subcajas (19 locales + 242 en GitHub Actions, flujos `prueba-L23siembra` y refuerzos b–i),
  **10.702.267 celdas, 0 sin certificar**; `fase11_cobertura.py` verifica que la unión cubre O [0,003; 7,99] ×
  TRS [3, 30] × κ [2, 400] × s [0,25; 1,75]: **COBERTURA COMPLETA** (30 nov, 20:05 UTC). Las corridas a–d se
  cancelaron y se rehicieron más finas; e y f tenían una pieza (s 1,2–1,75) redundante con i, que también quedó cubierta.
- **Estado al cierre de la sesión 9:** B8, B9 y B10 demostrados con prueba asistida; A9 en Lean (19 teoremas).
  Queda abierta solo la versión con la cinética variando (C4, C6, C10: 17 dimensiones), declarada como trabajo futuro,
  y la validación experimental (`PROPUESTA-EXPERIMENTAL.md`). Listo para la revisión de Gemini.

## Sesión 10 (30 nov, 16:16–): cinética variable — medición de costo y versión con temperatura

Pedido de Luis: no mandar nada a Gemini hasta cerrar también B8–B10 con la cinética variando; tope 3 h para empezar.

### Medición del costo (subcaja de B8: O 0,5–1, TRS 9,5–15, S_S,in 20–60; 16.251 celdas, 38 s con cinética fija)
- μ_A ±10 %: 32.402 celdas (×2). μ_A ±30 %: 65.103 (×4); con menos partición en μ_A, 36.837.
- μ_A y b_A ±30 %, o μ_H ±30 % solo: no terminan en 10 min (> ×16).
- Conclusión: cada parámetro libre multiplica el cálculo por 4 o más; con los 13 de B8, ≥ 4¹³ ≈ 7·10⁷ veces B8.
  **No se puede por fuerza bruta**, con ningún reparto. Se le explicó a Luis; se descartaron Fourier (no hay nada
  periódico), CRNT (B6 muestra que la estructura sola no da unicidad) y se dejó la vía analítica como apuesta.

### Versión con temperatura (una sola dimensión: la cinética publicada a T ∈ [10, 20] °C)
- B8: `fase12_asm3_kin_prueba.py` (sin variables nuevas reproduce B8: 16.251 celdas en la subcaja de control).
  T entra como variable con jets; corrección de ASM3 con sus valores a 10 y 20 °C (interpolación exponencial) y
  O_sat(T) = 8 f(T)/f(20) (APHA). Costo: una franja de 1 °C ≈ ×3,4; 10–20 °C entero en una sola celda, > ×37.
  Se reparte en franjas de 1 °C: flujo `prueba-asm3-temp.yml`, 250 trabajos × 4 procesos = 1000 subcajas,
  corrida 46520473472 (lanzada 16:47).
- B9 y B10: probé meter T como bola (sin derivadas), que solo exigía cambiar los parámetros. Una franja de 0,25 °C
  costó más de ×80 en una subcaja de B9 (600.000 celdas y 49 % del volumen en 12 min, contra 14.739 celdas en 32 s):
  inviable. Hace falta T con jets, lo que obliga a rehacer el código de función implícita de fase10 y fase11.
  Con el factor de B8 (×35) sobre cálculos que ya tomaron horas (B9) y un día con refinamientos (B10), son días de
  Actions. Revertido; queda la decisión para Luis. Corrección de temperatura prevista para BSM1: la de BSM2 (valores
  a 15 y 10 °C) — **verificar la fuente** antes de usarla.
- Idea analítica para (G) (sin terminar): en un cero de g, N* = n y −N*' = n μ_A d τ_A(1 − τ_A)/(O m_A viaA), que no
  depende de K_NH; así K_NH sale de (G) y μ_A entra de forma monótona (μ_A/viaA decrece con μ_A). No basta para (Q),
  donde entran todos los parámetros.

### B9 con temperatura: código listo, costo mucho mayor que lo previsto (30 nov, 18:50)
- Luis aceptó una semana de cómputo con revisiones 3 veces al día. Se buscó la fuente de la corrección de temperatura
  de BSM1: el informe técnico de BSM2 dice que µ_H, b_H, µ_A, b_A, k_h y k_a son exponenciales desde 15 °C y las K
  constantes; los coeficientes no se pudieron leer (PDF ilegible). Se usan los valores a 10 °C que recuerdo de BSM2
  (3; 0,2; 0,3; 0,03; 2,5; 0,04) — **pendiente verificar** contra el informe original.
- `fase13_L24amon_temp.py` y `fase13_monotonia_temp.py`: T como variable con jets (raíz en el índice 4). Con T fijo
  reproducen B9 exacto (14.739 celdas en la subcaja de control; monotonía 5.721).
- Costo: monotonía ×111 para 10–20 °C (aceptable, es barata). La prueba principal: una franja de 1 °C ×32 y una de
  **0,25 °C ×27** en la subcaja de control. Causa: el encierro de la raíz t se hace sobre toda la celda y t se mueve
  con T, así que el encierro se ensancha y con él todas las derivadas (critH pasa de 200 ± 31 a ± 460).
  Partir más en T no ayuda (peso de T ×20: peor). Hay que encerrar la raíz con forma centrada también en T (o con
  Krawczyk) antes de lanzar; B10 usa la misma técnica y tendrá el mismo problema. Decisión para Luis.

### Fase inicial de B9 y B10 con temperatura (30 nov, 17:55–18:45) — lista, sin lanzar
- **Encierro contraído de la raíz (B9):** con el encierro de t sobre toda la celda (bracket) como cota a priori, se
  aplica la forma de valor medio t(celda) ⊂ t(c) + Σ ∇t(celda × t_b)·[−r_i, r_i], ∇t = −F_x/F_t, intersecando e
  iterando (`contract` en `fase13_L24amon_temp.py`). Riguroso: si t_b encierra las raíces y F_t > 0 en celda × t_b,
  el teorema del valor medio da el encierro. Subcaja de control: con T fijo, 1.946 celdas en 16 s (antes 14.739 en
  32 s); franja 14–15 °C: 30.699 celdas, 257 s; 13–15 °C: 516 s (lineal); 10–11 °C: 407 s.
- **B10** (`fase14_L23siembra_temp.py`, T con jets; su encierro de NO ya era centrado): control con T fijo 3.062
  celdas (3.144 antes; la diferencia es el descarte nuevo κ(O_sat − O) < O); 14–15 °C: 109 s (×3,4); 10–11 °C: 180 s.
- Corredor genérico `.github/workflows/tareas-lodos.yml` (4 comandos por trabajo, uno por núcleo) y
  `consolidar_temp.py` (bajar, estado, refuerzo automático partiendo en 4, cobertura). Probados en local.
- Listas en `scripts/tareas/`: B9 1.600 tareas (subcajas partidas en TRS según su tiempo viejo × 13), monotonía 80,
  B10 2.060 (121 cajas disjuntas de B10 + capa O 7,99–8,97, partidas en κ según tiempo × 6, N* ≤ 5). Cobertura de
  las listas comprobada: B9 O [0,003; 9] × TRS [3, 30] × s [0,25; 1,75] × T [10, 20]; B10 O [0,003; 8,97] ×
  TRS × κ [2, 400] × s × T, 0 celdas sin cubrir. Estimado: ~650 trabajo-h (B9) + ~540 (B10), ≈ 2 días con 31 a la vez.
- Se lanzaron por error antes de terminar la fase inicial y se cancelaron en cola (Luis pidió no lanzar nada aún).

### 1 dic: máquina propia en Oracle y estado de B8 con temperatura
- Luis pidió una máquina propia: `claude-calculo` (VM.Standard.A1.Flex, 2 OCPU, 12 GB, Oracle Linux 9.8 aarch64,
  sa-bogota-1, subred `datalab-subnet` de `datalab-vcn`, disco de 50 GB; Always Free junto con `datalab-robot`:
  4 OCPU / 24 GB / 100 GB en total). Se maneja con Run Command: dynamic group `claude-calculo-dg` (solo esa
  instancia) y policy `claude-calculo-runcommand`. El agente no tomó comandos hasta reiniciar la máquina (el grupo y la
  policy se crearon después de lanzarla). Corre como `ocarun`, sin sudo; entorno en /var/lib/ocarun (micromamba,
  Python 3.12, git, numpy, scipy, python-flint 0.9.0) y el repo clonado. Cada núcleo es ~2,2 veces más lento que uno
  de GitHub (subcaja de control de B9: 36 s contra 16 s).
- B8 con temperatura (corrida 46520473472): 157 trabajos completos, 81 cortados por el límite de 5 h 50 min, 12 en
  curso. Certificadas **662 de 1000 subcajas**, todas sin celdas pendientes (registros en `scripts/datos/fase12/`).
  Faltan 338, casi todas de OD bajo (O < 0,6) y TRS corto: hay que partirlas más fino.

### 1 dic, 11:30–12:45: por qué B8 con temperatura es tan cara con OD bajo (diagnóstico, sin solución aún)
- Barrido de las 306 subcajas pendientes con O < 0,6 (30 s cada una): ninguna cierra; son pesadas de verdad (el
  supuesto de que los trabajos cortados en Actions tenían piezas ya terminadas sin subir no aplica: no se subieron, pero
  tampoco cierran rápido).
- Subcaja de prueba O 0,003–0,058, TRS 4,5–6,5, S_S,in 20–40, T = 18 °C fijo: 53.273 celdas en 267 s. Sobre 150 hojas
  ya certificadas a T fijo, al darles ancho en T: 0,01 °C → 139 siguen certificadas; 0,1 °C → 93; 0,25 °C → 7; 1 °C → 0.
  Siempre falla la condición (H) (q_H creciente, critH > 0).
- Causa: la cota del gradiente sobre la celda se infla. Con 0,25 °C el término de T vale ±1.270 cuando la variación
  real de critH es ~100 por 0,25 °C (sobreestimación ×25), y los demás términos crecen ×1,4. Con OD bajo los
  heterótrofos están cerca del lavado (viaH chico) y las bolas pierden mucho por cancelación. Probar critH > 0 vía
  N_H > 0 y N_H' > 0 por separado tampoco sirve (N_H' ∈ 770 ± 1.240).
- Partir T en franjas de 0,01–0,1 °C costaría ×30–100 por grado: inviable. Ideas para seguir: (1) reescalar el tiempo
  —todas las tasas heterótrofas de ASM3 bajan a la mitad de 20 a 10 °C salvo k_H—, de modo que (H) a T equivale a (H)
  a 20 °C con TRS·λ(T), k_H × [1; 4/3] y O_sat(T): quita T pero agrega dos parámetros; (2) una reformulación sin
  cancelación cerca del lavado (como h_S en B8); (3) formas de Taylor de orden 2 para el gradiente.
- Mientras tanto Oracle sigue con las 32 subcajas de O ≥ 0,6.
- Prueba (2): ρ = K_STO(b_H τ + d)/((μ_H − b_H)τ − d) en vez de K_STO g/(1 − g). Idéntica en matemática; con bolas
  mejora algo: subcaja de control 15.060 celdas (antes 16.251) y con 19–20 °C 42.609 (antes 55.103, −23 %); en las
  hojas de OD bajo, con 0,1 °C pasan 120/150 (antes 93). Se deja en `fase12`. No alcanza: lo que falta es una forma de
  orden 2 (hessianas) para que el gradiente no se infle; queda como siguiente paso.

### 1 dic, 12:18–: sesión 2 de 3 h — partición guiada
- Esquema acordado con Luis: GitHub con 8 máquinas como máximo (una corrida a la vez, `max-parallel: 8`), Oracle con
  su máquina, y yo en sesiones de 3 h. B9 con temperatura lanzado (`b9t_A.txt`, corrida 46700262759).
- **Partición guiada** (`fase12`): cuando una celda falla en (H) o (Q), se parte el eje que más aporta al ancho del
  encierro (|∂crit/∂x_i|·r_i) en vez del eje más ancho. No toca el rigor (solo el orden de partición). Resultados:
  subcaja de control a T fijo 1.457 celdas en 6 s (antes 15.060 en 62 s); con 19–20 °C 8.142 celdas en 51 s (antes
  42.609 en 266 s). **La subcaja difícil O 0,003–0,058, TRS 4,5–6,5, S_S,in 20–40, 18–19 °C —que no cerró en 5 h 50 min
  en Actions— cierra en 572 s** (127.211 celdas). Con esto las 305 subcajas de OD bajo pasan a ser factibles.
- En B9 (`fase13`) no ayuda (casi todas las fallas son del encierro de la raíz, sin pista): se dejó como estaba. En B10
  (`fase14`) ayuda poco (−6 % de celdas) y se dejó activada.
- Oracle reiniciado con el código nuevo: `cadena.sh` corre `b8t_oracle.txt` (O ≥ 0,6) y luego `b8t_bajo_inv.txt`
  (OD bajo, de abajo hacia arriba); yo corro `b8t_bajo.txt` de arriba hacia abajo en mis sesiones. Los trozos de O ≥ 0,6
  con el código viejo llevaban 2 h sin cerrar.

### 2 dic, 00:00 (revisión)
- B8 con temperatura: OD bajo en GitHub 72/292 (2 máquinas, ~8 por hora); Oracle 51/128 trozos de O ≥ 0,6. Todo lo
  terminado, sin celdas pendientes.
- **B9 con temperatura es más pesado de lo previsto:** 117/1016 tareas de la tanda A en 11,5 h (media 31 min), y 7
  trabajos cortados a los 355 min: 23 tareas sin terminar, todas con O 0,06–0,3 y T 10–11 °C (el lado frío y OD bajo).
  Igual que en B8, la zona de OD bajo necesita mejor algoritmo (en B9 las fallas vienen del encierro de la raíz) o
  partirse mucho más fino. Al ritmo actual, B9 completo tomaría ~1 semana con 8 máquinas.

### 2 dic, 06:23–09:20: sesión 3 de 3 h — B9 con temperatura en OD bajo
- **Encierro de la raíz con forma de valor medio** (`Fcen` en `fase13`): para encerrar t en la celda, F(x, t) a t fijo se
  acota con F(c, t) + Σ ∂F/∂x_i(celda, t)·[−r_i, r_i], intersecado con la evaluación directa (antes solo la directa).
  Más la partición guiada (ahora sí sirve, porque las fallas pasan a ser de (H), (GA) y (Q)). Resultados: control
  14–15 °C 3.859 celdas en 178 s (antes 30.699 en 257 s); caja O 1,5–9, TRS 18–30, s 0,25–0,5, 19–20 °C: 62 % del
  volumen en 276 s contra 1,5 % en 416 s con el código viejo; caja O 0,06–0,3, TRS 16,6–18, s 0,25–0,5, 10–11 °C (cortada
  en Actions con 20 % en 5,6 h): 14 % en 5 min y 23 % en 42 min. Subido para la cola de b9t_A.
- **La capa difícil que queda**: O 0,06–0,3, TRS 8,8–11, s 1,2–1,75, 10–11 °C (en Actions: 0,97 % en 5,8 h). A T fijo
  cierra (4.656 celdas). La condición (Q) es positiva en todo el rango (sondeo en 40 hojas × 21 temperaturas, mínimo
  > 0) pero cambia órdenes de magnitud cerca de 10 °C: es la capa donde los nitrificantes apenas sobreviven (N* muy
  alto). Con el enunciado acotado a **N* ≤ 5 mg N/L** (como B10; variable NMAX en `fase13`) esa caja avanza al 83 % en
  7,5 min. Decisión para Luis: acotar B9 con temperatura a N* ≤ 5 o dejar esa capa como límite.

### 2 dic, 09:51–12:51: sesión 4 de 3 h — la capa del umbral de los nitrificantes en B9 con temperatura
- Diagnóstico: en la caja O 0,06–0,3, TRS 8,8–11, s 1,2–1,75, 10–11 °C (cortada en Actions con 0,97 % en 5,8 h) las
  celdas que no cierran están en O ≈ 0,3, TRS ≈ 9–11, sobre la superficie viaA = 0 (frontera de supervivencia de los
  nitrificantes). Allí N* = K_NH m_A/viaA va de ~5 a >100 mg/L en un pedazo minúsculo de T y O. Sondeo: (Q) positiva
  con margen (mín. 4,8·10⁴ en 300 puntos), así que es un problema de encierros, no de la matemática.
- (Q) por partes en `fase13`: N_q = a_H X_H + a_A X_A + O ⇒ crit_Q = crit_QH + a_A(O_sat − O)X_A' + a_A X_A. Correcto
  pero no bastó con la coordenada T. Pista de partición también en fallas de raíz con nitrificantes.
- **`fase13v_umbral.py`**: coordenada v = viaA en lugar de T. µ_A y b_A tienen el mismo factor de temperatura en BSM2, así
  que viaA = f(T)K(O) − d y T = 15 + 5 ln((v + d)/K)/ln(5/3) en forma cerrada. La dirección o es ∂/∂O a T fijo
  (δv = (v + d)K'/K; comprobado T.o ≈ 1,8·10⁻¹³ en un punto). Con v en escala log, N* varía a lo más un factor acotado
  por celda. Identidad X_A'·den = N_libre' + (−N*') − X_A den' con −N*' = K_NH m_A f µ_A K_OA/((K_OA+O)² v²) explícito.
  **Clave**: usar viaA = v exacta en vez de recalcularla como µ_A(T)g_A − m_A (cancelación que inflaba ×20). En una
  celda de prueba: X_A de ±93 a ±7; crit_Q total 6·10⁴ ± 5,5·10³ (certificado).
- Unión: `fase13` con VDELEG=v1 omite la coexistencia en celdas con viaA ≤ v1 (la cubre fase13v_umbral para viaA ∈
  [v0, v1]). **La caja difícil con VDELEG=0,02 cierra en 546 s** (10.747 celdas). Con VDELEG=0,005 no (la zona
  0,005–0,02 también es difícil en T).
- Pendiente: la corrida de la capa (v ∈ [10⁻⁶; 0,02], misma caja) avanza pero no terminó en la sesión (esquina
  O 0,28–0,3, s 1,5–1,75: ~11 % del volumen en 16 min; el % subestima porque el DFS empieza por v alto, lo difícil).
  Siguiente sesión: medir el tiempo real de la capa, partir v en tramos y, si da, lanzar las cajas difíciles de B9 como
  pares (fase13 con VDELEG + fase13v_umbral) en GitHub.
- **Primeros cierres de la capa** (esquina O 0,28–0,3, TRS 8,8–11, s 1,5–1,75, 10–11 °C): v ∈ [10⁻⁶; 0,005] en 682 s;
  v ∈ [0,005; 0,02] cerrada; v ∈ [10⁻⁶; 0,02] entera también cerrada. Registros en `scripts/datos/fase13v/` (junto con
  el de fase13 con VDELEG=0,02 sobre toda la caja difícil). Falta la capa en el resto de esa caja (O 0,06–0,28 y s 1,2–1,5)
  y en las demás cajas difíciles: se reparte en la próxima sesión.

### 2 dic, 22:30–00:30: sesión 5 — tramo alto de la capa y B10 en frío
- Con permiso de Luis se canceló la cola de `b9t_umbral` y se lanzó `b9t_umbral3.txt` (234 trabajos, 3 máquinas): los
  tramos v 0,005–0,02 van partidos en 8 (v×4, O 0,06–0,2 / 0,2–0,3). Ya certificados en la corrida cancelada: 9
  tareas (todas las VDELEG y los tramos bajos que terminaron).
- El tramo alto es lento por margen chico, no por un problema: en O 0,27–0,3, TRS 10,6–12, s 0,7–0,8, v 0,017–0,02,
  10–11 °C, crit_Q ≈ 3.100 (mín. en 181 puntos), con crit_QH ≈ 160 y X_A ≈ 45; las celdas cierran a profundidad ~19–21.
  Los trozos más pesados de la partición en 8 avanzan ~1 % del volumen por minuto: caben en el límite de 6 h.
- B10 con temperatura a 10–11 °C (antes de lanzarlo): la caja del punto triple (O 0,06–0,3, TRS 18–30, κ 26,5–27,1,
  s 1,45–1,75) cierra en 383 s; O 1,5–7,99, TRS 18–30, κ 10–40: 50 % en 9 min; O 0,3–1,5, TRS 11–18, κ 40–120: 17 % en
  9 min. No aparece una zona trabada como la de B9. (`fase14` ahora acepta PROG.)

### 3–7 dic: cierre de B8 y B10 con temperatura, y la versión rápida de B9
Esquema de cómputo: GitHub Actions (tope acordado con Luis: 16 máquinas desde el 3 dic), Oracle `claude-calculo`
(2 núcleos, Always Free) y sesiones de Claude (2 núcleos). Revisiones programadas cada ~8 h. Horas de Ecuador.
- **B8 con temperatura COMPLETO (5 dic):** OD bajo 292/292 (GitHub + Oracle, con refuerzo `b8t_ref` 24/24) y
  O ≥ 0,6 128/128 (Oracle). Resúmenes de Oracle en `scripts/datos/fase12/oracle/`.
- **B10 con temperatura COMPLETO (6 dic):** dos cajas de b10t_2 (O 0,06–0,3, TRS 18–30, κ 30–35, s 1,45–1,75,
  19–20 °C) se estancaban en ~54 % durante >10 h: con carga alta NO es el residuo pequeño de términos grandes y
  cerca de NO = 0 las celdas solo cierran diminutas. Nuevo `fase14n_capa.py`: NO como coordenada y κ despejado
  (κ es lineal en Ψ), sin raíz; derivadas a κ fijo con δNO = −κ_O/κ_NO. Validado (κ reconstruido exacto, D G y
  D h_XA = diferencias finitas, sabotaje del criterio G falla, coincide con fase14 en cajas ya demostradas; guardas
  de NaN). Segundo ajuste: O_sat(T) por monotonía (rango exacto) y descarte de κ sin dividir (Num − κ1·den),
  porque cerca de O ≈ O_sat la resta O_sat − O se encerraba con un ancho que incluía 0. ~50× más rápido que fase14:
  b10n_0/1/2 = 2060/2060 DEMOSTRADO (1320 local, 740 Oracle). Resúmenes en `scripts/datos/fase14/oracle/`.
- **B9: tanda A cancelada (5 dic, con permiso de Luis):** ~60 % de sus tareas a 10–14 °C se cortaban a las 6 h; lo
  pendiente pasó a formato capa (VDELEG = 0,02 + 5 tramos de fase13v), `b9t_umbralA`. Lección: editar una lista no
  cambia una corrida ya lanzada (usa el commit del lanzamiento).
- **Errores encontrados:** (i) 252 líneas de `b9t_umbral3` (y derivadas) tenían O0 > O1: nunca certificaban (la
  partición usa log(b/a) < 0); corregido en todas las listas. (ii) Fallo de bracket en fase13v donde K(O) cruza 0:
  descarte exacto K(O) < (v + d)/f(T1).
- **Versión rápida de B9 (6–7 dic), sin tocar lo que se certifica:** (a) arranque estimado del encierro de t en
  bracket (ancho de Fcen en t0 / |F_t|): el 84 % del tiempo se iba ahí; 2–6×. (b) memo exacto de params(T). (c) en
  fase13, (GA) y (Q) por partes con la identidad X_A'·den = N_libre' − N*' − X_A·den' (como en fase13v). (d) **el
  peso de partición TW = 20 de fase13 se había copiado a fase13v, donde el eje 3 es v (no T): partía v sin fin;
  con TW = 1 los tramos de la capa van 10–200× más rápido.** (e) con VDELEG, las celdas que cruzan viaA = VDELEG
  solo certifican los puntos con viaA ≥ VDELEG (recorte de viaA en N* y en la identidad); los demás los certifica la
  capa. Cada cambio se validó con un sabotaje del criterio nuevo (debe fallar) y con tareas ya demostradas (siguen
  DEMOSTRADO). En B9 no ha aparecido ninguna celda sin certificar.
- Con permiso de Luis se relanzó lo pendiente varias veces con cada versión; la última, `b9t_fin6.txt` (1815
  tareas, 4 corridas de 4 máquinas, 7 dic 16:40), avanza a ~200 trabajos por hora.
- `scripts/verificar_b9t.py`: verificación de cobertura de B9 desde los registros DEMOSTRADO (monotonía, principal,
  y por cada caja con VDELEG la capa v ∈ [10⁻⁶, δ]); termina en "COBERTURA COMPLETA" cuando no falta nada.
- **B9 con temperatura COMPLETO (7 dic, 19:20):** el verificador encontró a las 18:40 los últimos huecos (27 cajas
  principales de b9t_A/B que nunca pasaron a formato capa, 11 capas incompletas y 1 tarea cortada): `b9t_huecos.txt`
  (GitHub, 47 trabajos) y su versión invertida en Oracle. Con eso `verificar_b9t.py` da monotonía 80/80, principal
  1674 cajas (rejilla de 6720 celdas cubierta) y capa 961/961 cajas con VDELEG: **COBERTURA COMPLETA**, 0 celdas
  sin certificar en todo B9-T. Salida guardada en `scripts/datos/temp/verificar_b9t_salida.txt`.
- **Coeficientes de temperatura contra la fuente (7 dic):** los de BSM1/BSM2 (valores a 10 °C: μ_H 3, b_H 0,2,
  μ_A 0,3, b_A 0,03, k_h 2,5, k_a 0,04; exponencial desde 15 °C) coinciden con las ec. 2–13 del informe técnico
  n.º 3 de BSM2; los de ASM3 (10 y 20 °C) con Gujer et al. (1999) y la implementación de Lund (LTH-IEA-7258).
  Diferencia anotada para Gemini: O_sat(T) usa el polinomio de APHA 4500-O, no la ec. 70–71 de BSM2 (< 0,9 % entre
  10 y 20 °C). La corrección de kLa de BSM2 (1,024^(T−15)) no cambia la afirmación: kLa/κ es el parámetro fijo.
- Documentación: filas B8-T, B9-T y B10-T en REVIEW.md (sección 4B y punto 10 de la sección 5) y en el README de
  la carpeta; prompt de Gemini actualizado en el Proyecto.
- **Verificador de cobertura para B8-T y B10-T (7 dic, 20:00–20:30):** Luis preguntó si Gemini sabía que B8-T y
  B10-T no tenían un verificador como el de B9-T; se escribió `scripts/verificar_b8t_b10t.py` (rejillas, igual que
  `verificar_b9t.py`). B10-T salió completo a la primera (por tramos de 1 °C con O ≤ 400·O_sat(T)/401). B8-T **no**:
  (i) `datos/fase12/oracle/resumen.txt` había perdido las entradas 52–58 y repetía otras (error al copiar los
  resúmenes); los 7 registros seguían en Oracle, todos DEMOSTRADO, y se rehízo el resumen (128 entradas únicas).
  (ii) **Un hueco real:** el refuerzo `b8t_ref` partió la caja O ∈ [0,0577903; 0,15491933] con el borde redondeado a
  0,154919, así que la rebanada O ∈ [0,154919; 0,15491933] × TRS 6,5–9,4868 × S_S,in 160–300 × T 17–20 °C quedó sin
  certificar. Se corrió `tareas/b8t_rebanada.txt` (O ∈ [0,154918; 0,1549195], 3 tareas): DEMOSTRADO. Con eso
  `verificar_b8t_b10t.py` da COBERTURA COMPLETA para B8-T y B10-T. Lección: el conteo "N/N tareas" no basta; hace
  falta verificar la cobertura con los bordes exactos. Ambos verificadores quedan en `reproducir.sh`.
- **Revisión de Gemini (7 dic, recibida 20:50):** tres rondas; `reproducir.sh` TODO OK en los scripts (Lean no lo
  pudo compilar por falta de disco; Claude lo compiló desde cero a las 19:46). Veredicto: 29 correctas, 1 dudosa
  (B6), 0 incorrectas; sabotajes en B8, B9, B10 y B8-T fallan como deben. B6: el chequeo de signos no entraba en la
  decisión; corregido con Krawczyk reducido en las coordenadas nulas (ver `REVISION-GEMINI.md`, sección 5). Se
  agregaron al README las advertencias de planta (alcalinidad, sedimentador real, FA/FNA) y se verificaron sus 10
  referencias (3 correcciones de año/revista/DOI). Siguiente paso: Zenodo.
- **Paper (7 dic, 21:25–22:55):** `paper/` con la versión en inglés (`main.tex`, 31 págs.) y en español (`main_es.tex`,
  32 págs.), fechadas el 7 de diciembre de 2026. Autor único: Ing. Luis Campozano, MBA; Claude y Gemini en la sección
  de Contribuciones (pedido de Luis, como en el paper de CSTR). Incluye todo: modelos, A1–A9, B1–B10, B8-T–B10-T,
  C1–C11, métodos, cobertura, lectura de planta, propuesta experimental, revisión externa, errores y lecciones,
  apéndices de parámetros, teoremas y cómputo; referencias con DOI verificados. `reproducir.sh` corrido de nuevo desde
  cero después del arreglo de B6 y del verificador nuevo: TODO OK (22 comprobaciones). `paper/zenodo.json` listo;
  falta publicar en Zenodo cuando Luis lo apruebe.
