# Varios estados estacionarios en lodos activados (ASM1 y ASM3)

**Pregunta:** ¿qué partes de los modelos de la IWA (ASM1, ASM3) en un tanque con sedimentador, recirculación y
purga pueden tener más de un estado estacionario, y en qué rangos de TRH, edad de lodo (TRS), carga y oxígeno?

**Estado:** completo (28 nov–7 dic 2026), con revisión externa de Gemini (29 correctas, 1 dudosa corregida, 0 incorrectas).
Diario: [`journal/2026-11-28-lodos-activados.md`](../../journal/2026-11-28-lodos-activados.md).

**Paper (7 dic 2026):** [`paper/`](paper/) — inglés (`Campozano_2026_activated_sludge_multistationarity_EN.pdf`) y español (`Campozano_2026_lodos_activados_multiestacionariedad_ES.pdf`); fuentes LaTeX en `paper/main.tex` y `paper/main_es.tex`. Revisión externa: [`REVISION-GEMINI.md`](REVISION-GEMINI.md).

## Resumen (para leer primero)
1. **Clasificación completa del núcleo heterótrofo** (ASM1 con muerte–regeneración e hidrólisis; también ASM3):
   si el S_S del afluente alcanza para sostener la biomasa (μ(S_in) > b + 1/TRS) hay **un solo** estado; si no,
   hay **0 o 2** más el lavado (biestabilidad: hace falta inóculo). Nunca más de dos. *Lean.*
2. **Con siembra** (X_H,in > 0, como en el agua residual real) y S_S suficiente, **un solo estado**, incluso con
   nitrificantes, nitrógeno y oxígeno como variable (kLa fijo), y **sin histéresis de nitrificación**. *Lean.*
3. **Sí hay multiplicidad con desnitrificación simultánea** en un tanque (L2.3): dos o tres coexistencias, con
   biestabilidad real, **demostrada con aritmética de intervalos**. Pero solo con parámetros implausibles, y en
   las simulaciones desaparece con ~1 mg/L de heterótrofos en el afluente (y con siembra no apareció en ninguna
   búsqueda).
4. **Planta BSM1 completa y ASM3 completo con afluente típico:** siempre un solo estado (cientos de combinaciones).
5. **ASM3 con nitrificantes y kLa fijo:** la unicidad es **falsa**: en ASM3 completo hay tres equilibrios, uno
   que nitrifica y otro sin nitrificantes con OD ≈ 0,02 mg/L (ambos estables) más uno inestable, **demostrado con
   aritmética de intervalos**. Pero exige afluente casi todo particulado y lodo absurdo (X_S ≈ 21 g/L). Con sólidos
   ≤ 8 g/L no apareció en muestreo ni en búsqueda adversarial, y 10 mg/L de heterótrofos en el afluente lo eliminan.
   **Con la cinética ASM3 publicada y operación realista** (TRS 3–30 d, S_S,in 20–300, X_S,in 20–500 mg DQO/L,
   N/DQO 0,06–0,2, cualquier TRH y cualquier aire), **demostrado por computadora con aritmética rigurosa:** a lo más
   un estado que nitrifica y sin histéresis de nitrificación, entre los estados en que la planta trata
   (S_S efluente ≤ 5 mg/L). Se certificaron 4,4 millones de celdas sin ninguna fallida, y una repetición
   independiente en GitHub Actions (100 subcajas, 4,8 millones de celdas) dio lo mismo.
6. **Siembra + desnitrificación simultánea:** la siembra sola no basta en general: con X_H,in = 0,05 mg/L el caso
   de tres coexistencias de L2.3 sigue biestable (*intervalos*); desaparece desde ≈ 0,07 mg/L. **Con la cinética
   BSM1 y un afluente tipo BSM1** (que trae su propia siembra, X_H,in ≈ 10 % de la DQO) a 0,25–1,75 veces su
   intensidad, TRS 3–30 d, todo TRH y kLa·TRH 2–400: a lo más una coexistencia con NH₄⁺ efluente ≤ 5 mg N/L, un
   solo estado sin nitrificantes y sin histéresis de nitrificación (*prueba asistida por computadora*).
7. **Amonificación exacta** (X_ND → S_ND → S_NH) con OD fijo: coexistencia única bajo una condición explícita que
   se cumple con BSM1 y ASM1 para toda TRS de 3 a 100 d (*Lean*). **Con kLa fijo** (L2.4 completo), cinética BSM1
   y afluente con la composición de BSM1 a 0,25–1,75 veces su intensidad, TRS 3–30 d, todo TRH y todo aire:
   a lo más un estado que nitrifica y sin histéresis de nitrificación (S_S efluente ≤ 5 mg/L). *Prueba asistida
   por computadora* (8,5 millones de celdas).
8. **Con temperatura (10–20 °C):** B8, B9 y B10 siguen valiendo con la cinética corregida por temperatura (ASM3
   entre sus valores a 10 y 20 °C; BSM2 desde 15 °C) y O_sat(T), con T como variable más de la prueba asistida.
9. **Lectura de planta:** si una planta "no recupera" la nitrificación, en ASM1 no es otro equilibrio: es rebrote
   lento o algo fuera del modelo (amonio libre, ácido nitroso, flóculo, tóxicos). Ver "Lectura de planta".

## Convenciones
Sedimentador ideal: solubles salen con `D = 1/TRH`, particulados con `d = 1/TRS`. Unidades: mg DQO/L,
mg N/L, días. Parámetros: ASM1 por defecto (Henze et al. 1987, 20 °C) en las fases 1–2; BSM1 (15 °C)
en la fase 3.

## Resultados

| Lema | Enunciado | Tipo de prueba | Archivo |
|---|---|---|---|
| L1.1 / L1.4 | Monod (heterótrofos o nitrificantes con OD fijo): a lo más un equilibrio con biomasa; existe sii `μ(S_in) > b + 1/TRS` | SymPy + Lean (`eq_of_rate`, `lt_of_rate` en `L21.lean`) | `scripts/fase1_L11_L12_L14.py` |
| L1.2 | Haldane: diagrama operativo exacto en (TRS, S_in); biestable sii `S_in > S₂` (control positivo) | SymPy + testigo en Lean (`haldane_two_equilibria`) | `scripts/fase1_L11_L12_L14.py`, `lean/Sludge/L12Haldane.lean` |
| **L1.3 a** | Heterótrofos + muerte–regeneración + hidrólisis ASM1, OD fijo: si `μ(S_in) > b + 1/TRS`, **un solo** equilibrio con biomasa | **Lean** | `lean/Sludge/L13Unique.lean` |
| **L1.3 b** | Si `μ(S_in) < b + 1/TRS` (afluente casi sin S_S), hay **0 o 2** equilibrios con biomasa más el lavado estable: biestabilidad. Testigo exacto con parámetros ASM1 por defecto, TRS = 10 d | **Lean** (testigo) + Lean (a lo más 2, L1.3 d) + **estabilidad exacta** en racionales (Routh–Hurwitz: X ≈ 1298 estable, X ≈ 5,7 silla) | `lean/Sludge/L13Witness.lean`, `scripts/fase1_L13*.py` |
| **L1.3 d** | Para cualquier parámetro: **nunca más de dos** equilibrios con biomasa. Con (a) y (b): clasificación completa (1 si el S_S del afluente alcanza; 0 o 2 si no) | **Lean** (`L13_at_most_two`) | `lean/Sludge/L13AtMostTwo.lean` |
| **L1.3 e** | **Con siembra** (X_H,in > 0) y `μ(S_in) ≥ b + 1/TRS`: a lo más **un** equilibrio (y no hay lavado). Es el caso normal de planta | **Lean** (`L13_seed_unique`) | `lean/Sludge/L13Seed.lean` |
| L1.3 c | Con la misma TRS, cambiar el TRH solo escala la biomasa: biyección entre equilibrios | **Lean** | `lean/Sludge/L13Scaling.lean` |
| **L2.1** | OD fijo, ASM1 aerobio con heterótrofos, nitrificantes, muerte–regeneración, hidrólisis y balance de N (amonificación instantánea): si `μ_H(S_in) > b_H + 1/TRS`, la coexistencia es **única** | **Lean** | `lean/Sludge/L21.lean` |
| **L2.1 s** | **L2.1 con siembra**: OD fijo, heterótrofos + nitrificantes + N + muerte–regeneración + hidrólisis, X_H,in > 0 y `μ_H(S_in) ≥ b_H + 1/TRS`: coexistencia **única** | **Lean** (`L21_seed_unique`) | `lean/Sludge/L21Seed.lean` |
| **L2.2 a** | kLa fijo, heterótrofos + nitrificantes (aerobio, decaimiento simple): si `γ ≥ 0`, a lo más **una** coexistencia | **Lean** | `lean/Sludge/L22.lean` |
| **L2.2 b** | Con `γ ≥ 0` **no hay histéresis de nitrificación**: si existe el estado que nitrifica, el que no nitrifica es invadible | **Lean** | `lean/Sludge/L22.lean` |
| **L2.4** | kLa fijo + muerte–regeneración + hidrólisis + nitrificantes + N (amonificación instantánea): si `Γ ≥ 0`, coexistencia **única**. `Γ > 0` para toda TRS con rendimientos BSM1 y ASM1 | **Lean** (`L24_unique`); reducción validada contra simulación | `lean/Sludge/L24.lean`, `scripts/fase2_L24_*.py` |
| **L2.4 s** | **El caso más realista: kLa fijo + muerte–regeneración + hidrólisis + nitrificantes + N + siembra** (X_H,in > 0): con `Γ ≥ 0` y S < S_in, coexistencia **única** | **Lean** (`L24_seed_unique`) | `lean/Sludge/L24Seed.lean` |
| **L2.4 sb** | Mismo modelo con siembra: **no hay histéresis de nitrificación** (si existe la coexistencia, el estado sin nitrificantes es invadible) | **Lean** (`L24_seed_no_nitrification_hysteresis`) | `lean/Sludge/L24SeedB.lean` |
| **L2.4 b** | Mismo modelo: con `Γ ≥ 0` **no hay histéresis de nitrificación** (si existe la coexistencia, el estado sin nitrificantes es invadible) | **Lean** (`L24_no_nitrification_hysteresis`) | `lean/Sludge/L24B.lean` |
| L2.2 c | Cinética ASM1 por defecto: dos coexistencias imposibles también con `iXB = 0,2` (`γ < 0`) | Z3 (unsat, sin certificado) | `scripts/fase2_L22_z3.py` |
| **L2.3** | kLa fijo con desnitrificación simultánea (un tanque): **la unicidad es falsa en general**. (i) Dos coexistencias + estado sin heterótrofos estable; (ii) **tres coexistencias, dos estables** (biestabilidad entre dos estados con heterótrofos y nitrificantes), aun con el estado sin heterótrofos invadible. Ocurre solo con heterótrofos casi al límite de viabilidad, η_g bajo y kLa muy bajo; en ASM1 completo y en el modelo reducido, 1 mg/L de X_BH en el afluente la elimina | reducción exacta Ψ/G (SymPy) + búsqueda adversarial + **prueba con aritmética de intervalos** (Krawczyk: dos coexistencias; Routh–Hurwitz: una estable, una silla, y el estado sin heterótrofos estable) | `scripts/fase2_L23_psi*.py`, `fase2_L23_caso.py`, `fase2_L23_verifica.py`, `fase2_L23_krawczyk.py`, `fase3_L23_asm1.py` |
| **L2.1 N exacto** | L2.1 **sin amonificación instantánea** (X_ND → S_ND → S_NH), OD fijo: si `a·Q' > (1 − f_P) b_A [k_a (S_ND,in + X_ND,in) + e b_H/4 + k_a e b_A X̄_A]`, la coexistencia es **única**. La condición no depende del TRH y vale con BSM1 y ASM1 para TRS 3–100 d (95 % de una caja ×e^{±0,5}). Fuera de ella: 17.791 casos y búsqueda adversarial sin multiplicidad | **Lean** (`L21_amon_unique`) + numérico | `lean/Sludge/L21Amon.lean`, `scripts/fase7_L21_amon_cond.py`, `scripts/fase2_L21_*.py` |
| **ASM3 a** | ASM3, heterótrofos con almacenamiento, OD fijo: si algún equilibrio tiene `S < S_in`, el equilibrio con biomasa es **único** | **Lean** (`asm3_unique`) | `lean/Sludge/ASM3.lean` |
| **ASM3 c** | ASM3: nunca más de dos equilibrios con biomasa (cualquier parámetro). Con (a) y (b): misma clasificación que ASM1 | **Lean** (`asm3_at_most_two`) | `lean/Sludge/ASM3AtMostTwo.lean` |
| **ASM3 s** | **ASM3 con siembra** (X_H,in > 0), OD fijo: si los equilibrios tienen S < S_in, el equilibrio es **único** | **Lean** (`asm3_seed_unique`) | `lean/Sludge/ASM3Seed.lean` |
| **ASM3 b** | Testigo: parámetros ASM3 por defecto, S_S,in = 0: dos equilibrios (X_H ≈ 907 estable y ≈ 0,48 silla) | **Lean** (`asm3_two_equilibria`) + estabilidad exacta (`estabilidad_exacta.py`) | `lean/Sludge/ASM3Witness.lean`, `scripts/fase4_asm3.py` |
| F3 | ASM1 completo, afluente BSM1: 160 combinaciones (TRH, TRS, kLa) con 6 arranques aleatorios y 140 con OD fijo; **ninguna biestabilidad real** | numérico | `scripts/fase3_*.py` |
| F4 | **ASM3 completo** (12 procesos, Gujer et al. 1999), un tanque con kLa fijo: afluente típico → 30/30 un solo estado; afluente particulado sin biomasa → biestable (solo heterótrofos / solo nitrificantes) | numérico | `scripts/fase4_asm3_full.py` |
| F3 | **Planta BSM1 completa** (2 anóxicos + 3 aerobios, recirculación interna y de lodos, sedimentador ideal): 120 combinaciones (TRS 2,7–25 d, Q_a/Q_0 = 0–5, aire ×0,15–1,5), 5 arranques aleatorios: **siempre un solo estado**. Reproduce el estado de referencia del BSM1 en el tanque 5 | numérico | `scripts/fase3_bsm1_*.py` |
| **F6** | **ASM3 + nitrificantes + N, kLa fijo** (análogo de L2.4 para ASM3). Reducción exacta: para cada O el núcleo heterótrofo sale en forma cerrada y las coexistencias son las raíces de `kLa = D·q(O)`, `q = demanda de O/(O_sat − O)`. **La unicidad es falsa:** en ASM3 completo (12 procesos, con los anóxicos y el N de S_S/X_S por defecto) hay, con el mismo kLa, tres equilibrios: dos estables (O ≈ 3,3 nitrificando y O ≈ 0,02 sin nitrificantes) y uno inestable, **demostrado con intervalos** (Krawczyk en 10 variables + Hurwitz). Pero exige afluente casi todo particulado (S_S,in 17, X_S,in 376 mg DQO/L) y X_S ≈ 21 g/L en el tanque; **en una caja plausible (sólidos ≤ 8 g/L) q siempre fue creciente** (1.366 casos sin biestabilidad, 3 búsquedas adversariales con pendiente mínima +0,025) y 10 mg/L de X_H en el afluente la eliminan | **intervalos** (contraejemplo) + numérico (caja plausible) | `scripts/fase6_asm3_kla*.py` |
| **B8** | **ASM3 aerobio + nitrificantes + N, kLa fijo, cinética ASM3 por defecto, operación realista:** para TRS 3–30 d, S_S,in 20–300, X_S,in 20–500 mg DQO/L, N_in/(S_S,in + X_S,in) 0,06–0,2, todo TRH y todo kLa, entre los equilibrios con heterótrofos y S_S ≤ 5 mg/L hay **a lo más uno que nitrifica**, a lo más uno sin nitrificantes, y si existe el que nitrifica, el otro es invadible (**sin histéresis**). Incluye el O que sale con el efluente | **prueba asistida** (aritmética de bolas Arb, derivación automática de 2.º orden, forma centrada, subdivisión adaptativa; 4,4 millones de celdas, repetida en GitHub Actions con 4,8 millones) | `scripts/fase9_asm3_kla_prueba.py`, `scripts/fase9_correr_prueba.sh`, registros en `scripts/datos/fase9/` |
| **B9** | **L2.4 con amonificación exacta, kLa fijo**, cinética BSM1 (15 °C, k_a = 0,05), afluente BSM1 × s, s ∈ [0,25; 1,75], sin siembra, TRS 3–30 d, todo TRH y kLa (con el O del efluente): entre los equilibrios con S_S ≤ 5 mg/L, a lo más uno con nitrificantes, a lo más uno sin ellos, y sin histéresis de nitrificación | **prueba asistida** (bolas Arb; 8.258.355 celdas + certificado de raíz única a O fijo, 277.910 celdas; 80/80 subcajas cada uno en GitHub Actions) + Lean (`L13_unique`, `XH_mono`) | `scripts/fase10_*.py`, `scripts/datos/fase10/` |
| **B10** | **L2.3 con siembra (desnitrificación simultánea), kLa fijo**, cinética BSM1 (decaimiento simple equivalente), afluente tipo BSM1 × s, s ∈ [0,25; 1,75] (con X_H,in = 28,17 s), TRS 3–30 d, κ = kLa·TRH ∈ [2, 400], todo TRH: a lo más una coexistencia con N* ≤ 5 mg N/L, un solo estado sin nitrificantes y, si hay coexistencia, ese estado es invadible (sin histéresis). Con O en el efluente | **prueba asistida** (bolas Arb; reducción exacta por NO con S explícita de una cuadrática; subcajas en GitHub Actions, cobertura verificada con `fase11_cobertura.py`) | `scripts/fase11_*.py`, `scripts/datos/fase11/` |
| **B8-T** | **B8 con temperatura** T ∈ [10, 20] °C (corrección de ASM3 entre 10 y 20 °C, O_sat(T)): mismo enunciado | **prueba asistida** (T como variable más; 420/420 subcajas DEMOSTRADO) | `scripts/fase12_asm3_kin_prueba.py`, `scripts/datos/temp/`, `scripts/datos/fase12/oracle/` |
| **B9-T** | **B9 con temperatura** T ∈ [10, 20] °C (corrección BSM2 desde 15 °C, O_sat(T)): mismo enunciado | **prueba asistida** (principal + capa del umbral con coordenada viaA + monotonía; cobertura con `verificar_b9t.py`) | `scripts/fase13_L24amon_temp.py`, `scripts/fase13v_umbral.py`, `scripts/fase13_monotonia_temp.py` |
| **B10-T** | **B10 con temperatura** T ∈ [10, 20] °C (corrección BSM2, O_sat(T)): mismo enunciado (N* ≤ 5 mg N/L) | **prueba asistida** (NO como coordenada y κ despejado: 2060/2060 subcajas DEMOSTRADO) | `scripts/fase14n_capa.py`, `scripts/datos/fase14/oracle/` |
| **L2.3 s** | **Siembra + desnitrificación simultánea:** la siembra no basta en general. Caso de tres coexistencias de L2.3 con X_H,in = 0,05 mg/L (y 0,01): siguen tres coexistencias, dos estables. Por continuación, la biestabilidad desaparece en X_H,in ≈ 0,073 mg/L. En la caja amplia con X_H,in ≥ 0,5 mg/L: sin multiplicidad (6.000 casos + búsqueda adversarial) | **intervalos** (Krawczyk + Hurwitz) + numérico | `scripts/fase8_L23_siembra_krawczyk.py`, `scripts/fase5_siembra_L23.py` |
| F3 | Afluente particulado estéril: biestable en todo el rango; desaparece con 0,1 mg/L de X_BH en el afluente (TRS ≥ 10 d) | numérico | `scripts/fase3_particulado_semilla.py` |

`γ = (1 − Y_H) − β i_XB Y_H`, con `β = (4,57 − Y_A)/(1 + i_XB Y_A)`. Con valores ASM1 por defecto `γ = 0,086 > 0`;
`γ < 0` solo si `i_XB > 0,117` g N/g DQO (fuera del rango típico 0,068–0,086).
`Γ = den·(1−Y_H)/Y_H·m_H − (4,57−Y_A)/Y_A·m_A·δ` (L2.4), con `den`, `δ` de L2.1; con BSM1, Γ baja de 1,31 (TRS 1 d) a 0,03 (TRS → ∞), siempre positiva.

## Lectura de planta
1. **Con afluente doméstico normal, ASM1 no tiene dos estados estables.** Si una planta "se queda" sin nitrificar
   después de recuperar la aireación, el modelo no lo explica con un segundo equilibrio: es (a) un rebrote lento
   de los nitrificantes desde muy poca biomasa, o (b) algo que ASM1 no incluye (inhibición por amonio libre o
   ácido nitroso, difusión en el flóculo, temperatura, tóxicos).
2. **El rebrote es lento cerca del umbral.** Con OD fijo y TRS cerca del mínimo para nitrificar, la tasa de
   invasión es ~0,001–0,002 d⁻¹: el sistema tarda años en asentarse. Con kLa fijo, después de perder la
   nitrificación, subir el aire a su valor anterior la recupera, pero puede tardar meses si quedaron pocos
   nitrificantes. Conviene resembrar (lodo de otra planta) en vez de esperar.
3. **Los casos biestables encontrados desaparecen con la biomasa del afluente.** Son: afluente particulado sin biomasa (L1.3 b, ASM3 b); con kLa muy bajo y desnitrificación simultánea, nitrificantes que dejan sin oxígeno a heterótrofos casi al límite (L2.3 i); y dos coexistencias estables con parámetros implausibles (L2.3 ii). Con S_S suficiente en el afluente, la siembra garantiza un solo estado (L1.3 e, L2.1 s, L2.4 s, demostrado). Para el primero (L1.3 b): los heterótrofos tienen que
   hidrolizar el X_S para comer, y si son muy pocos no alcanzan. Arrancar exige inóculo. En agua residual real el
   afluente ya trae heterótrofos y el efecto desaparece.
4. **Inóculo mínimo (caso particulado estéril):** `X_BH,mín ≈ (Q/V)·S*/(k_h − (b_H + 1/TRS)/Y_H)`. Con ASM1 por
   defecto y TRS = 10 d: ~5,7 mg DQO/L con TRH de 6 h y ~1,4 con TRH de 24 h. Comparado con un SSLM de miles de mg/L
   es poco, pero sube mucho con TRS corta (52 mg/L con TRS = 1 d y TRH = 6 h). `scripts/fase1_L13_inoculo.py`.
5. **La edad de lodo manda; el TRH no.** En todos los lemas de la fase 1, que exista o no la biomasa (y cuántos
   estados hay) depende de la TRS y del afluente; el caudal solo cambia cuánta biomasa hay.

6. **Afluente muy particulado + aireación justa (ASM3, F6):** si el oxígeno cae casi a cero, los heterótrofos
   decaen menos, se acumulan, hidrolizan más particulado y consumen todavía más oxígeno: el OD se queda abajo y
   los nitrificantes no entran. Con el mismo kLa, el tanque puede quedarse ahí o en el estado que nitrifica.
   Solo aparece con lodo irreal (X_S de ~20 g/L), pero el mecanismo (demanda heterótrofa que *baja* al subir el OD)
   es el que habría que vigilar en plantas con afluente muy particulado y aireación limitada.
7. **Lo que estos modelos no ven (sugerido en la revisión de Gemini).** Tres causas reales de "dos estados" o de
   nitrificación que no vuelve, fuera de ASM1/ASM3 tal como se usan aquí:
   - **Alcalinidad y pH:** la nitrificación consume ~7,1 g CaCO₃ por g de N-NH₄⁺ nitrificado. Si la alcalinidad se
     agota, el pH baja y frena la nitrificación, lo que puede parecer histéresis. Medir alcalinidad y pH antes de
     buscar otra explicación.
   - **Sedimentador real:** aquí el sedimentador es ideal (TRS fija). Con uno real, la pérdida de sólidos o la
     compactación hacen que la TRS dependa del estado, y el clarificador puede tener su propia multiplicidad.
   - **Amonio libre (FA) y ácido nitroso libre (FNA):** inhiben a los nitrificantes en corrientes concentradas
     (retornos de digestión, nitrificación en dos pasos); ASM1/ASM3 no los incluyen.

## Siembra: qué está demostrado
Con parámetros realistas, todos los casos de multiestacionariedad encontrados (L1.3 b, ASM3 b, L2.3 i y ii, ASM3 completo particulado) **desaparecen cuando el afluente trae heterótrofos activos** (X_H,in ≳ 1 mg/L). La forma universal es **falsa**: con heterótrofos casi al límite de viabilidad (μ_H 1,61 contra b_H 1,23) y afluente muy particulado, la biestabilidad aguanta hasta X_H,in ≈ 19 mg/L (`scripts/fase5_siembra_caso.py`). Conjetura corregida: el umbral de siembra crece cuando μ_H se acerca a b_H + 1/TRS; con cinética realista es de milésimas a décimas de mg/L. **Demostrado en Lean:** si el S_S del afluente alcanza (μ(S_in) ≥ b + 1/TRS), cualquier siembra X_H,in > 0 da unicidad: núcleo heterótrofo (L1.3 e), con nitrificantes y N a OD fijo (L2.1 s), y con kLa fijo (L2.4 s, sin histéresis de nitrificación: L2.4 sb). Todos los casos multiestables con siembra tenían S_in ≪ S*.
También **ASM3 con siembra** (ASM3 s). **Evidencia numérica (sin prueba):** siembra + desnitrificación simultánea (L2.3) no mostró multiplicidad ni en muestreo ni en búsqueda adversarial (`fase5_siembra_L23.py`); con cinética BSM1 y afluente tipo BSM1 ya está demostrado (B10). **Qué está demostrado y qué es solo evidencia numérica.** Demostrado: (i) con S_S suficiente, la siembra da unicidad en todos los modelos sin desnitrificación simultánea (Lean); (ii) con desnitrificación simultánea, la siembra **no** basta en general: con 0,05 mg/L sigue habiendo biestabilidad (intervalos, L2.3 s); (iii) ASM3 con nitrificantes y kLa fijo **no** tiene unicidad en general (intervalos, F6), **pero sí con la cinética ASM3 publicada y operación realista** (prueba asistida, B8); (iv) la amonificación exacta no rompe la unicidad de L2.1 bajo una condición que vale con BSM1/ASM1 (Lean). (v) con cinética BSM1, la amonificación exacta con kLa fijo (B9) y la siembra + desnitrificación simultánea con afluente tipo BSM1 (B10) tampoco tienen histéresis de nitrificación (prueba asistida). **Solo evidencia numérica, sin prueba:** B8 con la cinética variando en ±50 % (C10: sin multiplicidad con sólidos ≤ 8 g/L); B9 y B10 con la cinética variando (C4, C6); amonificación exacta fuera de la condición de L2.1. Para B8 el cuello de botella fue el cómputo: con la cinética también variando, la caja pasa de 4 a 17 dimensiones.

## Propuesta experimental
Las pruebas hablan del modelo. Para ponerlo a prueba en reactores reales o con datos de planta, ver
[`PROPUESTA-EXPERIMENTAL.md`](PROPUESTA-EXPERIMENTAL.md): cinco predicciones refutables (P1–P5), protocolo con MBR y
aire constante, mediciones mínimas y criterio de "dos estados".

## Reproducir
```
pip install -r requirements.txt
./reproducir.sh      # Lean desde cero + scripts clave; termina en "TODO OK"
```
Lean 4.33.1 + Mathlib (revisión fijada en `lean/lakefile.toml`). Las búsquedas largas (barridos, evolución
diferencial) se corren por separado: ver la sección C de `REVIEW.md`.
