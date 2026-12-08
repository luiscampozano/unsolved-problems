# Paquete de revisión externa (para Gemini u otro revisor)

**Proyecto:** varios estados estacionarios en lodos activados (ASM1 y ASM3).
**Repositorio:** `luiscampozano/unsolved-problems`, carpeta `problems/activated-sludge-multistationarity/`.
**Autor del paper:** Ing. Luis Campozano, MBA (Claude y Gemini figuran en la sección de Contribuciones, no como autores).
**Diario completo** (incluye los errores y cómo se corrigieron): `journal/2026-11-28-lodos-activados.md`.

## 1. Qué se te pide

Actúa como revisor escéptico de un artículo de ingeniería de procesos (tratamiento de aguas) y sistemas
dinámicos. Tu trabajo es **encontrar errores**, no confirmar. Para cada afirmación de la sección 4:

1. ¿El método la respalda? (Lean / aritmética exacta / intervalos / numérico.)
2. ¿Hay supuestos ocultos? Sobre todo diferencias con ASM1 (Henze et al. 1987) y ASM3 (Gujer et al. 1999).
3. Propón una prueba concreta que podría refutarla, y si puedes, ejecútala.
4. ¿Es nueva? Busca trabajos que ya la contengan.

**Formato de tu respuesta** (para incorporarla al paper): una tabla con `# | veredicto (correcto / dudoso /
incorrecto) | problema encontrado | prueba propuesta o hecha`, y al final una lista de referencias que debamos
citar o con las que choquemos.

## 2. Cómo reproducir todo

```
cd problems/activated-sludge-multistationarity
pip install -r requirements.txt
./reproducir.sh            # Lean desde cero (~10 min) + scripts clave, con la salida esperada
```
`reproducir.sh` termina con `TODO OK` si cada comprobación da lo esperado. El índice de los teoremas de Lean, con
sus hipótesis exactas, está en `lean/README.md`.

## 3. Marco y convenciones

- Un tanque completamente mezclado con **sedimentador ideal**: solubles salen con `D = 1/TRH`, particulados con
  `d = 1/TRS`. Afluente: concentraciones `S_in`, `X_S,in`, `N_in`, `X_H,in` (siembra).
- Unidades: g DQO/m³ (= mg/L), g N/m³, días.
- Parámetros: ASM1 por defecto (20 °C) en fases 1–2, BSM1 (15 °C) en fase 3, ASM3 por defecto (20 °C) en fase 4.
- `μ(S_in) > b + 1/TRS` significa "el S_S del afluente alcanza para sostener a los heterótrofos" (equivale a
  `S_in > S*`, con `S*` el S_S del tanque en equilibrio).

## 4. Afirmaciones y nivel de verificación

### A. Unicidad (Lean 4 + Mathlib, sin `sorry`, solo axiomas estándar; 19 teoremas)
| # | Afirmación | Teorema |
|---|---|---|
| A1 | Heterótrofos + muerte–regeneración + hidrólisis (ASM1), OD fijo: si `μ(S_in) > b + 1/TRS`, un solo equilibrio con biomasa | `L13_unique` |
| A2 | Mismo modelo: nunca más de dos equilibrios con biomasa (cualquier parámetro) | `L13_at_most_two` |
| A3 | A TRS fija, cambiar el TRH escala la biomasa y conserva el número de equilibrios | `eq_scale_D` |
| A4 | Con siembra `X_H,in > 0` y `μ(S_in) ≥ b + 1/TRS`: un solo equilibrio | `L13_seed_unique` |
| A5 | OD fijo + nitrificantes + N (amonificación instantánea): una sola coexistencia; también con siembra | `L21_unique`, `L21_seed_unique` |
| A6 | kLa fijo (O como estado), decaimiento simple: si `γ ≥ 0`, una sola coexistencia y sin histéresis nitrifica / no nitrifica | `L22_unique_coexistence`, `L22_no_nitrification_hysteresis` |
| A7 | kLa fijo + muerte–regeneración + hidrólisis + nitrificantes + N: si `Γ ≥ 0`, una sola coexistencia y sin histéresis; también con siembra | `L24_unique`, `L24_no_nitrification_hysteresis`, `L24_seed_unique`, `L24_seed_no_nitrification_hysteresis` |
| A8 | ASM3 (almacenamiento), OD fijo: unicidad si `S < S_in`; nunca más de dos; con siembra, unicidad | `asm3_unique`, `asm3_at_most_two`, `asm3_seed_unique` |
| A9 | L2.1 con la cadena de N exacta (X_ND → S_ND → S_NH), OD fijo: coexistencia única bajo una condición explícita (vale con BSM1 y ASM1, TRS 3–100 d) | `L21_amon_unique` |

`γ = (1 − Y_H) − β i_XB Y_H`, `β = (4,57 − Y_A)/(1 + i_XB Y_A)`; con ASM1 por defecto `γ = 0,086`. `Γ` está en el
README de la carpeta; con BSM1 va de 1,31 (TRS 1 d) a 0,03 (TRS → ∞).

### B. Multiplicidad (testigos exactos)
| # | Afirmación | Verificación |
|---|---|---|
| B1 | ASM1 (A1) con afluente sin S_S, parámetros por defecto, TRS 10 d, TRH 6 h: dos equilibrios (X ≈ 1298 estable, X ≈ 5,7 silla) y el lavado | Lean `two_equilibria` (racionales exactos) + estabilidad exacta `scripts/estabilidad_exacta.py` |
| B2 | ASM3 con afluente sin S_S, parámetros por defecto: dos equilibrios (X_H ≈ 907 estable, ≈ 0,48 silla) | Lean `asm3_two_equilibria` + `estabilidad_exacta.py` |
| B3 | Haldane (control positivo): dos equilibrios y lavado estable | Lean `haldane_two_equilibria` + `estabilidad_exacta.py` |
| B4 | Desnitrificación simultánea en un tanque, kLa fijo (L2.3): dos coexistencias + estado sin heterótrofos estable | Intervalos (Krawczyk + Routh–Hurwitz, 150 dígitos): `fase2_L23_krawczyk.py caja2` |
| B5 | L2.3: tres coexistencias, dos estables (biestabilidad entre dos estados con heterótrofos y nitrificantes) | Intervalos: `fase2_L23_krawczyk.py tri` |
| B6 | ASM3 completo (12 procesos) + nitrificantes, kLa fijo: tres equilibrios, dos estables (uno nitrifica con O ≈ 3,3; otro sin nitrificantes con O ≈ 0,02) y uno inestable. Contraejemplo a la unicidad, con afluente casi todo particulado y X_S ≈ 21 g/L | Intervalos (Krawczyk en 10 variables, Hurwitz con eliminación en intervalos a 200 dígitos; signos: las coordenadas nulas (S_I; S_NOX y X_A sin nitrificantes) fijas en 0 exacto con un Krawczyk reducido y el resto > 0, corrección pedida en la revisión de Gemini): `DPS=200 fase6_asm3_kla_krawczyk.py` |
| B7 | L2.3 con siembra X_H,in = 0,05 mg/L (y 0,01): siguen tres coexistencias, dos estables. La siembra no basta en general | Intervalos: `DPS=60 fase8_L23_siembra_krawczyk.py 1/20` |
| B8 | ASM3 aerobio + nitrificantes + N, kLa fijo, **cinética ASM3 por defecto**, TRS 3–30 d, S_S,in 20–300, X_S,in 20–500, N_in/(S_S,in+X_S,in) 0,06–0,2, todo TRH y kLa: entre los equilibrios con heterótrofos y S_S ≤ 5 mg/L, a lo más uno con nitrificantes y sin histéresis de nitrificación. Incluye el término D·O del efluente (ver encabezado del script) | Prueba asistida con bolas Arb (python-flint): 4.394.492 celdas, 0 sin certificar (`scripts/fase9_correr_prueba.sh`, ≈ 4–5 h de CPU). Repetida en GitHub Actions (`.github/workflows/prueba-asm3-kla.yml`, 100 subcajas): 4.826.518 celdas, 100/100 DEMOSTRADO. Registros en `scripts/datos/fase9/` |
| B9 | L2.4 con amonificación exacta y kLa fijo, cinética BSM1, afluente BSM1 × s (s 0,25–1,75), sin siembra, TRS 3–30 d, todo TRH y kLa: entre los equilibrios con S_S ≤ 5 mg/L, a lo más uno con nitrificantes, uno sin ellos, sin histéresis. Argumento en el encabezado de `fase10_prueba.py`: (Q) q creciente, (H) q_H creciente, (GA) y (GH) cruces únicos y ascendentes de X_A y g_H (que coinciden), raíz única a O fijo (`fase10_monotonia.py`, con cota analítica para u → 0 y recorte viaA ≥ K_NH m_A/N_max), núcleo L1.3 único (`L13_unique`) y X_H ≥ X_H0 (`XH_mono`) | Prueba asistida con bolas Arb en GitHub Actions: `.github/workflows/prueba-L24amon.yml` (8.258.355 celdas) y `prueba-L24amon-monotonia.yml` (277.910 celdas), 80/80 subcajas cada uno. Reducción validada contra la EDO (q = kLa/D hasta 10⁻¹⁴, `fase10_L24amon.py`). Registros en `scripts/datos/fase10/` |
| B10 | L2.3 con siembra (desnitrificación simultánea en un tanque) y kLa fijo, cinética BSM1 con decaimiento simple equivalente (b_H = 0,115), afluente tipo BSM1 × s, s ∈ [0,25; 1,75] (con su siembra X_H,in = 28,17 s), TRS 3–30 d, κ = kLa·TRH ∈ [2, 400], todo TRH, con O en el efluente: a lo más una coexistencia con N* ≤ 5 mg N/L, un solo estado sin nitrificantes y, si hay coexistencia, ese estado es invadible (sin histéresis). Argumento en el encabezado de `fase11_prueba.py`: raíz única en S a O fijo, condiciones (G), (GA), (GN), (GH) en sus ceros. Corte N* ≤ 5: cerca de N* ≈ 9 hay un punto triple transcrítico (X_A = NO = g_H = 0) donde los encierros no convergen; las piezas de esa zona se corrieron con N_MAX = 5, y las certificadas con N_MAX = 10 implican el enunciado con 5 | Prueba asistida con bolas Arb: 261 subcajas (19 locales + 242 en GitHub Actions, flujos `prueba-L23siembra*.yml`), 10.702.267 celdas, 0 sin certificar; la unión cubre O [0,003; 7,99] × TRS [3, 30] × κ [2, 400] × s [0,25; 1,75] (`fase11_cobertura.py` → COBERTURA COMPLETA). Reducción validada contra la EDO a 10⁻¹³ (`fase11_L23siembra.py`). Registros en `scripts/datos/fase11/` |
| B8-T | **B8 con temperatura** T ∈ [10, 20] °C: misma caja que B8, con k_H, k_STO, μ_H, b_H, b_STO, μ_A, b_A de ASM3 corregidos con la interpolación exponencial entre sus valores a 10 y 20 °C (Gujer et al. 1999; las K constantes) y O_sat(T) (APHA 4500-O). Mismo enunciado | Prueba asistida con bolas Arb, T como variable más (jets): `scripts/fase12_asm3_kin_prueba.py` (TEMPC=T0:T1). OD bajo: 292/292 subcajas (GitHub + Oracle, con refuerzo `b8t_ref` 24/24); O ≥ 0,6: 128/128 (Oracle); más 3 rebanadas finas (`b8t_rebanada`, ver diario). Cobertura comprobada con `verificar_b8t_b10t.py`. Registros en `scripts/datos/temp/`, resúmenes de Oracle en `scripts/datos/fase12/oracle/` |
| B9-T | **B9 con temperatura** T ∈ [10, 20] °C: corrección BSM2 desde 15 °C (μ_H, b_H, μ_A, b_A, k_h, k_a exponenciales, las K constantes) y O_sat(T). Mismo enunciado que B9 | Prueba asistida: `fase13_L24amon_temp.py` (principal; con VDELEG = δ omite la coexistencia con viaA ≤ δ), `fase13v_umbral.py` (capa del umbral: coordenada v = viaA en lugar de T, para viaA ∈ [10⁻⁶, δ]) y `fase13_monotonia_temp.py` (raíz única a O fijo). Cobertura: `verificar_b9t.py` (monotonía, principal y capa por cada caja con VDELEG). Ver la sección 5, punto 10 |
| B10-T | **B10 con temperatura** T ∈ [10, 20] °C (corrección BSM2 y O_sat(T)), mismo enunciado (N* ≤ 5 mg N/L) | Prueba asistida: `fase14_L23siembra_temp.py` y, para todas las cajas, `fase14n_capa.py` (NO como coordenada y κ despejado de Ψ, que es lineal en κ; sin búsqueda de raíz): listas `b10n_0/1/2`, 2060/2060 DEMOSTRADO (1320 locales, 740 en Oracle; resúmenes en `scripts/datos/fase14/oracle/`). Cobertura comprobada con `verificar_b8t_b10t.py` (por tramos de 1 °C, O ≤ 400·O_sat(T)/401) |

Los parámetros de B4 y B5 son **físicamente implausibles** (b_H endógeno 1,89 y 2,37; μ_A 3,57). El resultado
matemático es correcto; su relevancia de planta es baja.

### C. Evidencia numérica (no son pruebas)
| # | Afirmación | Script |
|---|---|---|
| C1 | ASM1 completo, un tanque, afluente BSM1: 300 combinaciones (kLa y OD fijos), un solo estado | `fase3_random_starts.py`, `fase3_do_fijo.py` |
| C2 | Planta BSM1 completa (2 anóxicos + 3 aerobios): 120 combinaciones, un solo estado; reproduce el estado de referencia | `fase3_bsm1_*.py` |
| C3 | ASM3 completo, afluente típico: 30/30 un solo estado; afluente particulado estéril: biestable | `fase4_asm3_full.py` |
| C4 | L2.1 con N exacto fuera de la condición de A9 (≈ 5 % de una caja ×e^{±0,5}): sin multiplicidad (17.791 casos + búsqueda adversarial). L2.4 (kLa fijo) con N exacto: demostrado con cinética BSM1 (B9); con cinética variando, solo ASM1 completo (C1, C2) | `fase2_L21_Nexacto.py`, `fase2_L21_adversarial.py` |
| C5 | L2.3 con caja realista (b_H endógeno ≤ 0,6): la búsqueda adversarial no logra romper la monotonía de G | `fase2_L23_adversarial.py caja` |
| C6 | L2.3 con siembra realista (X_H,in 0,5–60 mg/L; con siembra menor ver B7; umbral del caso tri ≈ 0,073 mg/L, `fase8_L23_siembra_krawczyk.py umbral`): sin multiplicidad en 6.000 casos de la caja amplia ni en la búsqueda adversarial (caja realista y amplia); sin siembra la misma caja amplia sí la tiene. Con cinética BSM1 y afluente tipo BSM1 × s ahora está demostrado (B10); con la cinética variando sigue siendo solo numérico | `fase5_siembra_L23.py` |
| C7 | La siembra no siempre basta sin S_S suficiente: un caso extremo es biestable hasta X_H,in ≈ 19 mg/L | `fase5_siembra_caso.py` |
| C8 | Dos "histéresis" numéricas eran transitorios lentos cerca del umbral de nitrificación | `fase3_diag.py`, `fase3_do_diag.py` |
| C9 | El contraejemplo B6 desaparece con X_H,in = 10 mg/L (con 1 mg/L no) | `fase6_asm3_kla_full.py 92.4` (`ASM3_COMPLETO=1`, `XHIN=…`), `fase6_asm3_kla_verifica.py` |
| C10 | Mismo modelo en caja plausible (parámetros ×e^{±0,5}, TRS 3–30 d, sólidos ≤ 8 g/L): 1.366 casos sin biestabilidad para kLa 5–400 d⁻¹ (contando el estado sin nitrificantes no invadible); 3 búsquedas adversariales: q(O) siempre creciente (pendiente log-log mínima +0,025). En caja amplia: 2/1.308 biestables, ambos con sólidos > 12 g/L | `fase6_asm3_kla_estados.py`, `fase6_asm3_kla_plaus.py`, `fase6_asm3_kla_q.py` |
| C11 | ASM3 + nitrificantes con kLa fijo, **cinética ASM3 por defecto**, TRS 3–30 d, S_S,in 20–400, X_S,in 20–600, N_in 10–60: q(O) y q_H(O) siempre crecientes (pendiente log-log mínima +0,05 y +0,08) y X_A cruza a positivo una sola vez, en 3.000 casos: una coexistencia y sin histéresis. Ahora demostrado con aritmética rigurosa en una caja algo menor (B8) | `fase9_asm3_defecto_muestreo.py` |

Propuesta para probar la teoría en reactores reales: `PROPUESTA-EXPERIMENTAL.md` (revísala también: ¿las predicciones son refutables y el protocolo es correcto?).

## 5. Puntos débiles que conviene atacar
1. **Fidelidad del modelo en Lean.** Las ecuaciones de equilibrio se escribieron a mano desde ASM1/ASM3. Revisa
   estequiometría y signos (en especial `eN` y `eO` de `L24.lean`/`L24Seed.lean` y el modelo de `ASM3.lean`).
2. **Simplificaciones.** Amonificación instantánea (A5, A7); decaimiento simple (A6); OD fijo absorbido en las
   constantes; sin crecimiento anóxico en A5/A7; sin alcalinidad; sedimentador ideal (con uno real, `d` depende
   del estado y la literatura de sedimentadores tiene su propia multiplicidad).
3. **Hipótesis `S < S_in`** en A7 y A8: está dentro de la definición de equilibrio. ¿Restringe demasiado?
4. **Estabilidad.** Exacta para los testigos y con intervalos para L2.3; falta el lavado de L1.3/ASM3 (la
   hidrólisis tipo Contois no es diferenciable en X = 0) y llevar los criterios de Hurwitz a Lean.
5. **Código de intervalos** (`fase2_L23_krawczyk.py`): revisa que el test de Krawczyk y la identidad Δ₆ = a₆·Δ₅
   estén bien aplicados.
6. **Z3** (`fase2_L22_z3.py`) no entrega certificado.
7. **Cajas de parámetros:** no mezclar b_H de muerte–regeneración (ASM1) con b_H endógeno (equivalente
   ≈ b_H·(1 − Y_H(1 − f_P))). Ya cometimos ese error una vez.
8. **Solo evidencia numérica (sin prueba formal):** B8 con la cinética variando (C10); que B7 no ocurra con siembra
   realista y cinética distinta de BSM1 (C6; con BSM1 está demostrado en B10); la amonificación exacta con kLa fijo
   y cinética distinta de BSM1, o fuera de la condición de A9 (C4; con BSM1 está demostrado en B9).
   **B10 en particular:** revisa la reducción por NO con S explícita de una cuadrática (discriminante recortado en 0),
   el argumento de invadibilidad del estado sin nitrificantes (encabezado de `fase11_prueba.py`) y el corte a N* ≤ 5
   mg N/L (¿es razonable como enunciado de planta que nitrifica? BSM1 exige 4).
   **B8 en particular:** revisa la reducción (`fase6_asm3_kla.py`; no tiene procesos anóxicos ni i_N,SS, i_N,XS), las
   cuatro condiciones (Q), (H), (G), (P) y el argumento que las une (encabezado de `fase9_asm3_kla_prueba.py`), y
   las tres reformulaciones sin divisiones (h_S, h_B y la descomposición de critQ con −N*' = K_NH μ_A d τ_A'/viaA²). Si encuentras
   un contraejemplo con lodo realista, es el hallazgo más valioso.
9. **Reducción de F6** (`fase6_asm3_kla.py`): el balance de N no incluye i_N,SS ni i_N,XS; por eso el contraejemplo
   se demuestra en ASM3 completo con esos valores (B6).
10. **Con temperatura (B8-T, B9-T, B10-T).** Revisa: (a) los coeficientes de corrección de BSM2 (μ_H 4→3, b_H 0,3→0,2,
   μ_A 0,5→0,3, b_A 0,05→0,03, k_h 3→2,5, k_a 0,05→0,04 de 15 a 10 °C, exponenciales; K constantes). Claude ya los
   comparó con la fuente: coinciden con las ecuaciones 2–13 del informe técnico n.º 3 de BSM2 (Alex et al.), y los de
   ASM3 (valores a 10 y 20 °C) con Gujer et al. (1999) y la implementación de Lund (LTH-IEA-7258). Dos diferencias que
   conviene juzgar: O_sat(T) sale del polinomio de solubilidad de APHA 4500-O escalado a 8 mg/L a 15 °C, no de la
   fórmula de BSM2 (ec. 70–71); difieren en menos de 0,9 % entre 10 y 20 °C. Y BSM2 corrige además kLa con
   1,024^(T−15) (ec. 69): aquí kLa (o κ) es el parámetro fijo del enunciado, así que eso solo cambia qué kLa le toca a
   cada planta, no la afirmación, siempre que caiga dentro del rango cubierto;
   (b) en `fase13v_umbral.py`, el cambio de coordenadas T ↔ v = viaA (T = 15 + 5 ln((v + d)/K(O))/ln(5/3)), la
   dirección o a T fijo (δv = (v + d)K'/K), el descarte K(O) < (v + d)/f(T1) y que la unión con la parte principal
   (VDELEG) cubra todo (`verificar_b9t.py`); (c) en `fase13_L24amon_temp.py`, la identidad
   X_A'·den = N_libre' − N*' − X_A·den' en (GA)/(Q) y el recorte viaA ≥ VDELEG en las celdas que cruzan ese borde;
   (d) en `fase14n_capa.py`, κ = (O + 2,86 NO + g₃R + c₄(N_in − N*)/q)/(O_sat − O), la derivada a κ fijo
   (δNO = −κ_O/κ_NO, κ_NO > 0), el descarte κ ∉ [κ0, κ1] sin dividir (Num − κ1·den), el rango de O_sat(T) por
   monotonía y la cobertura NO ∈ [0, κ1 O_sat/2,86]. Cambios de velocidad que **no** cambian lo que se certifica:
   arranque estimado del encierro de t, memo de params(T), peso de partición TW (en fase13v el eje 3 es v, no T).
11. **Novedad.** Revisa especialmente los trabajos de la sección 6.

## 6. Literatura consultada (búsquedas breves; varias solo por resumen)
- Henze, Grady, Gujer, Marais, Matsuo (1987). Activated Sludge Model No. 1. IAWPRC.
- Gujer, Henze, Mino, van Loosdrecht (1999). Activated Sludge Model No. 3. Water Sci. Technol.
- Andrews (1968): quimiostato con inhibición por sustrato (biestabilidad clásica).
- Ramanathan y Gaudy (1971); análisis posteriores de unicidad con recirculación.
- Nelson, Sidhu, Watt y colaboradores (2006–2025): continuación numérica de ASM1 en el TRH (dos bifurcaciones
  transcríticas), p. ej. "Performance analysis of the activated sludge model (number 1)", 2019.
- Volcke et al. (2007), Biotechnol. Bioeng.; Volcke et al. (2010): multiplicidad en nitrificación en dos pasos
  con cinética general (por eso no la repetimos).
- Harmand, Rapaport, Sari, Fekih-Salem y colaboradores: diagramas operativos de modelos de dos pasos con
  inhibición; biestabilidad inducida por hidrólisis en digestión anaerobia de tres pasos.
- Calibraciones publicadas de ASM1 (rangos de Y_H y b_H) usadas para definir la caja "realista".
