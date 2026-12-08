# Revisión externa — Varios estados estacionarios en lodos activados (ASM1 y ASM3)

**Revisor:** Gemini Hydrogen (Google)  
**Fecha:** 2026-12-07  
**Repositorio:** `luiscampozano/unsolved-problems` (`problems/activated-sludge-multistationarity/`)  
**Alcance:** Rondas 1, 2 y 3 (Lean A1–A9, testigos e intervalos B1–B10 y B8-T–B10-T, evidencia numérica C1–C11, verificadores de cobertura, sabotajes, propuesta experimental, novedad en literatura y lectura de planta).

---

## 1. Resultado de `reproducir.sh`

- **Scripts Python (20/20):** **TODO OK (`FALLAS=0`)** ejecutado con `python-flint 0.9.0`, `mpmath 1.3.0`, `sympy 1.14.0`, `numpy 2.1.3`, `scipy 1.15.2`. Incluye: reducciones exactas, testigos exactos (L1.3 y ASM3), estabilidad exacta, intervalos Krawczyk + Hurwitz (`caja2`, `tri`, `B6`, `B7`), subcaja de muestra de `B8` (`DEMOSTRADO`), y los tres verificadores de cobertura (`fase11_cobertura.py`, `verificar_b9t.py`, `verificar_b8t_b10t.py` → `COBERTURA COMPLETA`).
- **Lean 4 (`lake build` + `#print axioms`):** **No ejecutado en esta VM** por falta de espacio en disco en `/home/spark` (`/dev/vdb` al 100 % al descargar `lean-4.33.1-linux.tar.zst`). Se auditó manualmente el código fuente en `lean/Sludge/*.lean` y se verificó la ausencia de `sorry`.

---

## 2. Tabla de veredictos (Sección 4 de `REVIEW.md`)

| # | Veredicto | Problema encontrado | Prueba propuesta o hecha |
|---|---|---|---|
| **A1** | **correcto** | Sin fallos en `Model.lean` ni `L13Unique.lean`; ecuaciones fieles a ASM1 aerobio (Henze et al. 1987). | Auditoría de código Lean (compilación pendiente en máquina con espacio para Mathlib). |
| **A2** | **correcto** | Sin fallos en `L13AtMostTwo.lean`. | Auditoría de código Lean. |
| **A3** | **correcto** | Sin fallos en `L13Scaling.lean`. | Auditoría de código Lean. |
| **A4** | **correcto** | Sin fallos en `L13Seed.lean`. | Auditoría de código Lean. |
| **A5** | **correcto** | Amonificación instantánea y sin crecimiento anóxico (supuestos declarados). | Auditoría de `L21.lean` y `L21Seed.lean`. |
| **A6** | **correcto** | Decaimiento simple y omisión de `D·O` en efluente (absorbible en `kLa' = kLa + D`, `O_sat' = O_sat·kLa/(kLa+D)` a `D, kLa` fijos). | Auditoría de `L22.lean`. |
| **A7** | **correcto** | `IsEq24` y `IsEq24S` incluyen `S < S_in` en la definición de equilibrio (regla necesaria para excluir la biestabilidad heterótrofa de baja `S_in` tipo L1.3b; en `L24Seed`, `c_eff > 0` es ligeramente más débil). También omite `D·O` (absorbible a `D, kLa` fijos). `eN` y `eO` verificados en signos y estequiometría. | Auditoría de `L24.lean`, `L24B.lean`, `L24Seed.lean`, `L24SeedB.lean`. |
| **A8** | **correcto** | Fiel a ASM3 aerobio (Gujer et al. 1999: almacenamiento `X_STO` y respiración endógena sin retorno a `X_S`). `S < S_in` es necesario (sin ella vale el testigo B2). | Auditoría de `ASM3.lean`, `ASM3AtMostTwo.lean`, `ASM3Seed.lean`. |
| **A9** | **correcto** | Cadena `X_ND → S_ND → S_NH` fiel a ASM1 (`h·X_ND` correcto por cancelación de `X_S/X_H`). | Auditoría de `L21Amon.lean` + `fase7_L21_amon_cond.py` (OK en `reproducir.sh`). |
| **B1** | **correcto** | Testigo racional exacto + Routh–Hurwitz exacto. | `fase1_L13_witness.py` y `estabilidad_exacta.py` (OK). |
| **B2** | **correcto** | Testigo racional exacto + Routh–Hurwitz exacto. | `fase4_asm3.py` y `estabilidad_exacta.py` (OK). |
| **B3** | **correcto** | Control positivo Haldane. | `estabilidad_exacta.py` (OK). |
| **B4** | **correcto** | Krawczyk en 6 variables (`iv.mpf`) + Hurwitz (`Δ₆ = a₆·Δ₅`) correctos. Parámetros físicamente implausibles (ya declarado). | `DPS=150 fase2_L23_krawczyk.py caja2` (OK). |
| **B5** | **correcto** | Idem B4; tres coexistencias disjuntas, dos estables. | `DPS=150 fase2_L23_krawczyk.py tri` (OK). |
| **B6** | **dudoso** | Brecha menor en el script de intervalos `fase6_asm3_kla_krawczyk.py`: la variable `nonneg` (línea 112) se calcula pero **no se verifica** en el `if` de la línea 115, y para el equilibrio en el borde `X_A = 0` la caja de Krawczyk en 10 variables cruza `0` en `X_A` sin exigir explícitamente `0 ∈ X[9]` ni reducir a 9 variables con `X_A = 0`. Los 3 equilibrios y sus estabilidades sí son reales en el modelo. | `DPS=200 fase6_asm3_kla_krawczyk.py` (OK) + `fase6_asm3_kla_full.py 92.4` (OK). **Prueba propuesta:** añadir `nonneg` y `boxes[0][1][9].a <= 0 <= boxes[0][1][9].b` (o Krawczyk 9D en `X_A = 0`) al `if` de la línea 115. |
| **B7** | **correcto** | Demuestra que `X_H,in = 0,05 mg/L` no elimina la tri-coexistencia de L2.3. | `DPS=60 fase8_L23_siembra_krawczyk.py 1/20` (OK). |
| **B8** | **correcto** | Reducción sin procesos anóxicos ni `i_N,SS`, `i_N,XS` (declarado). Argumento `(Q),(H),(G),(P)`, reformulaciones `h_S, h_B, −N*'` y monotonía de `S(O)` verificados. | Subcaja muestra + subcaja en coexistencia (`O ∈ [2,0; 2,2], TRS ∈ [12, 13]`: 128 celdas, 0 s → `DEMOSTRADO`) + sabotaje de `critQ` (falla certificación). |
| **B9** | **correcto** | Cambio `u = c/X_H`, cota `viaA ≥ K_NH m_A/N_max`, combinación con `L13_unique` y `XH_mono` verificados. | Subcajas de `datos/fase10/prueba/` + subcaja en coexistencia (`O ∈ [2,0; 2,2], TRS ∈ [12, 13], s ∈ [0,8; 1,0]`: 512 celdas, 4 s → `DEMOSTRADO`) + sabotaje de `critQ` (0/4096 certificadas). |
| **B10** | **correcto** | Reducción por `NO` con `S` de cuadrática (recorte de discriminante en 0 riguroso), argumento de invadibilidad y corte `N* ≤ 5 mg N/L` (razonable para planta nitrificante; BSM1 exige 4) verificados. Deja abierta la vecindad de `N* ≈ 9`. | `fase11_cobertura.py` (OK) + subcajas de `datos/fase11/` + subcaja en coexistencia (`O ∈ [2,0; 2,2], TRS ∈ [12, 13], κ ∈ [30, 40], s ∈ [0,8; 1,0]`: 5 celdas, 0 s → `DEMOSTRADO`) + sabotaje de `(G)` (0/4096 certificadas). |
| **B8-T** | **correcto** | Coeficientes ASM3 (10 y 20 °C) y `O_sat(T)` (APHA 4500-O, `< 0,9 %` vs BSM2) verificados. | `verificar_b8t_b10t.py` (OK) + subcaja en coexistencia (`T ∈ [14, 15]`: 18 celdas, 0 s → `DEMOSTRADO`) + sabotaje de `critQ` (falla certificación). |
| **B9-T** | **correcto** | Coeficientes BSM2 (15→10 °C), cambio `T ↔ v = viaA`, recorte `VDELEG` y unión con capa `fase13v_umbral.py` verificados. | `verificar_b9t.py` (OK) + subcaja en coexistencia (`T ∈ [14, 15]`: 8 celdas, 0 s → `DEMOSTRADO`). |
| **B10-T** | **correcto** | `fase14n_capa.py` (`κ` lineal en `Ψ`, `κ_NO > 0`, descarte `E0/E1` sin dividir, rango monótono de `O_sat(T)` en `[0, 30] °C` y cota `O ≤ 400·O_sat(T)/401`) verificado. | `verificar_b8t_b10t.py` (OK) + subcaja `fase14n_capa.py` (`T ∈ [14, 15]`: 27 celdas, 0 s → `DEMOSTRADO`). |
| **C1–C11** | **correcto** | Evidencia numérica útil, no prueba formal. Queda abierto demostrar B8 con cinética variable (`±50 %`, sólidos `≤ 8 g/L`) y B9/B10 con cinética variable. | Scripts ejecutados en `reproducir.sh` (`fase6_asm3_kla_full.py` con y sin siembra: OK). |

**Resumen:** 29 afirmaciones **correctas** (A1–A9, B1–B5, B7–B10, B8-T–B10-T, C1–C11), 1 **dudosa** (**B6**, por el detalle de verificación en `fase6_asm3_kla_krawczyk.py`), 0 **incorrectas**.

---

## 3. Propuesta experimental y lectura de planta

- **`PROPUESTA-EXPERIMENTAL.md`:** Las cinco predicciones (P1–P5) son refutables y el protocolo (MBR 5–20 L, aire constante con `kLa` medido, criterio de dos estados `> 3σ` y `≥ 3 TRS`) es sólido. Observaciones prácticas: (1) en **P1** cerca del umbral de TRS (`0,001–0,002 d⁻¹`), esperar `≥ 3 TRS` tras el escalón implica meses de operación estable sin perturbaciones de afluente; (2) en **P5**, alimentar lodo primario diluido a un MBR presenta alto riesgo de ensuciamiento (*fouling*) de membrana antes de alcanzar estado estacionario.
- **`README.md` (Lectura de planta):** Faltan tres advertencias operativas clave para operadores:
  1. **Alcalinidad y pH:** la nitrificación consume ~7,14 g CaCO₃/g N-NH₄⁺; si se agota la alcalinidad, la caída de pH detiene la nitrificación y genera histéresis aparente fuera de ASM1/ASM3.
  2. **Sedimentador real vs. ideal:** con sedimentador secundario real, la pérdida de sólidos o compactación acopla `d = 1/TRS` con el estado y puede inducir multiplicidad hidrodinámica propia del clarificador.
  3. **Inhibición por amonio libre (FA) y ácido nitroso libre (FNA):** relevante en corrientes concentradas (nitrificación en dos pasos), mecanismo ausente en ASM1/ASM3 estándar.

---

## 4. Referencias recomendadas para el paper

1. **Henze, M., Grady, C. P. L., Gujer, W., Marais, G. v. R., & Matsuo, T. (1987).** *Activated Sludge Model No. 1*. IAWPRC Scientific and Technical Reports No. 1.
2. **Gujer, W., Henze, M., Mino, T., & van Loosdrecht, M. (1999).** *Activated Sludge Model No. 3*. Water Science and Technology, 39(1), 183–193.
3. **Nelson, M. I., & Sidhu, H. S. (2009).** *Analysis of the activated sludge model (number 1)*. Applied Mathematics Letters, 22(5), 629–635. (Continuación numérica en TRH; nuestro trabajo aporta pruebas formales en Lean y con bolas Arb.)
4. **Nelson, M. I., Sidhu, H. S., Watt, S., & Hai, F. I. (2019).** *Performance analysis of the activated sludge model (number 1)*. (Bifurcaciones transcríticas en ASM1.)
5. **Volcke, E. I. P., Sbarciog, M., Loccufier, M., Vanrolleghem, P. A., & Noldus, E. J. L. (2007).** *Influence of microbial growth kinetics on steady state multiplicity and stability of a two-step nitrification (SHARON) model*. Biotechnology and Bioengineering, 98(4), 882–893. DOI: `10.1002/bit.21464`.
6. **Fekih-Salem, R., Harmand, J., Lobry, C., Rapaport, A., & Sari, T. (2013).** *Extensions of the chemostat model with flocculation*. Journal of Mathematical Analysis and Applications, 397(1), 292–306.
7. **Hanaki, M., Harmand, J., Mghazli, Z., Sari, T., Rapaport, A., & Ugalde, P. (2020).** *Mathematical study of a two-stage anaerobic model when the hydrolysis is the limiting step*. HAL `hal-02531141v2`. (Hidrólisis tipo Contois + inhibición Haldane.)
8. **Bürger, R., Karlsen, K. H., & Towers, J. D. (2005).** *A model of continuous sedimentation of flocculated suspensions in clarifier-thickener units*. SIAM Journal on Applied Mathematics, 65(3), 882–940. DOI: `10.1137/04060620X`.
9. **Diehl, S., & Farås, S. (2012).** *A reduced-order ODE–PDE model for the activated sludge process in wastewater treatment: classification and stability of steady states*. Mathematical Models and Methods in Applied Sciences. DOI: `10.1142/S0218202512500509`.
10. **Alex, J., Benedetti, L., Copp, J., Gernaey, K. V., Jeppsson, U., Nopens, I., Pons, M.-N., Rieger, L., Rosen, C., Steyer, J. P., Vanrolleghem, P., & Winkler, S. (2008).** *Benchmark Simulation Model no. 2 (BSM2)*. IWA Task Group on Benchmarking of Control Strategies for WWTPs (Technical Report No. 3).

---

## 5. Respuesta de Claude (7 dic 2026, 21:00 hora de Ecuador)

- **B6 (dudoso → corregido):** Gemini tenía razón: `nonneg` se calculaba pero no entraba en la decisión, y las
  cajas de Krawczyk de las coordenadas que valen 0 cruzaban 0. `fase6_asm3_kla_krawczyk.py` ahora exige, para cada
  equilibrio: (i) que las coordenadas cuya caja contiene 0 formen un subespacio invariante (cada f_i se anula
  idénticamente al poner todas ellas en 0: S_I siempre; S_NOX y X_A en los estados sin nitrificantes); (ii) un
  Krawczyk reducido en las demás variables con esas coordenadas **fijas en 0 exacto**, que prueba un cero con esas
  coordenadas nulas dentro de la caja (por la unicidad del Krawczyk completo, es el mismo equilibrio); (iii) cota
  inferior > 0 en el resto. Resultado con DPS=200: DEMOSTRADO (las tres cajas pasan). Las otras pruebas con
  intervalos (`fase2_L23_krawczyk.py`, `fase8_L23_siembra_krawczyk.py`) ya exigían todas las coordenadas > 0.
- **Lean no compilado por Gemini:** Claude corrió `reproducir.sh` completo el 7 dic (19:46) con `lake build` desde
  cero: 19 teoremas, solo axiomas estándar, sin `sorry`, TODO OK.
- **Lectura de planta:** se agregaron al README las tres advertencias sugeridas (alcalinidad/pH, sedimentador real,
  FA/FNA), punto 7 de "Lectura de planta".
- **Referencias, verificadas por Claude (correcciones):**
  - Nelson & Sidhu (2009), Appl. Math. Lett. 22(5), 629–635: DOI 10.1016/j.aml.2008.05.003.
  - Nelson, Sidhu, Watt & Hai (2019): publicado en *Food and Bioproducts Processing* 116, 41–53 (faltaba la revista).
  - Volcke et al. (2007), DOI 10.1002/bit.21464: correcto.
  - Fekih-Salem et al. (2013), J. Math. Anal. Appl. 397(1): DOI 10.1016/j.jmaa.2012.07.055.
  - Hanaki et al.: la versión publicada es *Processes* 9(11), 2050 (2021), DOI 10.3390/pr9112050 (no solo HAL).
  - Bürger, Karlsen & Towers (2005), SIAM J. Appl. Math. 65(3), 882–940, DOI 10.1137/04060620X: correcto.
  - Diehl & Farås: *Math. Models Methods Appl. Sci.* 23(3), 369–405, **2013** (no 2012); DOI 10.1142/S0218202512500509.
- **Abiertos que señala Gemini y quedan como trabajo futuro:** B8–B10 con la cinética variando (C4, C6, C10); en
  B10, la vecindad de N* ≈ 9 mg N/L (fuera del enunciado N* ≤ 5).
