# Paquete de revisión externa (para Gemini u otro revisor)

Repositorio: `luiscampozano/unsolved-problems`, carpeta `problems/activated-sludge-multistationarity/`.
Índice de los teoremas en Lean (con hipótesis): `lean/README.md`.
Autores previstos: Ing. Luis Campozano, MBA; Claude; Gemini.

## Instrucciones para el revisor

Actúa como revisor escéptico de un artículo de ingeniería de procesos (tratamiento de aguas) y sistemas
dinámicos. Tu trabajo es **encontrar errores**, no confirmar. Para cada afirmación: (1) di si el método la
respalda, (2) señala supuestos ocultos (sobre todo diferencias con el ASM1 original de Henze et al. 1987),
(3) propone una prueba concreta que podría refutarla. Revisa `scripts/` y `lean/Sludge/`.

## Marco
Un tanque completamente mezclado con sedimentador ideal: solubles salen con `D = 1/TRH`; particulados con
`d = 1/TRS`. Las definiciones en Lean están en `lean/Sludge/Model.lean` (fase 1) y en los enunciados de
`L21.lean` y `L22.lean`.

## Afirmaciones y nivel de verificación

| # | Afirmación | Verificación |
|---|---|---|
| 1 | L1.3 a: heterótrofos + muerte–regeneración + hidrólisis ASM1, OD fijo: si `μ(S_in) > b + 1/TRS`, a lo más un equilibrio con biomasa | Lean (`L13_unique`) |
| 2 | L1.3 b: con S_S,in = 0 y parámetros ASM1 por defecto (TRS 10 d, TRH 6 h, X_S,in ≈ 166,9) hay dos equilibrios con biomasa | Lean (`two_equilibria`, racionales exactos); estabilidad (estable / silla / lavado estable) solo numérica |
| 2b | L1.3 d: nunca más de dos equilibrios con biomasa (cualquier parámetro) | Lean (`L13_at_most_two`) |
| 2c | L1.3 e: con siembra X_H,in > 0 y μ(S_in) ≥ b + 1/TRS, a lo más un equilibrio | Lean (`L13_seed_unique`) |
| 3 | L1.3 c: a TRS fija, cambiar el TRH escala la biomasa y conserva el número de equilibrios | Lean (`eq_scale_D`) |
| 4 | L2.1: OD fijo, ASM1 aerobio con nitrificantes y N: coexistencia única si `μ_H(S_in) > b_H + 1/TRS` | Lean (`L21_unique`) |
| 4s | L2.1 con siembra (X_H,in > 0) y μ_H(S_in) ≥ b_H + 1/TRS: coexistencia única | Lean (`L21_seed_unique`) |
| 5 | L2.2: kLa fijo, decaimiento simple: si `γ ≥ 0`, a lo más una coexistencia y no hay biestabilidad nitrifica/no nitrifica | Lean (`L22_unique_coexistence`, `L22_no_nitrification_hysteresis`); reducción verificada con SymPy |
| 5b | L2.4: kLa fijo + muerte–regeneración + hidrólisis + nitrificantes + N: coexistencia única si `Γ ≥ 0` | Lean (`L24_unique`) |
| 5s | L2.4 con siembra (kLa fijo + muerte–regeneración + hidrólisis + nitrificantes + N + X_H,in > 0), Γ ≥ 0: coexistencia única | Lean (`L24_seed_unique`) |
| 5sb | L2.4 con siembra: sin histéresis nitrifica/no nitrifica | Lean (`L24_seed_no_nitrification_hysteresis`) |
| 5c | L2.4 b: mismo modelo, con `Γ ≥ 0` no hay histéresis nitrifica/no nitrifica | Lean (`L24_no_nitrification_hysteresis`) |
| 6 | Con cinética ASM1 por defecto, dos coexistencias son imposibles también con `i_XB = 0,2` | Z3 *unsat* (sin certificado) |
| 6b | L2.3: con desnitrificación simultánea hay biestabilidad (coexistencia / sin heterótrofos) para algunos parámetros; desaparece con X_BH en el afluente | Prueba asistida por computador: Krawczyk + Routh–Hurwitz en aritmética de intervalos (mpmath.iv), parámetros racionales exactos (`fase2_L23_krawczyk.py`). Revisar el código del test y si los parámetros son físicamente posibles (b_H endógeno 1,89: no) |
| 6b' | L2.3: tres coexistencias, dos estables, con el estado sin heterótrofos invadible | Intervalos (Krawczyk + Routh–Hurwitz, 150 dígitos): `fase2_L23_krawczyk.py tri`. Parámetros implausibles (μ_A 3,57; b_H endógeno 2,37) |
| 6c | ASM3 (OD fijo): unicidad si `S < S_in`; dos equilibrios con S_S,in = 0 | Lean (`asm3_unique`, `asm3_two_equilibria`) |
| 6d | ASM3 con siembra, OD fijo, S < S_in: equilibrio único | Lean (`asm3_seed_unique`) |
| 7 | ASM1 completo con afluente BSM1: sin biestabilidad en 300 combinaciones (kLa fijo y OD fijo) | Numérico (arranques aleatorios); no es prueba |

## Puntos débiles que conviene atacar
1. **Simplificaciones de modelo.** L2.1 supone amonificación instantánea (el N orgánico del decaimiento pasa
   directo a S_NH; en ASM1 pasa por X_ND → S_ND con cinética propia). L2.2 usa decaimiento simple (respiración
   endógena), no muerte–regeneración. El OD fijo absorbe los factores de oxígeno y omite el crecimiento anóxico.
   ¿Cambian las conclusiones con el ASM1 exacto?
2. **Sedimentador ideal.** Sin sólidos en el efluente; con sedimentador real, `d` depende del estado.
3. **Estabilidades.** Las de los testigos (L1.3 b, ASM3 b, Haldane) ya son exactas: jacobiano racional, polinomio característico y menores de Hurwitz en aritmética racional (`scripts/estabilidad_exacta.py`); las de L2.3, con intervalos. Falta: el lavado de L1.3/ASM3 (la hidrólisis tipo Contois no es diferenciable en X = 0) y pasar los criterios de Hurwitz a Lean.
4. **Falsas biestabilidades.** Dos detecciones numéricas resultaron transitorios lentos cerca del umbral de
   nitrificación (`fase3_diag.py`, `fase3_do_diag.py`). ¿Quedó alguna sin diagnosticar?
5. **Novedad.** Que la hidrólisis cause biestabilidad ya se conoce en digestión anaerobia de tres pasos; revisar
   si L1.3 b, L2.1 o L2.2 ya están publicados (grupo Nelson–Sidhu–Watt; Harmand, Rapaport, Sari).
6. **Z3** no entrega certificado; la afirmación 6 depende del solucionador.
7. **Cajas de parámetros.** Ojo con mezclar b_H de muerte–regeneración (ASM1) con b_H de respiración endógena (modelos reducidos y ASM3): el equivalente endógeno es ≈ b_H·(1 − Y_H(1 − f_P)). Ya cometimos ese error una vez (diario, sesión 3).
