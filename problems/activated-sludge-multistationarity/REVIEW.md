# Paquete de revisión externa (para Gemini u otro revisor)

**Proyecto:** varios estados estacionarios en lodos activados (ASM1 y ASM3).
**Repositorio:** `luiscampozano/unsolved-problems`, carpeta `problems/activated-sludge-multistationarity/`.
**Autores previstos del paper:** Ing. Luis Campozano, MBA; Claude; Gemini.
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

### A. Unicidad (Lean 4 + Mathlib, sin `sorry`, solo axiomas estándar)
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

Los parámetros de B4 y B5 son **físicamente implausibles** (b_H endógeno 1,89 y 2,37; μ_A 3,57). El resultado
matemático es correcto; su relevancia de planta es baja.

### C. Evidencia numérica (no son pruebas)
| # | Afirmación | Script |
|---|---|---|
| C1 | ASM1 completo, un tanque, afluente BSM1: 300 combinaciones (kLa y OD fijos), un solo estado | `fase3_random_starts.py`, `fase3_do_fijo.py` |
| C2 | Planta BSM1 completa (2 anóxicos + 3 aerobios): 120 combinaciones, un solo estado; reproduce el estado de referencia | `fase3_bsm1_*.py` |
| C3 | ASM3 completo, afluente típico: 30/30 un solo estado; afluente particulado estéril: biestable | `fase4_asm3_full.py` |
| C4 | L2.1 sin amonificación instantánea (N exacto): sin multiplicidad (17.791 casos + búsqueda adversarial) | `fase2_L21_Nexacto.py`, `fase2_L21_adversarial.py` |
| C5 | L2.3 con caja realista (b_H endógeno ≤ 0,6): la búsqueda adversarial no logra romper la monotonía de G | `fase2_L23_adversarial.py caja` |
| C6 | L2.3 con siembra (X_H,in 0,5–60 mg/L): sin multiplicidad en 6.000 casos de la caja amplia ni en la búsqueda adversarial (caja realista y amplia); sin siembra la misma caja amplia sí la tiene | `fase5_siembra_L23.py` |
| C7 | La siembra no siempre basta sin S_S suficiente: un caso extremo es biestable hasta X_H,in ≈ 19 mg/L | `fase5_siembra_caso.py` |
| C8 | Dos "histéresis" numéricas eran transitorios lentos cerca del umbral de nitrificación | `fase3_diag.py`, `fase3_do_diag.py` |
| C9 | ASM3 aerobio + nitrificantes + N con kLa fijo: **contraejemplo a la unicidad** en ASM3 completo (dos estados estables y una silla, Newton + autovalores numéricos; también con procesos anóxicos y N de ASM3 por defecto), pero con X_S ≈ 21 g/L y afluente casi todo particulado; desaparece con X_H,in = 10 mg/L | `fase6_asm3_kla_full.py 92.4` (`ASM3_COMPLETO=1`, `XHIN=…`), `fase6_asm3_kla_verifica.py` |
| C10 | Mismo modelo en caja plausible (parámetros ×e^{±0,5}, TRS 3–30 d, sólidos ≤ 8 g/L): 1.366 casos sin biestabilidad para kLa 5–400 d⁻¹ (contando el estado sin nitrificantes no invadible); 3 búsquedas adversariales: q(O) siempre creciente (pendiente log-log mínima +0,025). En caja amplia: 2/1.308 biestables, ambos con sólidos > 12 g/L | `fase6_asm3_kla_estados.py`, `fase6_asm3_kla_plaus.py`, `fase6_asm3_kla_q.py` |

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
8. **Abierto sin prueba formal:** unicidad con siembra + desnitrificación simultánea (C6); amonificación exacta en
   L2.1/L2.4 (C4: F(r) no monótona en 58 casos, el argumento de Lean no se traslada); ASM3 + nitrificantes con kLa
   fijo en caja plausible (C10). Si encuentras un contraejemplo con lodo realista, es el hallazgo más valioso.
9. **Reducción de F6** (`fase6_asm3_kla.py`): el balance de N no incluye i_N,SS ni i_N,XS; por eso el contraejemplo
   se verifica también en ASM3 completo con esos valores (C9).
10. **Novedad.** Revisa especialmente los trabajos de la sección 6.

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
