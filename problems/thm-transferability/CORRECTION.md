# Fórmula general + factor de corrección por planta (v2)

Script: `scripts/07_general_plus_correction.py` · Resultados: `results/07_general_plus_correction.json`
Revisión independiente (Gemini Hydrogen): v1 `review/gemini_review_07.md` (CORRECTO CON OBSERVACIONES), v2 `review/gemini_review_07_v2.md` (CORRECTO, reproducción exacta)
Fecha: 2 dic. 2026 · Autor: Ing. Luis Campozano, MBA · Análisis: claude-opus-5-5

## Pregunta

Una planta usa una fórmula general ajustada con **otras** empresas y la corrige con k muestras propias.
¿Cuánto baja el error y cuántas muestras necesita?

## Fórmula

Ajustada con las 597 muestras (108 empresas, cloro libre, pruebas SDS del ICR):

```
THM_base (µg/L) = 2,68 · TOC^0,377 · UV254^0,129 · Cl2^0,302 · t^0,104 · T^0,467 · pH^0,551 · (Br + 0,01)^0,024
```

TOC en mg/L, UV254 en 1/cm, dosis de cloro en mg/L, t en h, T en °C. Br en mg/L, al que se le suma 0,01 mg/L
para poder usar el logaritmo cuando el bromuro no se detecta. 2,68 = e^0,986.

Factor de la planta, con k muestras propias y r_i = ln(THM medido / THM_base):

```
F_planta   = exp( Σ r_i / (k + λ) )
THM_planta = THM_base · F_planta · exp(V/2)
V = s²_dentro · (1 + 1/(k + λ))          (sin muestras, k = 0: V = s²_dentro + s²_entre)
```

Con todos los datos, a nivel de planta: s²_dentro = 0,070, s²_entre = 0,226 y λ = 0,31. λ depende de qué empresas
se incluyan: va de 0,27 a 0,32 con todas y de 0,58 a 0,85 si se excluye la empresa atípica (ver Límites).
El denominador `k + λ` "encoge" el factor hacia 1 cuando hay pocas muestras (estimador BLUP / Bayes empírico).
Con muchas muestras, el factor se vuelve el promedio simple. En las plantas evaluadas, F va de 0,69 (p10) a 1,54 (p90).

## Validación

Siempre fuera de muestra: la fórmula general y λ se ajustan **sin ninguna planta de la empresa evaluada**.
El factor es por **planta** (ICRPWSID + ICRWTPID). Se evalúan las plantas con ≥ 5 muestras: 61 plantas de 43 empresas.
Los IC 95 % salen de un bootstrap de plantas (2 000 réplicas); los cambios porcentuales son puntuales.

**A. Calibración con muestras al azar** (333 muestras de prueba, 50 sorteos por caso):

| k muestras propias | RMSE con F encogido (µg/L) | Cambio vs. k = 0 (IC 95 %) | RMSE con promedio simple | Cambio promedio simple (IC 95 %) |
| --- | --- | --- | --- | --- |
| 0 | 18,6 | — | 18,6 | — |
| 1 | 14,5 | −22 % (−37 a −7) | 16,0 | −14 % (−31 a +3) |
| 2 | 13,8 | −26 % (−41 a −10) | 14,5 | −22 % (−39 a −5) |
| 3 | 13,4 | −28 % (−44 a −12) | 13,8 | −26 % (−43 a −9) |
| 4 | 13,0 | −30 % (−46 a −14) | 13,3 | −29 % (−45 a −12) |

**B. Calibración cronológica** (calibra con las primeras k muestras de la planta y predice de la 5.ª en adelante; 89 muestras de prueba):

| k | RMSE (µg/L) | Cambio vs. k = 0 (IC 95 %) |
| --- | --- | --- |
| 0 | 18,9 | — |
| 1 | 12,7 | −33 % (−47 a −15) |
| 2 | 11,6 | −38 % (−52 a −22) |
| 3 | 11,0 | −42 % (−55 a −26) |
| 4 | 11,0 | −42 % (−56 a −25) |

**C. Robustez** (cambio de RMSE con el factor encogido, k = 3):

| Variante | Unidades | Al azar | Cronológica |
| --- | --- | --- | --- |
| Principal (planta, NMIN 5) | 61 plantas | −28 % (−44 a −12) | −42 % (−55 a −26) |
| Planta, sin la empresa atípica | 61 plantas | −31 % (−48 a −10) | −44 % (−57 a −24) |
| Planta, NMIN 4 (KMAX 3) | 90 plantas | −28 % (−41 a −15) | −26 % (−45 a −5) |
| Planta, NMIN 6 | 28 plantas | −28 % (−54 a −3) | −46 % (−59 a −27) |
| Empresa, NMIN 5 (como v1) | 60 empresas | −31 % (−44 a −16) | −19 % (−33 a −3) |
| Empresa, sin la empresa atípica | 59 empresas | −27 % (−40 a −13) | −15 % (−30 a +1) |

## Lectura

- La corrección por planta funciona en todas las variantes: con 3 muestras propias el error baja entre 26 % y 46 %.
- El factor debe calcularse **por planta**, no por empresa. Con plantas, la mejora cronológica es mayor y más estable.
  Con empresas, el factor mezcla plantas con agua distinta y, sin la empresa atípica, k = 3 deja de ser significativo.
- Con 1–2 muestras, el factor encogido supera al promedio simple. El promedio simple con 1 muestra no mejora de forma
  significativa (su IC cruza cero), lo que explica lo observado en el paper v1.
- Recomendación práctica: **3 muestras por planta, repartidas en el año**. Con NMIN 4, una sola muestra cronológica
  no basta con seguridad estadística (−14 %, IC −33 a +5).
- En la revisión v2, Gemini probó solo agua superficial (55 plantas): con k = 3 el error baja 19 % al azar (IC −32 a −8)
  y 36 % en la variante cronológica (IC −47 a −22). También probó otras semillas, y el resultado se mantuvo.
- Queda un error de unos 11–15 µg/L que ninguna corrección quita: es la variación dentro de cada planta.

## Respuesta a la revisión de Gemini Hydrogen (v1 → v2)

| Observación | Gravedad | Cambio en v2 |
| --- | --- | --- |
| Signo invertido en la varianza del promedio simple | Alta | Corregido: `V = s²_dentro − s²_dentro/k`. Su sesgo pasa de +3,5 a ≈ 0 µg/L |
| Factor por empresa aunque se llame "por planta" | Media | Ahora la unidad es la planta. La fórmula general se ajusta sin ninguna planta de la empresa evaluada. Se reportan ambos niveles |
| k = 3 cronológico no robusto (nivel empresa) | Media | Conclusiones reescritas. A nivel de planta, k = 3 es significativo en las 4 variantes |
| `NMIN = 4` fallaba con `KMAX = 4` | Baja | Cada variante fija su KMAX (NMIN 4 → KMAX 3) |
| Orden no determinista y cambio reportado como media bootstrap | Baja | Unidades ordenadas, orden por SAMP_PER y EVENT_ID; el cambio reportado es el puntual |
| Leyenda incompleta (Br + 0,01, nivel de agrupación) | Baja | Corregida arriba |

## Límites

Mismos datos del ICR (EE. UU., 1997–1998, pruebas SDS de laboratorio). Solo 61 plantas tienen ≥ 5 muestras, y la
prueba cronológica usa 89 muestras. La fórmula general es log-lineal de 7 variables; no se probó la corrección sobre HGBR.
La empresa IL0195300960916082928 es atípica (THM de 1–2 µg/L con TOC de 1–2 mg/L y unos 5 mg/L de cloro): infla s²_entre
y baja λ, pero excluirla no cambia las conclusiones. Falta validar con agua de otra región, por ejemplo la del río Daule.
