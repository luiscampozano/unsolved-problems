# Fórmula general + factor de corrección por planta

Script: `scripts/07_general_plus_correction.py` · Resultados: `results/07_general_plus_correction.json`
Fecha: 2 dic. 2026 · Autor: Ing. Luis Campozano, MBA · Análisis: claude-opus-5-5 · Pendiente: revisión independiente de Gemini Hydrogen

## Pregunta

Una planta usa una fórmula general ajustada con **otras** empresas y la corrige con k muestras propias.
¿Cuánto baja el error y cuántas muestras necesita?

## Fórmula

Ajustada con las 597 muestras (108 empresas, cloro libre, pruebas SDS del ICR):

```
THM (µg/L) = 2,68 · TOC^0,377 · UV254^0,129 · Cl2^0,302 · t^0,104 · T^0,467 · pH^0,551 · (Br + 0,01)^0,024 · F_planta · exp(V/2)
```

TOC mg/L, UV254 1/cm, dosis de cloro mg/L, t h, T °C, Br mg/L (2,68 = e^0,986).

Factor de la planta, con k muestras propias y r_i = ln(THM medido / THM de la fórmula general):

```
F_planta = exp( Σ r_i / (k + λ) ),   λ = s²_dentro / s²_entre ≈ 0,36
V = s²_dentro · (1 + 1/(k + λ))      (con k = 0: V = s²_dentro + s²_entre; s²_dentro ≈ 0,078, s²_entre ≈ 0,218)
```

El denominador `k + λ` "encoge" el factor hacia 1 cuando hay pocas muestras (estimador BLUP / Bayes empírico).
Con muchas muestras se vuelve el promedio simple. En las 60 empresas evaluadas, F va de 0,69 (p10) a 1,64 (p90).

## Validación

Siempre fuera de muestra: la fórmula general se ajusta **sin** la empresa evaluada, y λ también.
Empresas con ≥ 5 muestras (60 empresas). IC 95 % por bootstrap de empresas (2 000 réplicas).

**A. Muestras de calibración al azar** (476 muestras de prueba, 50 sorteos por caso):

| k muestras propias | RMSE corregido (µg/L) | Cambio vs. sin corregir (IC 95 %) | RMSE con promedio simple |
| --- | --- | --- | --- |
| 0 | 21,7 | — | 21,7 |
| 1 | 16,8 | −21 % (−37 a −5) | 19,8 (IC −25 % a +13 %) |
| 2 | 15,5 | −28 % (−42 a −13) | 16,5 |
| 3 | 14,9 | −30 % (−45 a −16) | 15,4 |
| 4 | 14,6 | −32 % (−46 a −18) | 14,9 |

**B. Cronológica, la más realista** (calibra con las primeras k muestras y predice las posteriores a la 5.ª; 236 muestras de prueba):

| k | RMSE (µg/L) | Cambio vs. k = 0 (IC 95 %) |
| --- | --- | --- |
| 0 | 20,4 | — |
| 1 | 18,4 | −10 % (−25 a +7) |
| 2 | 17,3 | −15 % (−30 a +1) |
| 3 | 16,5 | −19 % (−32 a −3) |
| 4 | 15,6 | −23 % (−36 a −9) |

## Lectura

- La corrección por planta funciona: con 3–4 muestras propias el error baja entre 20 % y 30 %.
- El factor "encogido" evita el problema del paper v1 (calibrar con 1 muestra empeoraba): con 1 muestra ya no empeora.
- Con muestras de una sola temporada para predecir otras, 1–2 muestras no bastan con seguridad estadística;
  la recomendación práctica es **al menos 3–4 muestras repartidas en el año**.
- Queda un error de unos 15 µg/L que ni la corrección elimina: variación dentro de cada planta (estaciones, operación).

## Límites

Mismos datos del ICR (EE. UU., 1997–1998, pruebas SDS). Solo 60 empresas tienen ≥ 5 muestras.
La fórmula general es log-lineal de 7 variables; no se probó la corrección sobre HGBR.
Una empresa tiene F = 0,03 (valor atípico, posible problema de datos); no se excluyó.
