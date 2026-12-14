# Guía para la auditoría independiente — complementariedad hidrológica Amazonía–Pacífico (Ecuador)

**Autor del trabajo:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090).
**Asistente de análisis:** Claude (Anthropic). **Auditor:** Gemini Hydrogen (Google), independiente.
**Versión de la guía:** 2026-12-13 (v2, con las correcciones de la auditoría de Gemini Hydrogen; ver `RESPUESTA-AUDITORIA.md` para la tabla antes/después). Repositorio: `luiscampozano/unsolved-problems`, carpeta `problems/hydro-complementarity-ecuador/`.

**Entrega:** un informe en **Markdown**, con el formato de la sección 8. El objetivo es encontrar errores, no confirmar; un hallazgo que rompa una afirmación vale más que diez confirmaciones.

---

## 1. Las tres preguntas y la respuesta corta

| Pregunta | Respuesta del trabajo |
|---|---|
| 1. ¿Cuánto se compensan las vertientes, mes a mes y en años secos? | Casi nada. No son opuestas; el Pacífico cubre en promedio 4–7 % del faltante amazónico (mediana 0 %), y ~1 % en 2024. |
| 2. ¿Qué tan correlacionadas están las sequías entre cuencas y con ENSO? | Muy correlacionadas dentro de la Amazonía (Paute, Coca, Agoyán) y con el Pacífico **sur**; el Pacífico **norte** es casi independiente. ENSO explica poco la variación mensual (|r| ≤ 0,25 en la Amazonía); sí pesa Niño 1+2 en el Pacífico norte (r ≈ 0,6). |
| 3. ¿Cuánta capacidad para cubrir un año como 2024? | Principales centrales amazónicas (Paute, Coca Codo, Agoyán–San Francisco), meta ≥ 90 % de los meses: 200–420 MW firmes; como piso, 370–790 MW eólicos o 550–1.120 MW de mezcla 50/50 solar-eólica en los mejores sitios. |

## 2. Reglas del trabajo que el auditor debe verificar que se cumplieron

1. **Solo datos públicos.** No se usó ningún modelo, calibración ni dato de DataLab Ec ni de sus simuladores, ni informes privados. Si el auditor encuentra algo que parezca venir de ahí, es un hallazgo crítico.
2. **Ningún número sin script.** Toda cifra de esta guía sale de un script en `scripts/` y queda en un archivo de `results/`.
3. **Pre-registro.** Las reglas de cada fase (métricas, umbrales, períodos de calibración y validación) se escribieron en el diario **antes** de correr. Los cambios posteriores están declarados como "revisión" con su motivo. Diarios: `journal/2026-12-10-complementariedad-hidrologica.md` y `journal/2026-12-12-complementariedad-hidrologica.md` (la hora de cada pre-registro está en el commit).
4. **Separación calculado / supuesto / hipotético** (ver `REVIEW.md`).

## 3. Datos y cómo conseguirlos

| Fuente | Qué aporta | Dónde está |
|---|---|---|
| CENACE, informes anuales y operativos 2012–2025 | Caudal mensual por central, energía, cotas | Texto en `data/raw/cenace/txt/`; PDF en el Release `datos-cenace` del repo |
| CELEC, páginas públicas "Gráficas de Producción" (CELEC Sur y toda la corporación) | Caudal, cota y energía **diarios** de Mazar, Molino, Sopladora, Minas SF, Coca Codo, Agoyán, Manduriacu, 2010–2026 | JSON crudos en `data/raw/celec_sur/` y `data/raw/celec/` (ver `LEEME.md` de cada carpeta: identificador de cada punto) |
| INAMHI, anuarios hidrológicos oficiales 1963–2016 | Caudal mensual de 183 estaciones 1994–2013 (los anteriores son escaneados y no se usan) | Catálogo con SHA-256 en `data/raw/inamhi/catalogo.csv`; se bajan con `f7a` |
| Sterl et al. 2026 (Nature Water), insumos REVUB, doi:10.5281/zenodo.18268875 | Perfiles horarios solar/eólico del "mejor sitio" (MSR), caudales 2011–2024 | `data/raw/zenodo_revub/` |
| NOAA CPC | ONI, Niño 1+2 | `data/raw/noaa/` |
| NASA POWER, GloFAS v4, CHIRPS, HydroBASINS | Radiación y viento por celda; caudal simulado; lluvia | `data/raw/...` y scripts f3, f5 |

Notas:
- El servicio de CELEC usa el puerto 8443, que no responde desde todos los entornos; por eso las descargas `f6a` y `f6e` corrieron en GitHub Actions. Los JSON crudos ya están en el repo: **no hace falta volver a bajarlos** para auditar.
- Los identificadores de los puntos de Coca Codo, Agoyán y Manduriacu salen de los títulos de las gráficas en el código público de la página de CELEC (no son deducidos). Los de CELEC Sur se dedujeron y luego quedaron confirmados por esa misma página (por ejemplo, 24811 = "Caudal Amaluza").

## 4. Cómo reproducir (orden)

Entorno: Python 3.11+, `pip install -r requirements.txt`; `poppler-utils` (pdftotext) para `f7`. Para `f3d` hace falta el shapefile HydroBASINS nivel 10 de Sudamérica (ruta como argumento).

1. Digitalización CENACE: `f1a` → `f1b` → `f1c` → `f1d` → `f1e` → `f1f`.
2. CELEC: `f6b` → `f6c` → `f6d` → `f6f`.
3. INAMHI: `f7a` (baja y verifica SHA-256) → `f7b` → `f7c`.
4. Complementariedad e índices: `f4a` → `f4c` → `f4d` (y `f3*`, `f4b` para GloFAS/CHIRPS, opcional).
5. Gemelos y MW: `f8a` → `f8b` → `f8c` → `f9a` → `f9a v2` → `f9b` → `f9c` → `f9e` → `f11`.
6. Robustez: `f10_robustez.py`.

Los resultados de F6f, F9 y F10 se regeneraron desde cero el 2026-12-10 y 2026-12-12 y salieron idénticos (md5).

## 5. Afirmaciones a verificar

Cada fila: qué se afirma, cifra, archivo de resultado y script. "IC" = intervalo de confianza del 90 % por bootstrap de años.

### A. Las vertientes no son opuestas (pregunta 1)
| # | Afirmación | Cifra | Archivo | Script |
|---|---|---|---|---|
| A1 | Caudales mensuales Amazonía–Pacífico con correlación cercana a cero o positiva, no negativa | r crudo −0,16 a +0,39 (CENACE 2012–2025); **v2: −0,03 a +0,48** tras quitar los ceros previos a la operación (R1b) | `f4a_pares.csv` | f4a |
| A2 | Segunda muestra independiente: igual | r crudo +0,03 a +0,69 (INAMHI 1994–2013) | `f7c_pares.csv` | f7c |

### B. Sequías conjuntas (pregunta 2)
| # | Afirmación | Cifra | Archivo | Script |
|---|---|---|---|---|
| B1 | Paute y Jubones (Pacífico sur) se secan juntos | r anomalías 0,70 (IC 0,60–0,79); P(sequía conjunta) 0,50 (0,24–0,77) frente a 0,20 si fueran independientes (v2) | `f7c_pares.csv` | f7c |
| B2 | Mazar y Minas San Francisco, diario 2018–2026 | r anomalías 0,83 (0,79–0,86); P 0,66 (0,61–0,73) | `f6d_mazar_minas.csv` | f6d |
| B3 | Coca Codo y Mazar, diario 2016–2026 | r 0,57 (0,51–0,62); P 0,53 (0,46–0,59) | `f6f_pares.csv` | f6f |
| B4 | Coca y Manduriacu (Pacífico norte): casi independientes | r 0,19 (0,11–0,26); P 0,32 | `f6f_pares.csv` | f6f |
| B5 | Pacífico norte ligado a Niño 1+2; Amazonía poco ligada a ENSO | Quevedo × Niño 1+2 r 0,63; Paute × ONI −0,25; Coca, Agoyán, Mazar |r| ≤ 0,21 (2016–2026) | `f7c_enso.csv`, `f9e_enso_celec.csv` | f7c, f9e |
| B6 | Afluentes altos del Coca también se secaban con el Paute en 1994–2013 | r anomalías 0,22–0,42; P 0,30–0,50 (v2) | `f9e_pares_inamhi.csv` | f9e |
| B7 | Robustez: quitar cualquier año no cambia B2–B4 | rangos jackknife en `f10b_jackknife.csv` | `f10b_jackknife.csv` | f10 |

### C. Compensación (pregunta 1, en agua y en energía)
| # | Afirmación | Cifra | Archivo | Script |
|---|---|---|---|---|
| C1 | En meses de déficit amazónico fuerte, el Pacífico cubre poco (agua ponderada por MW) | media 6,4 % (mediana 0 %) en déficit fuerte A < 0,7; techo teórico 26 % (v2) | `f4c_resumen.csv` | f4c |
| C2 | Minas SF cubre una parte mínima del déficit de Paute en energía | 3 %; 2024: 5 GWh frente a 2.031 | `f8c_compensacion_energia.csv` | f8c |
| C3 | Minas SF + Manduriacu frente al déficit amazónico completo | 4,0–7,0 % frente al déficit corregido; 0,6–1,0 % en 2024 (v2) | `f12_compensacion_pacifico.csv` | f12 |

### D. Gemelos caudal → energía
| # | Afirmación | Cifra | Archivo | Script |
|---|---|---|---|---|
| D1 | Complejo Paute, gemelo diario con tope efectivo | Qc 105 m³/s; error mensual mediano de validación 6,8 % (2022–2025) | `f8a_validacion.csv` | f8a |
| D2 | Agoyán | Qc 90 m³/s; validación 6,2 % | `f9a_validacion.csv` | f9a |
| D3 | Coca Codo **no pasa** (cambio de régimen de la planta desde 2022 y paradas no hidrológicas en 2021 y 2025) | validación 18,6 % (original) y 14,6 % (revisión F9a-2) | `f9a_validacion*.csv` | f9a |
| D4 | En meses secos la relación energía/caudal de Coca es estable antes y después de 2022 | media 3,93 (2016–2021, 6 meses) y 3,81 MW por m³/s (2022+, 9 meses) | `f10d_coca_meses_secos.csv` | f10 |

### E. Capacidad (pregunta 3) — cifras v2 (F12: con San Francisco y bandas Qc ±20 %)
| # | Afirmación | Cifra v2 | Archivo | Script |
|---|---|---|---|---|
| E1v2 | Déficit 2024 de las principales centrales amazónicas | 2.028–3.403 GWh; con energía observada + San Francisco: 2.533 GWh | `f12_rango_final.csv` | f12 |
| E3v2 | MW ≥ 90 % / ≥ 95 % de los meses | firme 203–419 / 384–595; eólico MSR (piso) 369–792 / 757–1.046; mezcla MSR (piso) 548–1.119 / 1.066–1.480; solar MSR (piso) 1.000–2.071 / 1.827–2.572 | `f12_rango_final.csv` | f12 |
| E4v2 | Cobertura 2024 | 500+500 MW: 66–82 %; 1.000+1.000 MW: 89–100 % | `f12_rango_final.csv` | f12 |
| F1v2 | Racionamiento / déficit corregido | 2024: 0,57–0,95; 2023: 0,09–0,11 | salida de f12 | f12 |

Cifras de la versión 1 (sin San Francisco, sin bandas), conservadas como historial:
| # | Afirmación | Cifra | Archivo | Script |
|---|---|---|---|---|
| E1 | Déficit amazónico 2024 (Paute + Coca + Agoyán) frente a la mediana mensual 2017–2025 | 2.304–2.975 GWh (dos supuestos para Coca) | `f9b_resumen.csv`, `f9b_deficit_mensual.csv` | f9b |
| E2 | Verificación sin modelo con energía observada | 2.400 GWh, dentro del rango | `f10c_deficit_observado.csv` | f10 |
| E3 | MW para cubrir ≥ 90 % / ≥ 95 % de los meses | firme 297–331 / 430–499; eólico MSR 512–635 / 804–911; mezcla 50/50 MSR 729–892 / 1.161–1.288; solar MSR 1.283–1.598 / 2.045–2.221 | `f9b_resumen.csv` | f9b |
| E4 | Cobertura de 2024 | 500+500 MW mezcla: 72–82 %; 1.000+1.000 MW: 91–100 % | `f9b_resumen.csv` | f9b |
| E5 | Robustez frente a la definición de "normal" | cambio máximo 16 % en P90 (media vs mediana; referencia 2017–2023 vs 2017–2025) | `f10a_mw_sensibilidad.csv` | f10 |
| E6 | Solo Complejo Paute (fase anterior) | 240 / 418 MW firmes; mezcla 612 / 1.083 MW | `f8b_*.csv` | f8b |

### F. Demanda y racionamientos
| # | Afirmación | Cifra | Archivo | Script |
|---|---|---|---|---|
| F1 | Racionamiento oficial (CENACE, texto del informe anual) frente al déficit amazónico | 2024: 1.923 GWh = 65–83 % del déficit; 2023: 130 GWh = 10 % | `f11_racionamiento.csv` | f11 |
| F2 | Estimación propia del racionamiento 2024 con la demanda mensual | 2.376 GWh (+24 % frente al oficial; sesgo por exportaciones incluidas en 2023) | salida de f11 | f11 |
| F3 | Capacidad firme como fracción de la demanda | P90 ≈ 9–10 % de la demanda media servida 2024 (3.392 MW) | `f11_racionamiento.csv` | f11 |

## 6. Revisiones declaradas después de ver datos (revisar que estén justificadas)

| Fase | Cambio | Motivo declarado |
|---|---|---|
| F2 v2–v6 | De gemelo anual a mensual y luego diario con tope diario | El vertimiento en días húmedos no se ve en promedios mensuales |
| F2 v3 | Excluir Paute ≤ 2016 | Sopladora entró a mitad de 2016 (fe de erratas) |
| F3 | Regla de selección de celda GloFAS (máxima r, sin celdas de borde) | La regla v1 elegía una celda de borde |
| F8a-2 | Un solo término con Qc efectivo (en vez de mínimos cuadrados con dos términos) | El ajuste libre daba coeficientes negativos; NNLS empeoraba |
| F8b | Sensibilidad con perfiles MSR | NASA POWER no sirve para viento en los Andes (Villonaco 0,05 frente a ~0,51 real) |
| F9a-2 | Excluir meses de Coca con < 400 MW y caudal ≥ 200 m³/s | Paradas por erosión/sedimentos; la regla pre-registrada no las captaba |
| F9b | Coca como potencial hidrológico con dos supuestos en vez de gemelo | El gemelo de Coca no pasó su puerta |

## 7. Preguntas que la auditoría debería intentar romper

1. **Estacionalidad compartida.** ¿Las correlaciones positivas se deben solo a que las dos vertientes tienen su estación seca en meses parecidos? (Las "anomalías" quitan el ciclo estacional; verificar cómo se calculan.)
2. **Pocos años.** El bootstrap por años con 8–16 años ¿da intervalos demasiado estrechos? ¿El jackknife de F10b es suficiente?
3. **Definición de déficit.** ¿Medir contra la mediana del mes calendario sesga los MW? ¿Otro período de referencia o el uso de la demanda real cambiaría el orden de magnitud?
4. **Tope efectivo Qc.** ¿Qc = 105 m³/s (Paute) y 90 m³/s (Agoyán) son físicos o artefactos del despacho? ¿Qué pasa con los MW si Qc cambia ±20 %?
5. **Coca Codo.** ¿Los dos supuestos (4,58 MW por m³/s con tope 145, y 6,76 con tope 222) acotan de verdad el déficit hidrológico? ¿Es correcta la lectura de "cambio de régimen" desde 2022?
6. **Identificación de puntos CELEC.** ¿24811 es el caudal que llega a Molino/Amaluza? ¿100037 es caudal del río en la captación de Coca Codo y no caudal turbinado?
7. **Perfiles MSR.** No varían de un año a otro dentro de cada año disponible de Sterl 2026; ¿se subestima el riesgo de que el viento también falle en un año seco?
8. **Sistema incompleto.** Sin Daule-Peripa y con demanda solo mensual (F11; la definición publicada por CENACE cambia entre años), ¿se puede hablar de "sistema"? ¿Cambia la conclusión de que el Pacífico no compensa?
9. **Extracción de PDF.** Elegir 10 valores al azar de `cenace_caudal_mensual.csv` y 10 de `inamhi_caudal_mensual.csv` y compararlos con el PDF original (la página está registrada).
10. **Privacidad.** Confirmar que no hay rastros de DataLab Ec, de sus simuladores ni de informes de auditoría a empresas.

## 8. Formato del informe que se pide (Markdown)

```
# Auditoría — complementariedad hidrológica (Gemini Hydrogen, fecha)
## Resumen (5 líneas)
## Reproducción: qué scripts corrí, en qué entorno, qué salió distinto
## Afirmaciones: tabla con #, veredicto (Confirmada / Confirmada con reservas / No reproducible / Errónea), evidencia
## Hallazgos: cada uno con severidad (Crítico / Mayor / Menor / Sugerencia), archivo y línea, y cómo corregir
## Respuesta a las 10 preguntas de la sección 7
## Qué no pude revisar y por qué
```
