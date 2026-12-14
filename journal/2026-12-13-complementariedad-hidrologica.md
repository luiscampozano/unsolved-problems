# Diario — complementariedad hidrológica (2026-12-13)

## Sesión 6 (18:56–22:56, 4 h autorizadas por Luis): correcciones por la auditoría de Gemini Hydrogen
Informe: problems/hydro-complementarity-ecuador/AUDITORIA-GEMINI-2026-12-13.md (guardado sin cambios).
Reglas pre-registradas ANTES de recalcular:
- R1 (hallazgo 3): en f4a, f7c y f9e(a) la sequía pasa a ser "caudal del mes por debajo del percentil 20 EMPÍRICO de su mes calendario" (calculado en la muestra común del par), igual en espíritu a f6d/f6f. Se agrega r de anomalías logarítmicas (log Q − media del log del mes). Se publican las tablas nuevas junto a las viejas (columna de diferencia) y se corrigen las afirmaciones que cambien.
- R2 (hallazgo 4): San Francisco (212 MW, aguas abajo de Agoyán, misma agua) se incluye como cascada: E_SF,mes = ρ · E_Agoyán,gemelo,mes, con ρ = mediana de la razón anual de energía San Francisco/Agoyán de CENACE en los años con ambos datos (2018, 2021–2025). Supuesto declarado.
- R3 (hallazgo 2): nuevo cálculo de MW (F12) con San Francisco y bandas de sensibilidad: Qc de Paute y de Agoyán a −20 % y +20 % (k re-ajustado con Qc fijo, calibración 2017–2021). Variante adicional del gemelo de Paute con el caudal NATURAL de entrada a Mazar (punto 30538) en vez del caudal en Amaluza (24811): misma forma, grilla Qc 80–300, calibración 2017–2021, validación 2022–2025; se reporta su error aunque no pase la puerta de 10 %. El resultado final de MW se da como rango que cubre todas las variantes que pasen su puerta, más la banda Qc ±20 %.
- R4 (hallazgo 1): los MW solar/eólico MSR se presentan como PISO (año renovable climatológico fijo, balance mensual sin restricciones horarias). Sin datos públicos multianuales no se corrige; se declara.
- R5 (hallazgos 5–6): C1 se precisa (media 6 % para A < 0,7; mediana 0 %); se justifica el k de F9a-2 como cota inferior observada; f1b registra la línea de la fila (no del final del bloque); f7b limpia el nombre de la estación.
- R1 hecho (f4a, f7c, f9e): sequía = percentil 20 empírico por mes calendario; nueva columna r_anom_log.
- R1b (nueva, encontrada al revisar R1, declarada aquí): la serie maestra (f1c) traía caudal 0 de REVUB en meses previos a la operación (Coca Codo ene–abr 2016; Minas SF ene–sep 2018). Se quitan (q ≤ 0 = sin dato). Re-corridos f1c, f4a, f4c, f4d, f6c.
- Resultados tras R1 + R1b:
  - f4a (CENACE): Amazonía × Minas SF r_anom 0,35–0,84 (antes 0,42–0,72), P 0,42–0,83; Amazonía × Daule-Peripa r_anom −0,04 a 0,08, P 0,28–0,54 (antes 0,00–0,14; IC inferiores 0,14–0,35). Daule no compensa: es casi independiente o levemente acompañante.
  - f7c (INAMHI): Paute × Jubones r_anom 0,70, P 0,50 (0,24–0,77) (antes 0,57); Pacífico norte P 0,21–0,33 con IC que incluyen 0,20.
  - f9e: afluentes altos del Coca P 0,30–0,50 (Cosanga pasa de 0,17 a 0,42).
  - f4c (C1): media FC en déficit fuerte (A < 0,7) 6,4 % (antes 5,8 %), mediana 0 %; en todos los meses con déficit la media baja de 43 % a 22 % (el 43 % estaba inflado por los ceros de Minas SF).
- R2 + R3 hechos (scripts/f12_mw_corregido.py):
  - ρ San Francisco/Agoyán = 1,292 (razones anuales 1,055 en 2018; 1,26–1,36 en 2021–2025).
  - Gemelos, validación 2022–2025: Paute Qc 84 / 105 / 126 → 8,5 / 6,5 / 7,1 % (los tres pasan: Qc mal identificado, de ahí la banda); Agoyán Qc 72 / 90 / 108 → 12,4 / 6,2 / 10,9 % (solo la base pasa: Qc bien identificado); Paute con caudal natural de entrada a Mazar → 17,3 % (NO pasa; fuera del rango final, como estaba pre-registrado). Nota: Paute base da 6,5 % aquí frente a 6,8 % en f8a por el manejo de la zona horaria (diferencia de redondeo señalada también por la auditoría).
  - RANGO FINAL (sistema Paute + Coca + Agoyán + San Francisco; Qc ±20 %; Coca obs/dis): déficit 2024 = 2.028–3.403 GWh; 2023 = 1.198–1.517. MW para ≥ 90 % / ≥ 95 % de los meses: firme 203–419 / 384–595; eólico MSR (piso) 369–792 / 757–1.046; mezcla 50/50 MSR (piso) 548–1.119 / 1.066–1.480; solar MSR (piso) 1.000–2.071 / 1.827–2.572. Cobertura 2024 con 500+500 MW: 66–82 %; con 1.000+1.000 MW: 89–100 %.
  - Controles: déficit 2024 con energía observada + San Francisco (ρ·Agoyán) = 2.533 GWh, dentro del rango; racionamiento 2024 = 0,57–0,95 del déficit corregido (2023: 0,09–0,11); Pacífico (Minas SF + Manduriacu) cubre 4,0–7,0 % (2024: 0,6–1,0 %).
- R5 hecho: f1b registraba la línea con +1 por cada salto de página (error acumulado de 15–44 líneas); corregido, muestra de 10 filas al azar → 10/10 apuntan a la fila con el valor. f7b: nombres de estación sin texto residual (0 nombres con "Area/Drenaje"). Valores de caudal idénticos en ambos (1.493 y 19.548 filas).
- RESPUESTA-AUDITORIA.md escrita (punto por punto, tabla antes/después). GUIA-AUDITORIA.md → v2 (cifras corregidas; v1 conservada como historial). REVIEW actualizado.
### Cierre de la sesión 6
- Reproducibilidad: 17 archivos de resultados afectados borrados y regenerados desde cero (f1b → f1c → f4a → f4c → f4d → f6c → f7b → f7c → f9e → f12): idénticos (md5).
- Pendiente: fig07 sigue siendo la versión 1 (sin San Francisco); se rehará con F12 al escribir el paper. Siguiente paso: paper ES/EN.

## Sesión 7 (22:52–02:52, 4 h autorizadas por Luis): paper ES/EN
- Paper en papers/complementariedad-hidrologica-ecuador/: paper.es.tex y paper.tex (8 páginas cada uno), PDFs Campozano_2026_complementariedad_hidrologica_Ecuador_ES.pdf y Campozano_2026_hydrological_complementarity_Ecuador_EN.pdf, figuras fig1–fig4 (ES/EN) generadas por make_figures.py desde results/.
- f12 ahora guarda results/f12_componentes_mensual.csv (energía por central y variante) para la figura 3; los demás resultados de f12 quedan idénticos (md5).
- Corrección encontrada al redactar: la afirmación A1 (r crudo CENACE) SÍ cambió con R1b: −0,03 a +0,48 (antes −0,16 a +0,39). RESPUESTA-AUDITORIA.md y GUIA-AUDITORIA.md corregidos.
- Citas verificadas: Sterl et al. 2026, Nature Water 4(5):571–585, doi:10.1038/s44221-026-00617-w (Crossref); dataset doi:10.5281/zenodo.18268875; 67,40 % hidroeléctrica en 2024 (informe anual CENACE 2024); 500 MW eólica + 500 MW solar y −90 % de demanda no atendida según la nota de la VUB sobre el estudio.
- No se tocó papers/README.md (la fila con el DOI la agrega la sesión que sube a Zenodo).
