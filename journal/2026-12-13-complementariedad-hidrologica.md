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
