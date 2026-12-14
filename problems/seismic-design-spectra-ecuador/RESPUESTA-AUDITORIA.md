# Respuesta a la auditoría de Gemini Hydrogen (2026-12-13)

**Informe:** [`AUDITORIA-GEMINI.pdf`](AUDITORIA-GEMINI.pdf).
**Resultado:** de 20 afirmaciones evaluadas, 17 son correctas (85 %), 2 dudosas y 1 incorrecta.
Gemini no pudo correr `reproducir.sh`, porque le faltaba disco para instalar ObsPy y OpenQuake. Sí corrió las validaciones (TODO OK), cotejó los números contra los resultados, comprobó los 11 DOI e hizo 3 pruebas de sabotaje; el sistema detectó las 3.

| Punto | Calificación | Respuesta y cambio |
|---|---|---|
| 4. Falta la rama ascendente T ≤ T0 | Incorrecta | **Aceptado en parte.** La NEC (sección 3.3.1) restringe esa rama "únicamente para evaluar la respuesta de los modos de vibración diferentes al modo fundamental". Por eso el análisis principal mantiene el techo plano, pero ahora lo dice y lo mide. **Cambios:** opción `rama_t0` en `src/nec.py`; prueba nueva en `v01` (Sa(0,05 s) = 0,8259 g para OTAV, igual al 0,826 que calculó el auditor); sensibilidad `scripts/f3b_sensibilidad_t0.py` y su comprobación en `reproducir.sh`. **Efecto:** el espectro de diseño baja hasta un 36 % en 0,05–0,1 s; el máximo de R y la fracción de superaciones no cambian. Se añadió al paper (ES/EN) |
| 15. Ranking cortical | Dudosa | **Aceptado.** La tabla del paper marca el ranking cortical con una nota: con 5 registros de 4 sismos no es concluyente y se muestra solo como referencia. Sobre `z1pt0 = −999`: en OpenQuake, un valor negativo hace que el modelo lo estime a partir del Vs30. Queda documentado |
| 16. "Sobreestiman 4 a 18 veces" | Dudosa | **Aceptado.** El paper ahora dice explícitamente que los factores 4–18 describen la estación IU.OTAV (trasarco, 3.533 m, Vs30 por pendiente) y no son un ajuste regional. Lo que se sostiene es la **dirección** (sobreestimación), que coincide con evidencia independiente |
| 3.3 Bandas en F1b | Detalle | **Corregido.** F1b ahora pide la misma banda que F1 aceptó (`r.banda`). Los 136 registros son HN, así que no cambia nada. Además se añadieron reintentos ante errores temporales de IRIS (502/503/504): en una corrida intermedia, un 502 en un registro no verificable de ZUMB alteró una fila. Con los reintentos, F1b vuelve a correr con resultado **idéntico** al original |
| 3.3 Tolerancia [0,7; 1,4] | Información | Según el auditor, entrarían 3 registros más de OTAV (51 en total), ninguno de la red EC, y el M máximo seguiría en 6,2. No cambia ninguna conclusión. Queda registrado |
| 3.5 Parámetros no declarados | Detalle | **Documentados** en el diario (9.9): `ok.sum() ≥ 3` por GMPE y periodo; `ztor = max(0, prof − 30)` en subducción; `rvolc = 0`; llegada P estimada con 7 km/s. Ninguno se eligió después de ver resultados |
| 3.4 Youngs 1997 y Lin y Lee 2008 sin τ/φ separados | Información | Sin esa separación no hay término de evento para esos dos modelos. Su sesgo y su LLH se calculan con la σ total y no se ven afectados |
