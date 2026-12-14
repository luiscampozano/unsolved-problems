# Espectros de diseño de la NEC frente a los sismos registrados en el Ecuador

**Estado (2026-12-13):** todas las fases completas, **solo con datos públicos**. Auditada por Gemini Hydrogen: 17 afirmaciones correctas, 2 dudosas y 1 incorrecta, todas atendidas ([`AUDITORIA-GEMINI.pdf`](AUDITORIA-GEMINI.pdf), [`RESPUESTA-AUDITORIA.md`](RESPUESTA-AUDITORIA.md)). Listo para publicar. Revisión interna en [`REVIEW.md`](REVIEW.md); diario en [`journal/2026-12-12-sismica-nec.md`](../../journal/2026-12-12-sismica-nec.md).

## Problema

¿Los espectros de diseño de la NEC-SE-DS (2015, vigente) y las GMPE de su mapa reproducen los movimientos del suelo registrados en el Ecuador?

## Resultados

Cada número sale de un script de esta carpeta.

| Fase | Script | Resultado |
|---|---|---|
| F0 | `scripts/f0_descarga_iris.py`, `f0_vs30_pendiente.py`, `src/nec.py` | 145 acelerogramas públicos (IRIS) de sismos M ≥ 5, 2012–2026. NEC-15 en código: la copia del MIT de 2026 es idéntica, así que la vigente sigue siendo la de 2015. Vs30 por pendiente |
| F1 | `scripts/f1_procesar.py`, `validacion/v01_v02_pruebas.py` | 136 registros aceptados. Espectros RotD50 con Nigam–Jennings, validados (TODO OK) |
| F1b | `scripts/f1b_control_sensores.py` | **Los metadatos de los acelerógrafos de la red EC en IRIS no coinciden con los sismómetros de la misma estación** (razones de 0,2 a 6). Solo 48 registros verificables (IU.OTAV y CM.TUM), con M ≤ 6,2 |
| F3 S1 | `scripts/f3_analisis.py` | Ningún registro verificable supera la NEC (máximo 0,64 %). Es esperable: no hay datos públicos de campo cercano |
| F3 S3 | ídem | Las GMPE del mapa de la NEC sobreestiman estos registros de 4 a 18 veces (Youngs 1997, Zhao 2006, McVerry, Lin y Lee); AB2003 subestima. La mejor de interfase es BC Hydro (sesgo −0,39); la mejor de intraplaca, Montalva 2017. Limitación: una sola estación |
| F3 S2 | ídem | Sa(0,1)/PGA observado: costa 1,33 y sierra 1,20. Estos datos no sostienen que la costa tenga un η menor (NEC: 1,80 frente a 2,48) |
| F3 S5 | ídem | En los periodos de edificios de acero, ningún registro verificable exigió ductilidad |

## Reproducir

`./reproducir.sh` corre todo desde cero y debe terminar en TODO OK.

## Reglas

- Solo datos públicos.
- Pre-registro en el diario, con commit anterior al procesamiento.
- Ningún dato de auditorías privadas.
- La norma no se incluye: solo sus fórmulas y tablas, con la cita.

**Autor:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090). La contribución de Claude y Gemini Hydrogen se declara en el paper.
