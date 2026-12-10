# Datos públicos de "Gráficas de Producción CELEC" (toda la corporación)

Fuente: https://generacioncsr.celec.gob.ec/graficasproduccionCELEC/index.html (servicio ORDS público, puerto 8443).
Descarga: `scripts/f6e_celec_coca_agoyan_manduriacu.py` (GitHub Actions, 2026-12-10). Nada viene de DataLab Ec.

Identificadores tomados del código público de la página (títulos de sus gráficas), no deducidos:
| mrid | variable |
|---|---|
| 100037 | Caudal Coca Codo Sinclair (m³/s) |
| 100540 | Cota Coca Codo Sinclair |
| 100503 | Unidades Coca Codo Sinclair |
| 140537 / 140031 / 140503 | Caudal / cota / unidades Agoyán |
| 110537 / 110031 / 110503 | Caudal / cota / unidades Manduriacu |

Archivos: `dia_<mrid>_<año>_<mes>.json` (promedios diarios), `ener_<ccs|ago|man>_<año>_<mes>.json` (MWh/día), `crudo_semana_<mrid>.json`.
Validación: media mensual del caudal de Coca Codo frente a CENACE 2017–2023: mediana |dif| 0,2 % en 84 meses (results/f6f_validacion_coca.csv); media 2024 = 275,1 m³/s frente a 274,88 del informe anual CENACE 2024.
