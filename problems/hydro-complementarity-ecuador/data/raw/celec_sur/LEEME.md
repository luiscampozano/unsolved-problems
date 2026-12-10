# Datos públicos de CELEC Sur (página "Gráficas de Producción CELEC SUR")

Fuente: https://generacioncsr.celec.gob.ec/graficasproduccion/ (citada como ref. 52 por Sterl et al. 2026).
Descarga: `scripts/f6a_celec_sur.py` (GitHub Actions; el servicio usa el puerto 8443). Uso autorizado por Luis (2026-12-10).
Nada de esto viene de DataLab Ec ni de sus simuladores.

Archivos (JSON crudo tal como responde el servicio):
- `ener_<central>_<año>_<mes>.json`: energía diaria (MWh/día) de maz=Mazar, mol=Paute-Molino, sop=Sopladora, msf=Minas San Francisco, csr=total CELEC Sur. Validada contra CENACE (v03: 0,1–1,1 %).
- `dia_<mrid>_<año>_<mes>.json`: promedios diarios de un punto de medición.
- `cuenca_dia_<año>_<mes>.json`: caudal diario "por cuenca" que publica la página.
- `crudo_semana_<mrid>.json`: valores horarios de una semana (1–8 nov 2024) para identificar cada punto.

Identificación de los puntos (deducida de los valores; SUPUESTO hasta confirmarla con la página):
| mrid | variable | indicio |
|---|---|---|
| 30538 | caudal afluente Mazar (m³/s) | ~20 m³/s en nov 2024, como CENACE |
| 30031 | cota Mazar (msnm) | 2.115 m, como la tabla de cotas de CENACE |
| 24811 | caudal en Paute-Molino (¿turbinado?) | varía 6–67 m³/s con el despacho |
| 24812 | caudal (¿ingreso a Amaluza?) | 23–45 m³/s |
| 24019 | cota Amaluza (msnm) | 1.982 m |
| 90537 | caudal Sopladora (turbinado) | 0–71 m³/s |
| 90919 | nivel en Sopladora (msnm) | 1.315 m |
| 650538 | caudal Minas San Francisco | ~10 m³/s |
| 650919 | nivel toma Minas San Francisco (msnm) | 787 m |
| 30503, 44822, 90503, 650503 | unidades en operación | enteros 0–7 |
