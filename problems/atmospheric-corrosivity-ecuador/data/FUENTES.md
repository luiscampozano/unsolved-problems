# Fuentes de los datos de esta carpeta

## micat_ecuador_1993_94.csv
W. J. Quito Toro (1994), *Evaluación de la corrosión atmosférica en el Ecuador
dentro del marco del proyecto Mapa Iberoamericano de Corrosividad Atmosférica
(MICAT)*, tesis de grado, Ingeniería Mecánica, ESPOL.
<https://www.dspace.espol.edu.ec/bitstream/123456789/45552/1/T-28532%20QUITO%20TORO.pdf>

- Coordenadas y altura: págs. 34–37 de la tesis (grados-minutos-segundos
  convertidos a decimales; San Cristóbal se da como 0°54'S 89°36'W).
- Datos medioambientales y velocidades de corrosión: Tablas XII–XVI, págs.
  101–105 (serie 11, un año de exposición; tres probetas `p1..p3` y media
  `vm`, en µm/año). Período 1993–1994 (la tesis no da el mes exacto de inicio).
- T y HR: medias del período (datos INAMHI). TDH: horas con HR ≥ 80 % y
  T > 0 °C en el período, calculadas por el autor con termohigrógrafos.
- SO₂: método de sulfatación con dióxido de plomo; Cl⁻: candela húmeda (ISO 9225).
- `cat_acero_tesis`, `cat_zinc_tesis`: Tabla XVIII (pág. 115).
- `cat_ambiental_tesis`: Tabla XVII (pág. 110), clasificación con la ISO 9223:1992.
- Transcripción cotejada contra las imágenes de las páginas por Claude, 2026-12-09.
  En la pág. 101 la tesis escribe "17:24" (probeta 2 de 6 meses, Guayaquil):
  no se usa aquí (solo serie de un año).

## era5_invariantes.npz
ERA5 (Hersbach et al., 2020, doi:10.1002/qj.3803), espejo NSF NCAR (ds633.0) en
AWS (`nsf-ncar-era5`), campos invariantes LSM y Z. Generado por
`scripts/f1_invariantes.py`.

## otras_mediciones_ecuador.csv
Mediciones de un año sin depósitos numéricos de SO₂ y Cl⁻ (no sirven para la
prueba de la FDR; sí para contrastar categorías):
- Cadena, Quiroz, Aldás, Lascano, Valle (2014), Revista Politécnica (EPN) 33(2).
  <https://revistapolitecnica.epn.edu.ec/ojs2/index.php/revista_politecnica2/article/download/118/pdf/1666>
- Guerra-Mera et al. (2024), Case Stud. Chem. Environ. Eng. 9:100703,
  doi:10.1016/j.cscee.2024.100703, Tabla 5 (acero, tres réplicas en µm/a;
  OES-1, en el mar, no se incluye). HR media del área 92 %, T 24 °C (texto).

## micat_chico2017_tabla6.csv
Chico, de la Fuente, Díaz, Simancas, Morcillo (2017), *Annual Atmospheric
Corrosion of Carbon Steel Worldwide. An Integration of ISOCORRAG, ICP/UNECE and
MICAT Databases*, Materials 10:601, doi:10.3390/ma10060601, **Tabla 6** (datos
MICAT de otros países; 54 filas, 24 estaciones; las ecuatorianas M35–M39 no están).
Extraída de la versión HTML de MDPI con lectura automática (WebFetch) dos veces de
forma independiente (tabla completa; y filas M04, M10, M13, M18, M23, M27 por
separado): coinciden. **Cotejada celda por celda contra el XML de texto completo de Europe PMC (PMC5553418, Tabla 6) por `validacion/v03_chico_tabla6.py`: PASA (54 filas × 8 columnas).**
Los valores 2 (SO₂) y 1,5 (Cl) que se repiten parecen marcadores de "bajo el
límite de detección" [SUPUESTO]; M18 no tiene TOW ("-").

## puerto_lopez_acero_tabla5.csv y puerto_lopez_cl_fig3.csv
Guerra-Mera, García, Pin-Mera, Rodríguez-Díaz, Castañeda-Valdés (2024), Case
Stud. Chem. Environ. Eng. 9:100703, doi:10.1016/j.cscee.2024.100703 (PDF abierto
en el repositorio de la PUCE). Acero: Tabla 5 (tres réplicas, µm/a, exposición de
un año dic-2016 a nov-2017), cotejada contra el texto extraído del PDF. Cloruros:
Fig. 3, digitalizada por `scripts/f10a_digitalizar_puerto_lopez.py`; método de
**placa seca** (paño seco), no candela húmeda. Clima del área (texto): HR 92 %,
T 24 °C (medias anuales). OES-1 está a -100 m (sobre el mar, más allá del rompeolas).

## inventario_cloruros_ecuador.csv
Inventario de todas las mediciones de depósito de cloruros del Ecuador encontradas
hasta ahora, con método, período y (si existe) la pérdida de acero del mismo
sitio. Base para un futuro mapa de cloruros. Fuentes en el diario (§2 y F0/F10).
Incluye C. J. Monge Valverde (1990), *Determinación de la rapidez de deposición
de cloruros por el método del mechero húmedo*, tesis ESPOL
(<https://www.dspace.espol.edu.ec/bitstream/123456789/42162/1/T-10258%20MONGE%20VALVERDE.pdf>),
Tablas IV y V: exposiciones de 12-17 días (no anuales).

Nota de la auditoría de Gemini (2026-12-10): en la tesis de Quito Toro, la pág. 105
(San Cristóbal) repite el rótulo "TABLA Nº XV"; en este repositorio se cita como
Tabla XVI por su orden.
