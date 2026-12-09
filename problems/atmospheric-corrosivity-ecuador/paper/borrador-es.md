# ¿Sirve la ISO 9223 en el Ecuador? Validación de las funciones dosis-respuesta y del clima de reanálisis frente a mediciones publicadas de corrosión atmosférica

**Ing. Luis Campozano, MBA** — ORCID 0009-0008-4424-9090

*Borrador de trabajo, 2026-12-09. Falta la auditoría externa; no publicar todavía.*

## Resumen

La ISO 9223:2012 permite estimar la categoría de corrosividad atmosférica (C1–CX) sin exponer probetas. Para eso usa funciones dosis-respuesta (FDR) que dependen de la temperatura, la humedad relativa y los depósitos de SO₂ y de cloruros. En el Ecuador esta estimación se usa para especificar protecciones, pero nunca se había contrastado con las mediciones del país.

Reunimos todas las mediciones ecuatorianas abiertas con datos ambientales completos:
- las 5 estaciones del MICAT de 1993–94 (Quito Toro, 1994), transcritas y verificadas;
- el gradiente costero de Puerto López, 2016–17 (Guerra-Mera et al., 2024), con los cloruros digitalizados de una figura.

Además evaluamos el clima de reanálisis (ERA5 y ERA5-Land) frente a 36 estaciones de superficie NOAA ISD, a las mismas horas.

**Resultados:**
- La FDR del acero acertó la categoría en 4 de 11 sitios ecuatorianos, con un error típico de factor 2 hacia ambos lados:
  - subestimó por 3 veces el sitio industrial de Esmeraldas;
  - sobreestimó entre 1,8 y 2,9 veces la costa húmeda de Manabí.
- Este desempeño no difiere del observado en otras 54 mediciones-año del MICAT (61 % de aciertos).
- La FDR del zinc duplicó en promedio la pérdida medida.
- ERA5 es entre 6 y 7 puntos de HR más húmedo que las estaciones en la sierra, porque no seca lo suficiente en la tarde. Esto infla el tiempo de humectación; una corrección hora por hora, validada dejando fuera la celda, reduce el error a ~8 %.
- En la costa seca (Guayaquil, Salinas) el reanálisis duplica las horas mojadas y no admite una corrección regional.
- Lejos del mar y de la industria, el clima por sí solo deja todo el Ecuador continental en C2 para el acero, en concordancia con las mediciones de Quito, Guayaquil y Riobamba.

**Conclusiones:** en el Ecuador **la corrosividad la deciden el cloruro y el SO₂, no el clima**. La estimación de escritorio no basta para especificar protecciones en la costa ni junto a fuentes industriales. Todo el cálculo es reproducible con scripts públicos.

## 1. Introducción

*(Pendiente de redactar en prosa a partir del diario, §1 y §2.)*

- La ISO 9223 ofrece dos caminos: determinar la categoría con probetas de un año, o estimarla con las FDR.
- El MICAT (1988–) incluyó al Ecuador, pero los datos ecuatorianos no forman parte de la base integrada mundial (Chico et al., 2017).
- Hay estudios locales posteriores (EPN 2014; Manabí 2016–2018; Salinas 2022), pero no un mapa nacional ni una validación de la norma.
- El vacío: ¿cuánto se equivoca la estimación de escritorio en el Ecuador, y puede el clima de reanálisis reemplazar a las estaciones?

## 2. Datos

| Conjunto | Contenido | Script o verificación |
|---|---|---|
| MICAT Ecuador 1993–94 | 5 estaciones: T, HR, TDH, SO₂, Cl y pérdida de acero y zinc (3 probetas) | `data/micat_ecuador_1993_94.csv`, `v01` |
| Puerto López 2016–17 | 7 sitios: acero (Tabla 5) y cloruros por placa seca (Fig. 3, digitalizada) | `f10a`, `f10b` |
| MICAT otros países | 54 filas-año de acero (Chico et al. 2017, Tabla 6) | `v03` (contra el XML de Europe PMC) |
| ERA5 0,25° horario | 1993–94 y 2015–24, caja del Ecuador, espejo NCAR en AWS | `f1`, `f8a`, `f13a`, `f13c` |
| ERA5-Land 0,1° | 5 estaciones MICAT, vía Open-Meteo | `f2c` |
| NOAA ISD-Lite | 80 estaciones ecuatorianas, horarias o sinópticas | `f7a`–`f7d` |
| ISO 9223:2012 | Ecuaciones (1) y (2), Tablas 2, 3, A.1, B.1, B.3 y B.4 | `src/iso9223.py`, `v02` |

## 3. Métodos

*(Resumir del diario: prueba A con todo medido; prueba B con el clima de reanálisis; tiempo de humectación con HR > 80 % y T > 0 °C; comparación a las mismas horas; validación dejando fuera la celda; corrección horaria por región; categoría base con Pd = 1,5 y Sd = 2.)*

## 4. Resultados

### 4.1 La FDR del acero frente a lo medido (F3, F5, F10, F11)

| Grupo | n | Razón FDR/medido (media geométrica) | Aciertos de categoría |
|---|---|---|---|
| Ecuador MICAT 1993–94 | 5 | 0,87 | 4/5 |
| Ecuador Puerto López (Cl placa seca) | 6 | 1,76 | 0/6 |
| MICAT de otros países | 54 | 0,79 | 33/54 |

Figura 1: `results/f11/fdr_vs_medido.png`.

Un Monte Carlo con errores de medición típicos en las entradas explica solo ~6 % de esa varianza, así que **el error es estructural de la función** (F14).

### 4.2 La FDR del zinc (F3)

La razón FDR/medido es de 2,08 (media geométrica, n = 5). La probeta MICAT era acero galvanizado, no zinc puro.

### 4.3 El clima de reanálisis frente a las estaciones (F2c, F7, F12)

**Tiempo de humectación en el período MICAT:**

| Sitio | Tesis | Aeropuerto ISD | ERA5, mismas horas |
|---|---|---|---|
| Guayaquil | 2.800 h | 3.042 h | 5.268 h |

**Sesgo de HR de ERA5 (mediana):** sierra +6,4 puntos; costa −2,4 puntos (rango de −6 a +10).

**Ciclo diario:** en la sierra, ERA5 es entre 12 y 19 puntos más húmedo en la tarde.

Figura 2: `results/f12/ciclo_diario_2020.png`.

### 4.4 Corrección y mapa del tiempo de humectación (F7e, F8b, F13)

**Error absoluto medio del TOW** (9 sitios de validación):

| Corrección | Sierra | Costa |
|---|---|---|
| Sin corrección | 782 h | 1.708 h |
| Constante | 486 h | 1.708 h |
| Horaria | **385 h** | 2.312 h (empeora) |

Figura 3: `results/f13/mapa_tow_final.png`.

### 4.5 Categoría base del país (F9) y papel de los cloruros (F6)

- Acero: C2 en las 373 celdas continentales.
- Umbrales de cloruros según la FDR en la costa: C3 desde ~16 mg/m²·d, C4 desde ~59 y C5 desde ~133.

## 5. Discusión

*(Pendiente de redactar. Puntos ya escritos en `REVIEW.md`:)*
- Error de factor 2 hacia ambos lados.
- La industria, mal representada por el SO₂.
- La costa muy húmeda, sobreestimada.
- Limitaciones: n pequeño, un solo año, probeta galvanizada, cloruros por placa seca, estaciones que solo observan de día.
- Implicaciones para auditoría: `GUIA-AUDITORIA.md`.

## 6. Conclusiones

*(Pendiente de redactar en prosa.)*

## Contribuciones y uso de inteligencia artificial

- **Ing. Luis Campozano, MBA:** planteamiento del problema, criterio de ingeniería y de auditoría, provisión de fuentes (tesis de Quito Toro, copia de la ISO 9223), decisiones de alcance y revisión.
- **Claude (Anthropic, Opus 5.5):** búsqueda y lectura de literatura, transcripción y verificación de datos, código, cálculo en GitHub Actions y redacción del borrador.
- **Gemini Hydrogen (Google):** auditoría independiente *(pendiente)*.

El autor es responsable del contenido.

## Disponibilidad de datos y código

Repositorio `luiscampozano/unsolved-problems`, carpeta `problems/atmospheric-corrosivity-ecuador/`. Todos los números se regeneran con los scripts de `scripts/` y `validacion/`. La norma ISO 9223 no se distribuye.

## Referencias (verificadas)

1. ISO 9223:2012, *Corrosion of metals and alloys — Corrosivity of atmospheres — Classification, determination and estimation*. ISO, Ginebra.
2. W. J. Quito Toro (1994), *Evaluación de la corrosión atmosférica en el Ecuador dentro del marco del proyecto MICAT*, tesis, ESPOL. <https://www.dspace.espol.edu.ec/bitstream/123456789/45552/1/T-28532%20QUITO%20TORO.pdf>
3. B. Chico, D. de la Fuente, I. Díaz, J. Simancas, M. Morcillo (2017), Annual atmospheric corrosion of carbon steel worldwide. An integration of ISOCORRAG, ICP/UNECE and MICAT databases, *Materials* 10, 601. doi:10.3390/ma10060601
4. M. Morcillo, B. Chico, D. de la Fuente, J. Simancas (2012), Looking back on contributions in the field of atmospheric corrosion offered by the MICAT Ibero-American testing network, *Int. J. Corrosion* 2012, 1–24. doi:10.1155/2012/824365
5. J. C. Guerra-Mera et al. (2024), Assessment of atmospheric corrosivity in coastal zones: Case study in port Lopez, Manabí, Ecuador, *Case Stud. Chem. Environ. Eng.* 9, 100703. doi:10.1016/j.cscee.2024.100703
6. J. C. Guerra, A. Castañeda, F. Corvo, J. J. Howland, J. Rodríguez (2018), Atmospheric corrosion of low carbon steel in a coastal zone of Ecuador: anomalous behavior of chloride deposit, *Mater. Corros.* 70, 444–460. doi:10.1002/maco.201810442
7. F. Cadena, L. Quiroz, M. Aldás, D. Lascano, V. Valle (2014), Corrosión metálica en ambientes exteriores e interiores en las ciudades de Quito y Esmeraldas, *Revista Politécnica* 33(2). <https://revistapolitecnica.epn.edu.ec/ojs2/index.php/revista_politecnica2/article/download/118/pdf/1666>
8. S. Feliu, M. Morcillo, B. Chico (1999), Effect of distance from sea on atmospheric corrosion rate, *Corrosion* 55, 883–891. doi:10.5006/1.3284045
9. Y. M. Panchenko, A. I. Marshakov, L. A. Nikolaeva, T. N. Igonin (2020), Estimating the first-year corrosion losses of structural metals for continental regions of the world, *Civil Eng. J.* 6, 1503–1519. doi:10.28991/cej-2020-03091563
10. H. Hersbach et al. (2020), The ERA5 global reanalysis, *Q. J. R. Meteorol. Soc.* 146, 1999–2049. doi:10.1002/qj.3803
11. J. Muñoz-Sabater et al. (2021), ERA5-Land: a state-of-the-art global reanalysis dataset for land applications, *Earth Syst. Sci. Data* 13, 4349–4383. doi:10.5194/essd-13-4349-2021
12. A. Smith, N. Lott, R. Vose (2011), The Integrated Surface Database: recent developments and partnerships, *Bull. Amer. Meteor. Soc.* 92, 704–708. doi:10.1175/2011BAMS3015.1
13. Revista CENIC 47 (2016) 17–29, Estudio preliminar de la agresividad corrosiva de la atmósfera en el puente de Los Caras, Manabí. <https://www.redalyc.org/pdf/1816/181648522003.pdf>
