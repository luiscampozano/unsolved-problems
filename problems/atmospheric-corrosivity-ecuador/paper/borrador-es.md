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
- La FDR del acero acertó la categoría en 4 de las 5 estaciones MICAT y falló en todo el transecto de Puerto López (6 sitios en 1 km, que cuentan como una sola localidad): 4 de 6 localidades independientes. Se equivoca hacia ambos lados:
  - subestimó por 3 veces el sitio industrial de Esmeraldas;
  - sobreestimó entre 1,8 y 2,9 veces la costa húmeda de Manabí.
- Este desempeño no difiere del observado en otras 54 mediciones-año del MICAT: 61 % de aciertos de categoría; error mediano de factor 1,5, y una de cada cuatro mediciones con error mayor que el doble.
- La FDR del zinc duplicó en promedio la pérdida medida.
- ERA5 es entre 6 y 7 puntos de HR más húmedo que las estaciones en la sierra, porque no seca lo suficiente en la tarde. Esto infla el tiempo de humectación; una corrección hora por hora, validada dejando fuera la celda, reduce el error a ~8 %.
- En la costa seca (Guayaquil, Salinas) el reanálisis duplica las horas mojadas y no admite una corrección regional.
- Lejos del mar y de la industria, el clima por sí solo deja la costa y la sierra en C2 para el acero, en concordancia con las mediciones de Quito, Guayaquil y Riobamba. Para la Amazonía, sin mediciones, la FDR también da C2, pero es una extrapolación que contrasta con el C3 que la propia norma (Tabla C.1, informativa) sugiere para zonas tropicales poco contaminadas.

**Conclusiones:** en el Ecuador **la corrosividad la deciden el cloruro y el SO₂, no el clima**. La estimación de escritorio no basta para especificar protecciones en la costa ni junto a fuentes industriales. Todo el cálculo es reproducible con scripts públicos.

## 1. Introducción

La corrosión atmosférica del acero al carbono y del galvanizado es uno de los costos de mantenimiento más altos de la infraestructura metálica. Para elegir la protección (espesor de zinc, sistema de pintura), las normas de diseño parten de la **categoría de corrosividad** del sitio, que la ISO 9223:2012 define de C1 (muy baja) a CX (extrema).

La norma ofrece dos caminos:
- **Determinación:** exponer probetas normalizadas durante un año y medir su pérdida de masa.
- **Estimación:** calcular la pérdida del primer año con funciones dosis-respuesta (FDR) a partir de la temperatura y la humedad medias y de los depósitos de SO₂ y de cloruros.

La propia norma advierte que la estimación tiene una incertidumbre mucho mayor (de −33 % a +50 % para el acero) y que sus funciones se ajustaron con datos de otras regiones. Aun así, la estimación es la vía habitual en la práctica, porque no exige esperar un año.

**El Ecuador:**
- El país participó en el Mapa Iberoamericano de Corrosividad Atmosférica (MICAT), con cinco estaciones en 1993–94 (Quito Toro, 1994). Esos datos no forman parte de la base integrada mundial que se usa hoy para ajustar funciones de daño (Chico et al., 2017).
- Después hubo estudios locales en Quito y Esmeraldas (Cadena et al., 2014) y en la costa de Manabí (Guerra et al., 2018; Guerra-Mera et al., 2024).
- Entre 2017 y 2021, un proyecto de la EPN (PIJ-17-02, F. Cadena) instaló estaciones en nueve ciudades, con categorías de C2 a C4, y propuso un proyecto de "Mapa de corrosividad atmosférica del Ecuador" que, según el acta de finalización, quedó presentado para financiamiento. No encontramos un mapa publicado.
- Hasta donde sabemos, **nadie ha contrastado la estimación de la ISO 9223 con las mediciones ecuatorianas**, ni ha evaluado si el clima de reanálisis (ERA5), que sería la base natural de un mapa nacional, reproduce las variables que la norma necesita.

**Este trabajo responde tres preguntas:**
1. ¿Cuánto se equivoca la FDR de la ISO 9223 en los sitios ecuatorianos con datos completos?
2. ¿Sirve ERA5 para estimar el tiempo de humectación y la humedad que usa la norma, y se puede corregir con estaciones?
3. ¿Qué implica esto para especificar y auditar protecciones anticorrosivas en el país?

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

**Prueba de la FDR:**
- **Prueba A:** se evaluaron las ecuaciones (1), para el acero, y (2), para el zinc, de la ISO 9223:2012 con las variables **medidas** en cada sitio, y se compararon con la pérdida medida del primer año (media de tres probetas).
- **Prueba B:** se repitió la prueba con la T y la HR del reanálisis en lugar de la estación. La T se corrigió por altura con 6,5 K/km.
- En Puerto López no se midió el SO₂; se supuso Pd = 1,5 mg/m²·d, con sensibilidad de 0,7 a 5. Los cloruros, medidos con placa seca, se usaron tal cual y también convertidos a candela húmeda con el factor 2,40, que es la razón medida en el mismo litoral (CENIC, 2016).
- **Métricas:** la razón FDR/medido (media geométrica y dispersión de su logaritmo) y el acierto de categoría según la Tabla 2 de la norma.
- **Contexto:** se aplicó la misma prueba a 54 mediciones-año del MICAT de otros países (Chico et al., 2017, Tabla 6).
- Un Monte Carlo con errores típicos de medición en las entradas separó el error de medición del error de la función.

**Clima:**
- El tiempo de humectación (TOW) es el número de horas con HR > 80 % y T > 0 °C (ISO 9223, Anexo B). Se calculó con ERA5 horario a 0,25° (Hersbach et al., 2020), leído del espejo público de NSF NCAR. En las estaciones MICAT se usó también ERA5-Land a 0,1° (Muñoz-Sabater et al., 2021).
- Para validar se usaron 80 estaciones ecuatorianas de la NOAA Integrated Surface Database (Smith et al., 2011), comparadas con ERA5 **a las mismas horas**.
- Corrección: se probaron cuatro modelos del sesgo de HR (ninguno, mediana regional, recta según la diferencia de altura, y ambos), con validación que deja fuera **la celda completa** de la estación objetivo. Después, una corrección por hora local y región.
- El TOW corregido se validó contra el TOW de estaciones horarias (2015–2024) y contra el TDH de la tesis MICAT (1993–94).

**Categoría base:**
- FDR con el clima corregido (2015–2024) y contaminación de fondo Pd = 1,5 y Sd = 2 mg/m²·d, los valores medidos tierra adentro por el MICAT.
- Banda de la Tabla A.1 de la norma.

**Reproducibilidad:** todo el cómputo pesado corrió en GitHub Actions, con un máximo de 8 máquinas. Cada número se regenera con un script del repositorio.

## 4. Resultados

### 4.1 La FDR del acero frente a lo medido (F3, F5, F10, F11)

| Grupo | n | Razón FDR/medido (media geométrica) | Aciertos de categoría |
|---|---|---|---|
| Ecuador MICAT 1993–94 | 5 | 0,87 | 4/5 |
| Ecuador Puerto López (Cl placa seca) | 6 sitios, 1 transecto | 1,76 | 0/6 (0/1 localidad) |
| MICAT de otros países | 54 | 0,79 | 33/54 |

Figura 1: `results/f11/fdr_vs_medido.png`.

En el MICAT de otros países la mediana del error es un factor 1,5 y el 26 % de las mediciones se equivoca por más del doble. Un Monte Carlo con errores de medición típicos en las entradas explica solo ~6 % de la varianza, así que **el error es estructural de la función** (F14).

### 4.2 La FDR del zinc (F3)

La razón FDR/medido es de 2,08 (media geométrica, n = 5). La probeta MICAT era acero galvanizado, no zinc puro.

### 4.3 El clima de reanálisis frente a las estaciones (F2c, F7, F12)

**Tiempo de humectación en el período MICAT:**

| Sitio | Tesis | Aeropuerto ISD | ERA5, mismas horas |
|---|---|---|---|
| Guayaquil | 2.800 h | 3.042 h | 5.268 h |

**Sesgo de HR de ERA5 (mediana):** sierra +6,5 puntos; costa −2,4 puntos (rango de −6 a +7).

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

- Acero: C2 en las 373 celdas continentales. En la costa y la sierra lo respaldan mediciones; en la Amazonía (119 celdas) es una extrapolación de la FDR sin mediciones. La Tabla C.1 de la norma (informativa) asigna C3 a zonas tropicales con baja contaminación.
- Zinc: la categoría depende del fondo supuesto (F9b); en el oriente la FDR da C3 en 101 de 119 celdas.
- Umbrales de cloruros según la FDR en la costa: C3 desde ~16 mg/m²·d, C4 desde ~59 y C5 desde ~133.

## 5. Discusión

**La estimación de escritorio no alcanza para especificar.**
- En las localidades ecuatorianas con datos completos, la FDR del acero acertó la categoría en 4 de 6: 4 de 5 estaciones MICAT y ninguno de los 6 sitios del transecto de Puerto López, que comparten clima, año y supuestos y por eso cuentan como una sola localidad.
- El error no tiene un signo fijo: subestima donde la contaminación industrial no se reduce al SO₂ medido (en Esmeraldas, para cuadrar haría falta 17 veces el SO₂ medido) y sobreestima en la costa muy húmeda de Manabí.
- El patrón coincide con el del resto del MICAT, donde la FDR acierta el 61 % de las veces y tiende a quedarse corta.
- El error de medición de las entradas explica una fracción pequeña de la dispersión: el problema es la forma de la función, no la calidad de los datos.

**El clima no separa las categorías en el Ecuador.**
- Corregido con estaciones, el clima deja el acero en C2 lejos del mar y de la industria. En la costa y la sierra coincide con las mediciones de Quito, Guayaquil y Riobamba. En la Amazonía no hay mediciones y la norma, en su tabla informativa C.1, sugeriría C3: hace falta medir allí.
- El tiempo de humectación cae casi siempre en τ4–τ5, con el límite entre ambos dentro de la banda de incertidumbre.
- En la práctica, la categoría la deciden el **depósito de cloruros** en la franja costera y el **SO₂ y otros contaminantes** junto a las fuentes industriales.
- Un mapa nacional útil para ingeniería tiene que ser, sobre todo, un mapa de cloruros. Hoy solo hay perfiles en Manabí y puntos aislados (ver `data/inventario_cloruros_ecuador.csv`).
- Ese mapa exige medir 12 meses. Las exposiciones cortas de Monge (1990), de 12 a 17 días, dieron valores entre 12 y 43 veces mayores que las medias anuales MICAT de los mismos lugares.
- La categoría C2 del acero tierra adentro no depende de la contaminación de fondo supuesta: se mantiene en 15 de 16 combinaciones (F9b). La del zinc sí depende.
- La variación del clima entre años (2015–2024) cambia la estimación en apenas 2–4 % (F15): un solo año de medición es poco representativo por la contaminación, no por el clima.

**El reanálisis exige corrección.**
- ERA5 reproduce bien las noches húmedas de la sierra, pero no seca la tarde: su ciclo diario de humedad tiene cerca de la mitad de la amplitud real. Esto infla el TOW.
- Una corrección horaria por región, transferible entre estaciones de la sierra, lo resuelve en buena medida.
- En la costa, el error cambia de signo entre sitios cercanos (Guayaquil frente a Manta y Salinas), porque la celda de 0,25° mezcla mar, desierto costero y estuario. No hay corrección regional posible sin estaciones locales.

**Limitaciones:**
- Hay pocos sitios con datos completos (11), y cada uno tiene un solo año de exposición.
- El MICAT usó acero galvanizado como probeta de zinc.
- En Puerto López los cloruros se midieron con placa seca y el SO₂ no se midió. Además, la HR de 92 % es una sola cifra para toda el área y está cerca del tope del rango de ajuste (93 %). Con una HR de 71–81 % la FDR igualaría lo medido; la celda ERA5 da 84,5 %. El resultado de ese transecto es sensible a ese dato.
- Muchas estaciones ISD solo observan de día.
- Algunas decisiones (el umbral de la sierra, dos estaciones excluidas) se tomaron después de ver los datos y están declaradas en el diario.

**Implicaciones para auditoría** (resumidas en `GUIA-AUDITORIA.md`):
- No aceptar una categoría C2 justificada solo con la FDR o con un mapa climático si el sitio está a menos de ~1 km del mar o cerca de una fuente industrial.
- Cuando la decisión dependa de la categoría, medir: probetas de un año, o al menos cloruros y SO₂.

## 6. Conclusiones

1. La FDR de la ISO 9223 para el acero acierta la categoría en 4 de 6 localidades ecuatorianas con datos completos y se equivoca hacia ambos lados (subestima la zona industrial de Esmeraldas y sobreestima la costa húmeda de Manabí). En Iberoamérica acierta el 61 %, con un error mediano de factor 1,5 y una de cada cuatro mediciones fuera del doble.
2. La FDR del zinc tiende a duplicar la pérdida medida. Es conservadora para el galvanizado, con la reserva de que la probeta MICAT era galvanizada.
3. ERA5 es más húmedo que las estaciones en la sierra, sobre todo en la tarde. Una corrección horaria validada reduce el error del tiempo de humectación a ~8 %. En la costa seca no hay corrección regional válida.
4. Lejos del mar y de la industria, la costa y la sierra son C2 para el acero; la Amazonía falta medirla. **La corrosividad del país la deciden los cloruros y el SO₂.** El siguiente paso científico es un mapa de depósito de cloruros del litoral.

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
14. C. J. Monge Valverde (1990), *Determinación de la rapidez de deposición de cloruros por el método del mechero húmedo*, tesis, ESPOL. <https://www.dspace.espol.edu.ec/bitstream/123456789/42162/1/T-10258%20MONGE%20VALVERDE.pdf>
15. Escuela Politécnica Nacional (2021), *Acta de finalización del proyecto PIJ-17-02* (director F. Cadena). <https://bibdigital.epn.edu.ec/bitstream/15000/23549/2/PIJ-17-02-Acta%20Finalizacion.pdf>
