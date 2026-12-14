# Diario — Nivel del mar en el Golfo de Guayaquil y el estuario del Guayas

**Autor del proyecto:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090)
**Asistente:** Claude (Anthropic). Auditoría independiente prevista: Gemini Hydrogen.
**Carpeta de código:** `problems/sea-level-gulf-guayaquil/`
**Horas:** hora de Ecuador (UTC−5)

---

## Sesión 1 — sábado 2026-12-12 (≈ 20:10–21:30): disección, literatura y hoja de ruta

**En esta sesión no se calculó ninguna tendencia.** Solo se leyó, se ordenó el problema, se hizo un inventario de qué datos existen y se dejó el método fijado por escrito (pre-registro, sección 8).

- Las cifras de las secciones 1 a 3 **no son nuestras**: cada una dice de qué fuente viene.
- La única salida de cómputo de hoy es el inventario de estaciones, `results/f0_inventario.txt`, generado por `scripts/f0_inventario.py`. Solo lista estaciones y cuenta meses con dato; no saca tendencias.

### Regla de privacidad (recordatorio)
- El modelo, la calibración y los "cerebros" del clima de DataLab Ec **no se leyeron, copiaron ni usaron**.
- Los datos familiares de Luis o de la ciudad que no sean públicos no se usan.
- Solo entran fuentes públicas citadas aquí.

### Un hecho que cambia el contexto
Mientras escribimos esto **hay un El Niño fuerte en curso (2026–27)**.
- El comité CN-ERFEN informó el 20 de agosto de 2026 una anomalía del nivel medio del mar de unos 40 cm en las estaciones costeras, 10 cm más que 15 días antes (Primicias, 26-08-2026).
- Del 14 al 16 de agosto registró 14 inundaciones ligadas a oleajes y aguajes, 7 de ellas en Guayas (misma fuente).

Consecuencia para el método: los últimos meses de cualquier serie están "inflados" por El Niño. Eso se trata aparte en el pre-registro (sección 8, regla M1.4).

---

## 1. Disección del problema en lenguaje sencillo

### 1.1 Qué es el nivel medio del mar
- El mar nunca está quieto: sube y baja con la **marea** dos veces al día, con las olas cada pocos segundos, con el viento y con la presión del aire.
- El **nivel medio del mar** es el promedio de todo eso en un período largo: un mes, un año o 19 años.
- **Analogía de planta:** un tanque de proceso con agitador. El nivel "salta" todo el tiempo, pero si promedias la lectura del indicador de nivel (LT) cada mes, ves si el tanque se está llenando de verdad.
- La pregunta del problema es esa: ¿el "tanque" del Pacífico frente a Ecuador se está llenando, a qué ritmo, y cuánto de lo que vemos es oleaje lento (El Niño) y cuánto es llenado de fondo?

### 1.2 Mareógrafo frente a satélite
**Mareógrafo** (*tide gauge*)
- Un sensor fijo en un muelle que mide la altura del agua cada pocos minutos.
- Mide el agua **respecto al muelle**. Si el muelle se hunde 5 mm, el mareógrafo "ve" que el mar subió 5 mm aunque el mar no haya cambiado.
- Es como un indicador de nivel atornillado a un tanque que se está asentando sobre su base: la lectura mezcla el nivel real con el asentamiento.
- Ecuador tiene uno muy largo en **La Libertad** (Santa Elena), instalado en 1948. Es la estación patrón del dátum vertical del país (Alavera y Nath, 2013).

**Altimetría satelital** (*satellite altimetry*)
- Satélites (TOPEX/Poseidón desde 1992, luego Jason, Sentinel-6) que miden con radar la distancia al mar desde el espacio, respecto al centro de la Tierra.
- No les importa si un muelle se hunde.
- Desventajas: empiezan en 1993, ven mal la franja de los primeros kilómetros junto a la costa y **no entran** al estuario angosto del Guayas.

**Movimiento vertical del terreno** (*vertical land motion*, VLM)
- Se mide con **GNSS** (antenas tipo GPS de precisión milimétrica fijas en un edificio).
- O con **InSAR**: radar satelital que compara imágenes de distintas fechas y detecta si el suelo se movió unos milímetros. Cubre ciudades enteras.

### 1.3 Nivel "relativo" y por qué es el que importa a la ciudad
- **Nivel relativo del mar** = cuánto sube el agua **respecto al suelo donde estás parado**.
- En fórmula: relativo = absoluto (lo que ve el satélite) − movimiento del suelo (positivo si sube).
- Si el mar sube 3 mm/año y el suelo de un barrio se hunde 5 mm/año, para ese barrio el mar sube **8 mm/año**.
- A Guayaquil le importa el relativo: un relleno que se asienta pierde altura contra el río aunque el océano no cambiara.
- **Prueba de cierre** (la que propones): mareógrafo ≈ satélite − movimiento del suelo. Es como un **balance de masa en planta**: entrada = salida + acumulación. Si no cierra, alguna medición está mal o falta un término.

### 1.4 Cómo afecta El Niño a la costa ecuatoriana
- Normalmente los vientos alisios empujan el agua cálida hacia Asia; en el lado de Asia el mar queda ~40 cm más alto que en el de América.
- En **El Niño** los alisios se debilitan y esa agua cálida vuelve hacia el este en forma de **ondas Kelvin** (ondas internas lentas que cruzan el Pacífico en unos 2 meses).
- Al llegar a Ecuador, el agua caliente se expande (el agua tibia ocupa más volumen) y el nivel del mar **sube decenas de centímetros durante meses**.
- **Analogía:** como abrir de golpe una válvula aguas arriba. El nivel del tanque sube por un buen rato y luego baja. No es la tendencia de fondo, es un **transitorio**.

Magnitudes publicadas (no calculadas por nosotros):
- **1997–98:** +25 cm en La Libertad en julio de 1997 (resumen de AMS, ponencia INOCAR). La prensa, citando al ERFEN, da 42–47 cm en el pico.
- **1982–83 y 1997–98:** anomalías positivas de hasta ~0,5 m en promedio (tesis ESPOL de Wong, 2011).
- **2023–24:** unos 20 cm sobre lo normal en la costa continental e insular (ERFEN, 11-01-2024, vía Teleamazonas).
- **2026 (en curso):** 40 cm (ERFEN, 20-08-2026).
- **La Niña:** el nivel baja; hasta ~−0,2 m (Wong, 2011).

**Por qué complica la tendencia:** si una serie corta termina en un El Niño, la recta de tendencia sale más empinada de lo real. Si termina en La Niña, sale más plana. Por eso hay que fijar **antes** de calcular cómo se separa una cosa de la otra (sección 8).

### 1.5 Cómo se combinan marea, lluvia y río en una inundación de Guayaquil
- **Marea amplificada:** el golfo funciona como un embudo. La marea crece al entrar: en Guayaquil es aproximadamente el doble que en la boca del golfo (Barrera Crespo et al., 2019). En el río frente al Malecón llega con frecuencia a 4–5 m sobre el nivel de referencia de las tablas del INOCAR.
- **Pujas y aguajes:**
  - **Aguaje** (marea de *sicigia*): luna nueva o llena; la marea es más alta.
  - **Puja** (marea de *cuadratura*): cuartos de luna; la marea es más baja.
  - Hay además un ciclo de **18,6 años** de la órbita lunar (*ciclo nodal*), que sube o baja un poco todas las pleamares durante una década (Thompson et al., 2021).
- **Lluvia y drenaje:** los colectores pluviales desfogan por gravedad al río y al Estero Salado.
  - Si la marea está alta, la salida queda "tapada" (como una descarga de bomba contra una válvula de retención cerrada) y el agua de lluvia se acumula en la calle.
  - INOCAR habla de **inundaciones compuestas**: varios factores a la vez (Primicias, 2023).
- **Caudal del río:** los ríos Daule y Babahoyo se unen y forman el Guayas. Con crecida, el nivel del río sube y se suma a la marea.
  - El embalse Daule-Peripa regula el Daule.
  - Barrera Crespo et al. (2019) muestran que la presa redujo el "lavado" de sedimentos por crecidas y que los rellenos camaroneros aumentaron la asimetría de la marea. El río se está sedimentando.
- **Marea alta en día seco:** hay registros públicos de calles inundadas sin lluvia.
  - Pleamar de 4,9 m el 21-03-2023 (Primicias).
  - 4,45 m el 9-11-2026, coincidiendo con inundaciones en el Suburbio (Vistazo).
  - El propio INOCAR aclara que "4 m" por sí solo no implica inundación (El Comercio).
  - Por eso el umbral se trata con cuidado en el pre-registro (M5).

### 1.6 Diagrama del flujo

```mermaid
flowchart LR
  G["Tendencia global<br/>(deshielo + expansión térmica)"] --> R["Nivel medio regional<br/>frente a Ecuador"]
  P["Variabilidad del Pacífico<br/>(PDO, décadas)"] --> R
  E["El Niño / La Niña<br/>(meses, ±decenas de cm)"] --> R
  R --> L["Nivel medio RELATIVO<br/>en Guayaquil"]
  S["Movimiento del suelo<br/>(subsidencia, GNSS/InSAR)"] -->|"− si el suelo baja"| L
  T["Marea astronómica amplificada<br/>(aguaje, ciclo 18,6 años)"] --> W["Nivel del agua hora a hora<br/>en el río Guayas / Estero Salado"]
  L --> W
  Q["Caudal Daule + Babahoyo<br/>(lluvia en la cuenca)"] --> W
  W --> U{"¿Supera el umbral<br/>de inundación?"}
  LL["Lluvia sobre la ciudad<br/>+ drenaje tapado por la marea"] --> U
  U --> F["Frecuencia de inundación<br/>(días/año) hoy y en 2050/2100"]
```

---

## 2. Revisión de literatura (fuentes abiertas y leídas)

**Cómo leer la columna "Leído":**
- **Completo:** abrimos el texto y extrajimos los datos.
- **Resumen:** solo el resumen o la ficha (texto completo cerrado o no descargable hoy).
- **Ficha:** página de estación o catálogo.

### 2.1 Datos y redes de medición en Ecuador

| Fuente | Qué dice (relevante) | Leído |
|---|---|---|
| PSMSL, ficha La Libertad II (id 544) — psmsl.org/data/obtaining/stations/544.php | Serie RLR 1948–1994, 94 % completa. Los datos UHSLC desde 1995 se separaron a otra estación. Hay mareógrafo mecánico y digitales de respaldo desde 1985. | Ficha |
| PSMSL, ficha La Libertad III (id 2348) — psmsl.org/data/obtaining/stations/2348.php | Serie UHSLC 1949–2018 en la ficha, 96 % completa. Se cargó aparte para evitar confusiones con la 544. | Ficha |
| PSMSL, ficha Baltra-B (id 1645) — psmsl.org/data/obtaining/stations/1645.php | RLR 1985–2024, 90 % completa. Cambio de sensor en 1991. El banco de nivel UH2 se movió un poco; desde 2004 la referencia estable es el banco 1. Última nivelación en 2014. | Ficha |
| PSMSL, Esmeraldas (1498) y Manta B (1359) | **Solo series "métricas"**: el PSMSL advierte que no son de calidad de investigación ni aptas para tendencias. | Ficha |
| PSMSL, Puerto Bolívar (1277) | RLR 1970–1991, 75 % completa; estación histórica, sin datos desde 1991. | Ficha |
| GLOSS, informes nacionales de Ecuador 2009 y 2017 | INOCAR opera 13 estaciones, 3 de ellas del UHSLC. La serie histórica completa de cualquier estación **se pide por correo** a inocar@inocar.mil.ec. | Resumen |
| INOCAR, informe a la COI 2025 (oceanexpert.net/downloadFile/58311) | Las tablas de marea están referidas a un nivel oficial llamado MLWS (bajamar media de sicigia). Desde 2018 hay sensores autónomos de alta resolución. Las estaciones transmiten a la red de la COI (VLIZ). | Resumen |
| Alavera y Nath (2013), *Int. Hydrographic Review* — "Establishment of the 2010 Vertical Datum for Ecuador" | El dátum vertical del país se calcula con La Libertad. Para el nivel medio incluyen los años El Niño/La Niña, sin sacarlos. | Resumen |
| SIRGAS, ficha GNSS SEEC (sirgas.org, log 2025-05-09) | Antena GNSS de la red REGME (IGM) en el laboratorio oceanográfico de la Armada, **a 400 m del mareógrafo de La Libertad**. Es clave para la prueba de cierre. | Ficha |
| SIRGAS, fichas GNSS GYEC y GQEC (Guayaquil) | GYEC está sobre un edificio de 3 pisos del IGM en Guayaquil. GQEC también está en Guayaquil. | Ficha |

**Inventario propio** (`scripts/f0_inventario.py` → `results/f0_inventario.txt`, consultado el 2026-12-13 01:15 UTC):
- Series RLR con dato hasta 2024: **La Libertad III** (877 meses con dato, 1949–2024), **Baltra-B** (433 meses, 1985–2024) y **Santa Cruz** en Galápagos (535 meses, 1978–2024).
- **No existe en el PSMSL ninguna serie del río Guayas / Guayaquil**, ni RLR ni métrica.
- El NGL (Nevada) **no procesa** GYEC, GQEC ni SEEC. En la caja Guayaquil–península solo apareció CSEC, que está en Manabí, fuera de la zona.

### 2.2 Tendencias del nivel del mar en Ecuador y el Pacífico oriental

| Fuente | Qué dice | Leído |
|---|---|---|
| Wong Chang (2011), tesis de Oceanógrafo, ESPOL (dspace.espol.edu.ec, D-90920) | Regresión lineal sobre medias diarias de INOCAR. Tendencias en mm/año: Baltra +1,6, Puerto Bolívar +1,8, La Libertad −0,6, Esmeraldas −1,3 (el texto dice que sube; **contradicción interna** a revisar). Sin El Niño 82-83 y 97-98: La Libertad −0,8, Esmeraldas +0,7. **Sin incertidumbres, sin corrección del movimiento del suelo** y con Esmeraldas, que es métrica. | Completo (primera mitad) |
| Contreras López et al. (2014), *La Técnica* (doaj.org) | Manta: +1,1 mm/año (serie del mareógrafo). | Resumen |
| Losada et al. (2013), *Global and Planetary Change* 104:34–50, DOI 10.1016/j.gloplacha.2013.02.006 | En la costa pacífica tropical domina la variabilidad interanual. Una regresión simple con el índice Niño3 explica más del 65 % de la varianza del nivel medio en un punto representativo de Perú. | Resumen |
| Reguero et al. (2015), *PLoS ONE* 10:e0133409, DOI 10.1371/journal.pone.0133409 | En la costa pacífica tropical, la exposición a mitad de siglo ante un evento como El Niño 1998 sería comparable a la del ascenso relativo de fin de siglo bajo RCP4.5. | Resumen |
| Han et al. (2017), *Surveys in Geophysics*, DOI 10.1007/s10712-016-9386-y | Desde inicios de los 90, el ascenso en el Pacífico tropical oeste fue ~3 veces el global; en el **este casi no varió**, por el patrón de la PDO y los vientos. | Resumen |
| Hamlington et al. (2016), *JGR Oceans* | La PDO "frenó" el ascenso en el Pacífico oriental durante dos décadas; se esperaba un cambio de fase. | Resumen |

**Lectura conjunta:** los estudios ecuatorianos publicados son tesis o notas con tendencias sin incertidumbre, sin separar El Niño de forma reproducible y sin restar el movimiento del suelo. Además, el Pacífico oriental tiene una tendencia "frenada" por la PDO. Una serie corta puede dar casi cero aunque el océano global suba unos 3 mm/año.

### 2.3 Subsidencia en Guayaquil

| Fuente | Qué dice | Leído |
|---|---|---|
| Cuervas-Mons, Domínguez-Cuesta y Carrillo (2021), *Geogaceta* 69:47–50, DOI 10.55407/geogaceta102382 | InSAR Envisat, solo 8 imágenes, febrero 2003 a agosto 2005. Tres zonas: suroeste de Guayaquil (rellenos sobre manglar y arcillas estuarinas) de −19,2 a +8,3 mm/año en la línea de vista del satélite; vía a la Costa; Durán noreste. Los propios autores lo llaman **preliminar**: sin corrección atmosférica, con posible error de desenvolvimiento de fase. | Completo |
| Espín Bedón et al. (2025), *J. South American Earth Sciences* 163:105588, DOI 10.1016/j.jsames.2025.105588 | Campo de velocidades InSAR+GNSS 2017–2023. Señala "subsidencia urbana" en Guayaquil de "+~8 mm/yr". **El signo del resumen es ambiguo** (lo llaman subsidencia pero escriben "+"). El PDF no se pudo abrir hoy y la tesis asociada está embargada hasta 2027. | Resumen |
| Hallegatte et al. (2013), *Nature Climate Change* 3:802–806, DOI 10.1038/nclimate1979 | Pérdidas por inundación en 136 ciudades costeras. Guayaquil aparece entre las más vulnerables por aumento relativo de pérdidas. La subsidencia entra con supuestos genéricos para ciudades en deltas, no medidos en Guayaquil. | Resumen |

**Hueco claro:** no hay una serie de subsidencia de Guayaquil **validada con GNSS** y publicada con datos abiertos. Lo existente es un análisis preliminar de 2003–05 y una cifra regional con signo por confirmar.

### 2.4 Estuario del Guayas, marea e inundaciones

| Fuente | Qué dice | Leído |
|---|---|---|
| Barrera Crespo et al. (2019), *HESS* 23:2763–2778, DOI 10.5194/hess-23-2763-2019 | Marea en Guayaquil ~2× la de la boca del golfo; amplitud de ~1,6 a ~1,9 m a lo largo del río. Estaciones usadas: La Libertad, Posorja, Puerto Bolívar, Puerto Marítimo, Guayaquil. Su escenario de +50 cm (≈2100 con RCP4.5) aumenta la entrada de sedimento. **No modela inundación.** | Completo (página del artículo) |
| Resumen AGU 2011 (ui.adsabs.harvard.edu, 2011AGUFMOS33A1638M) | La cresta de marea llega a la cabecera del estuario 1,5 a 2 h después que a la boca. El nivel medio de cada mareógrafo del estuario difiere del de La Libertad y hubo que nivelarlos. | Resumen |
| Thompson et al. (2021), *Nature Climate Change* 11:584–590, DOI 10.1038/s41558-021-01077-8 | Método de referencia para "inundación por marea alta": contar días sobre un umbral, con ciclo nodal de 18,6 años y ascenso del mar. Hecho para EE. UU. | Resumen |
| Prensa con datos del INOCAR (Primicias, Vistazo, El Comercio, Expreso; 2023–2026) | Pleamares con inundaciones documentadas: 4,9 m (21-03-2023), 4,45 m (9-11-2026). La mañana del 22-03-2023 se esperaban 5,15 m; el municipio identificó 32 sectores vulnerables (2023). | Completo (notas) |

### 2.5 Proyecciones
- **IPCC AR6**, herramienta de NASA (sealevel.nasa.gov/data_tools/17): da proyecciones 2020–2150 para cada escenario SSP, en una malla global y **en cada mareógrafo**, con la contribución de cada proceso.
- Incluye un término de movimiento del suelo de fondo estimado, no medido localmente. Leído: ficha.

### 2.6 Qué está hecho y qué no

| Pregunta de Luis | Estado en la literatura |
|---|---|
| Tendencia por mareógrafo con incertidumbre | **No hecho con rigor.** Hay tendencias sin incertidumbre (Wong 2011, Manta 2014). Nadie ha usado la serie RLR La Libertad III hasta 2024 con incertidumbre y separación de ENSO pre-registrada. |
| Concordancia mareógrafo = satélite − suelo | **No hecho para Ecuador** (no lo encontramos). Ya existe la antena GNSS SEEC a 400 m del mareógrafo. |
| Cuánto añade y cuánto dura cada El Niño | Hecho a medias: hay cifras sueltas por evento (prensa, ERFEN, tesis). Falta una comparación sistemática de 1982-83, 1997-98, 2015-16, 2023-24 y 2026 con el mismo método. |
| Subsidencia de Guayaquil | Preliminar (Envisat 2003–05) y una cifra regional 2017–23 con signo por aclarar. **Sin validación con GNSS ni mapa abierto.** |
| Frecuencia de mareas sobre un umbral de inundación en Guayaquil | **No encontrado.** No hay serie pública del río y no hay umbral oficial documentado. |
| Proyecciones AR6 locales | Disponibles para La Libertad, pero sin el movimiento del suelo medido ni traslado al estuario. |

---

## 3. Subproblemas candidatos

Para cada uno: qué sería un aporte nuevo, qué datos necesita, si alcanzan los públicos y qué tan probable es lograrlo.

### SP1 — Balance cerrado del nivel del mar en La Libertad (y Baltra como control)
- **Aporte nuevo:** la primera tendencia con incertidumbre honesta para Ecuador (errores autocorrelacionados, separación de ENSO pre-registrada), validada con la prueba de cierre: mareógrafo = altimetría − movimiento del suelo (GNSS SEEC).
- **Datos:**
  - PSMSL RLR 2348 y 1645 (descarga directa, ya verificada).
  - Altimetría CMEMS (cuenta gratuita de Copernicus Marine).
  - Posiciones GNSS de SEEC (SIRGAS publica soluciones semanales y velocidades; **por verificar** que SEEC tenga serie suficiente).
  - Índices ENSO de NOAA.
- **¿Alcanzan los públicos?** Sí para el mareógrafo y el satélite. El GNSS de SEEC depende de SIRGAS/IGM.
- **Probabilidad:** alta para la tendencia; media-alta para el cierre.

### SP2 — Huella de El Niño en el nivel del mar
- **Aporte nuevo:** cuánto sube y cuánto dura cada evento fuerte (1982-83, 1997-98, 2015-16, 2023-24 y el de 2026 en curso), con un solo método y la misma referencia. Más una relación pública "cm por °C de Niño 1+2" con incertidumbre.
- **Datos:** PSMSL mensual, UHSLC diario/horario de La Libertad, índices Niño 1+2 y ONI de NOAA.
- **¿Alcanzan?** Sí.
- **Probabilidad:** alta. Riesgo: el evento de 2026 queda incompleto (se trata aparte).

### SP3 — Subsidencia de Guayaquil con InSAR Sentinel-1 validada con GNSS
- **Aporte nuevo:** primer mapa abierto y reproducible 2016–2026 del movimiento vertical en Guayaquil, Durán y Samborondón, contrastado con GYEC/GQEC, y aclarar el signo de la cifra de Espín Bedón et al. (2025).
- **Datos:** productos LiCSAR de COMET (interferogramas Sentinel-1 ya procesados; **por verificar** cobertura sobre Guayaquil) y serie GNSS de GYEC/GQEC (SIRGAS).
- **¿Alcanzan?** Probablemente, pero el cómputo es más pesado. El riesgo técnico es alto: manglar, agua y vegetación pierden coherencia, y hay que separar la parte vertical de la horizontal.
- **Probabilidad:** media.

### SP4 — Frecuencia de pleamares sobre un umbral de inundación en Guayaquil
- **Aporte nuevo:** primera curva "días al año sobre X m" para el río Guayas, hoy y en las próximas décadas.
- **Datos:** serie horaria del mareógrafo Guayaquil-Río. **No es pública en el PSMSL**: hay que pedirla al INOCAR. Alternativa: tablas de predicción públicas de INOCAR más una función de transferencia desde La Libertad (horaria en UHSLC).
- **Umbral:** no hay uno oficial; se usarán varios umbrales documentados (M5).
- **¿Alcanzan?** Solo parcialmente sin el INOCAR.
- **Probabilidad:** media-baja sin la serie del INOCAR; media-alta con ella.

### SP5 — Proyección local AR6 + suelo medido + El Niño
- **Aporte nuevo:** las proyecciones AR6 en La Libertad, con el movimiento del suelo medido (SP1/SP3) en lugar del supuesto, trasladadas a Guayaquil y convertidas en frecuencia de inundación (SP4).
- **Datos:** AR6 (público) más los resultados de SP1–SP4.
- **Probabilidad:** alta como cálculo; su utilidad depende de SP3 y SP4.

---

## 4. Recomendación

**Empezar por SP1, con SP2 dentro** (la separación de El Niño es parte del cálculo de la tendencia).

- Cumple tu preferencia: es un **balance cerrado y verificable**. Tres mediciones independientes (mareógrafo, satélite, GNSS) tienen que cuadrar.
- Usa datos que **ya verificamos** que se descargan: la descarga del PSMSL funcionó hoy desde aquí.
- Es la base de todo lo demás. Sin una tendencia y una huella de El Niño confiables, la frecuencia de inundación no tiene sentido.
- Aplicación práctica para Guayaquil: da la cifra "fuera de la ciudad". Luego SP3 añade lo que pone el suelo de la ciudad.

**Orden propuesto:** SP1+SP2 → SP3 → SP4 → SP5.

**En paralelo, desde ya:** pedir al INOCAR la serie horaria de Guayaquil-Río. Es el cuello de botella de SP4 y puede tardar semanas. Puedo redactarte el correo.

---

## 5. Hoja de ruta por fases

Tiempos: horas de sesión de Claude (h-C) y horas-máquina de GitHub Actions (h-GA). Tope del problema: **4 máquinas simultáneas** mientras corra la complementariedad hidrológica.

| Fase | Pasos concretos | Terminado cuando… | h-C | h-GA |
|---|---|---|---|---|
| **F0 Datos y pre-registro** | Inventario (hecho hoy). Descargar PSMSL 2348, 1645 y 1472, UHSLC 091 horario/diario, ONI y Niño 1+2. Registrar hash y fecha en `data/FUENTES.md`. Congelar el pre-registro (sección 8). | Todos los archivos con hash; pre-registro con commit anterior a cualquier tendencia. | 2–3 | ~0,5 |
| **F1 Tendencias y El Niño (SP1a+SP2)** | Control de calidad (saltos de referencia, meses con bandera). Tendencias M1 y M2 por estación y ventana. Huella de cada El Niño (M4). | Tabla de tendencias con IC 95 % y de eventos. Prueba de humo: el script reproduce La Libertad 544 y 2348 en sus años comunes. | 3–4 | ~1 |
| **F2 Satélite y suelo (cierre SP1)** | CMEMS L4 en las celdas cercanas (M3). Serie o velocidad GNSS de SEEC (SIRGAS) y, si existe, de Baltra/Santa Cruz. Prueba de cierre. | Cierre dentro de 2σ combinada, o bien explicación documentada de por qué no cierra. | 3–5 | 1–2 |
| **F3 Subsidencia Guayaquil (SP3)** | Bajar interferogramas LiCSAR de 2–3 marcos. Series temporales con LiCSBAS. Descomponer en vertical y este–oeste. Comparar con GYEC/GQEC. | Mapa vertical con incertidumbre; diferencia con GNSS dentro de 2σ en las estaciones. | 6–10 | 10–30 (≤4 a la vez → ~3–8 h de reloj) |
| **F4 Frecuencia de pleamares (SP4)** | Con datos INOCAR: conteo de días sobre umbrales (M5), con ciclo nodal. Sin ellos: predicción armónica (utide) + transferencia desde La Libertad, validada en los días con dato público. | Curvas de días/año por umbral, reproducibles, con validación. | 4–6 | 1–2 |
| **F5 Proyecciones (SP5)** | AR6 en La Libertad (SSP1-2.6, 2-4.5, 5-8.5) con VLM medido. Traslado al río. Días/año sobre umbral en 2030, 2050 y 2100. | Tabla y figura con mediana y rango 17–83 %. | 2–3 | <1 |
| **F6 Cierre** | `REVIEW.md` (qué está hecho y qué no), `GUIA-AUDITORIA.md` para Gemini Hydrogen, respuesta a la auditoría, paper ES/EN. | Auditoría respondida y todo reproducible desde cero en Actions. | 6–8 | ~1 |
| **Total** | | | **26–39 h-C** | **~15–37 h-GA** |

**Calendario realista:** F0–F2 caben en 2 sesiones. F3 en 2–3 sesiones. F4 depende de cuándo responda el INOCAR.

---

## 6. Recursos

| Recurso | De dónde | Formato | Notas |
|---|---|---|---|
| Medias mensuales RLR | PSMSL (psmsl.org) | texto `;` | Descarga directa verificada hoy. |
| Horario y diario La Libertad (UHSLC 091), Baltra (003), Santa Cruz | UHSLC (uhslc.soest.hawaii.edu) | CSV/NetCDF | Ruta exacta por confirmar en F0. |
| Serie horaria Guayaquil-Río, Puerto Marítimo, Posorja | **INOCAR, por solicitud** (inocar@inocar.mil.ec) | por definir | Necesita carta o correo tuyo. |
| Tiempo real (último mes) | COI/VLIZ (ioc-sealevelmonitoring.org) | web/CSV | Solo sirve para eventos recientes. |
| Altimetría L4 | Copernicus Marine (CMEMS, SEALEVEL_GLO_PHY_L4) | NetCDF | **Cuenta gratuita** a tu nombre; la clave va como *secret* de GitHub. |
| GNSS SEEC, GYEC, GQEC | SIRGAS (soluciones semanales y multianuales), IGM-REGME | SINEX/texto | El NGL no los procesa (inventario). |
| InSAR | COMET LiCSAR (interferogramas Sentinel-1) | GeoTIFF | Cobertura por verificar. Plan B: ASF + procesamiento propio (mucho más pesado). |
| Índices ENSO | NOAA CPC (ONI, Niño 1+2) | texto | Públicos. |
| Proyecciones | IPCC AR6 / NASA (PO.DAAC) | NetCDF | Públicas, por mareógrafo del PSMSL. |
| Lluvia (solo si F4 lo necesita) | INAMHI (público) | — | Sin datos ni modelos de DataLab Ec. |

**Herramientas:** Python 3, pandas, numpy, xarray, statsmodels (regresión con errores ARMA), utide (análisis armónico de marea), copernicusmarine (cliente oficial), LiCSBAS (InSAR), matplotlib.

**Cómputo:** GitHub Actions, máx. 4 máquinas. Oracle Always Free solo si algo excede los límites de Actions (no se prevé).

**Lo que necesito de ti:**
1. Crear la cuenta gratuita de Copernicus Marine y cargar usuario y clave como *secrets* del repo (te guío paso a paso).
2. Enviar (o autorizarme a redactar) el correo al INOCAR pidiendo la serie horaria de Guayaquil-Río y su dátum.
3. Visto bueno al orden SP1+SP2 → SP3 → SP4 → SP5 y al pre-registro.

---

## 7. Riesgos y plan alternativo

| Riesgo | Señal | Plan alternativo |
|---|---|---|
| Cambios de referencia del mareógrafo (sensor nuevo, banco de nivel movido; ya documentado en Baltra 2004) | Escalón en la diferencia con una estación vecina o con el satélite | Detección de escalones pre-registrada (M1.3). Comparar La Libertad 544 y 2348. Documentar y no "arreglar" a ojo. |
| Series con vacíos (Baltra 90 % completa) | Meses faltantes | Regla de completitud fija (M1.2). No se rellena para tendencias. |
| El Niño confundido con la tendencia | La tendencia cambia mucho según dónde empiece o termine la ventana | Dos métodos fijados de antemano (M2a regresión con índice; M2b ventanas sin eventos) y ventana principal que no termina en 2026. Reportar ambos. |
| Pocas estaciones GNSS; SEEC sin serie pública suficiente | SIRGAS sin datos o serie < 3 años | Plan B: diferencia mareógrafo − altimetría como estimador del suelo (pierde independencia y se dice). Plan C: velocidades publicadas de SIRGAS. |
| PDO: tendencia "frenada" 1993–2012 | Tendencia de altimetría local < global | No es un error; se reporta con la ventana larga 1949–2024. |
| Signo y magnitud de la subsidencia de Guayaquil (Espín Bedón 2025) | Contradicción entre texto y signo | SP3 lo resuelve con datos. Si no se puede, se dice. |
| INOCAR no entrega la serie de Guayaquil | Sin respuesta en ~4 semanas | Predicción armónica + transferencia (F4 plan B), con advertencia de mayor incertidumbre. |
| Umbral de inundación no oficial | — | Familia de umbrales fijada (M5); sin elegir el que "da mejor". |
| InSAR sin coherencia en manglar y agua | Pocos puntos fiables | Restringir a zona urbana consolidada; reportar cobertura. |

---

## 8. Pre-registro de métodos (versión 1, congelado con este commit)

**Regla:** este bloque se escribe **antes** de calcular cualquier tendencia. Si después hace falta cambiar algo, se agrega una "versión 2" con fecha y motivo, sin borrar la versión 1, y se reportan **ambos** resultados.

**M1 — Tendencia del mareógrafo**
1. Datos: PSMSL RLR mensual. Estación principal: La Libertad III (2348). Controles: Baltra-B (1645) y Santa Cruz (1472).
2. Completitud: se usan los meses válidos (sin código −99999). No se rellenan huecos. Un año entra en el ajuste si tiene ≥ 9 meses válidos.
3. Escalones: se comparan 544 y 2348 en su período común y cada estación contra la altimetría (desde 1993). Un salto ≥ 3 cm sostenido ≥ 12 meses y documentado en la ficha se modela como escalón conocido. Uno no documentado se reporta, pero **no** se corrige en la estimación principal.
4. Ventanas fijas:
   - (a) registro completo hasta diciembre 2024;
   - (b) 1993–2024 (era satelital);
   - los meses de 2025–2026 (El Niño en curso) **no** entran en las ventanas principales y se analizan solo en M4.
5. Modelo: nivel = a + b·t + ciclo anual + ciclo semestral + error, con error ARMA(1,1). Ajuste por máxima verosimilitud (statsmodels). La tendencia b se reporta con IC 95 %.

**M2 — Separación de El Niño (los dos se reportan siempre)**
- **M2a:** M1 añadiendo como regresor la anomalía de temperatura del mar Niño 1+2 (NOAA CPC, base 1991–2020), mismo mes. Sensibilidades **fijadas de antemano** y todas reportadas: desfases 0, 1, 2 y 3 meses, y ONI en lugar de Niño 1+2. No se escoge "el mejor desfase".
- **M2b:** M1 excluyendo las ventanas de El Niño fuerte (ONI ≥ 1,5 °C al menos 3 meses seguidos) más 6 meses posteriores.

**M3 — Prueba de cierre** (mareógrafo frente a satélite + suelo)
- Altimetría CMEMS L4: promedio de las celdas oceánicas dentro de 30 km del mareógrafo, en los mismos meses válidos.
- VLM estimado = tendencia(altimetría − mareógrafo).
- Cierre si |VLM estimado − VLM GNSS| ≤ 2·√(σ₁² + σ₂²).

**M4 — Huella de cada El Niño**
- Anomalía = serie menos la tendencia M1(a) y menos el ciclo estacional.
- Para 1982-83, 1997-98, 2015-16, 2023-24 y 2026: pico mensual (cm), mes del pico, y duración (meses consecutivos con anomalía ≥ +10 cm).
- Umbral fijo de 10 cm; sensibilidad con 5 y 15 cm.

**M5 — Frecuencia de pleamares sobre umbral**
- Familia fija de umbrales en el dátum de las tablas del INOCAR: 4,3 / 4,5 / 4,7 / 4,9 m. El rango está documentado en prensa con datos del INOCAR (4,45 m con inundación en 2026, 4,9 m en 2023).
- Se reportan días/año para **todos**; no se elige un umbral "oficial" nuestro.
- Si el INOCAR o el municipio publican un umbral, se añade como versión 2.

**M6 — Proyecciones**
- AR6 en el mareógrafo PSMSL más cercano a Guayaquil, SSP1-2.6, SSP2-4.5 y SSP5-8.5, confianza media, mediana y rango 17–83 %.
- Variante: sustituir el término de VLM del AR6 por el medido (M3/SP3) y reportar ambas.

---

## 9. Estado al cierre de la sesión 1
- [x] Disección y diagrama.
- [x] Revisión de literatura con fuentes abiertas (columna "Leído").
- [x] Subproblemas, recomendación, hoja de ruta, recursos y riesgos.
- [x] Inventario de estaciones (`results/f0_inventario.txt`).
- [x] Pre-registro v1.
- [ ] Descargas con hash (F0) — próxima sesión.
- [ ] Cuenta Copernicus Marine y correo al INOCAR — pendientes de Luis.
- [ ] Ninguna tendencia calculada todavía (a propósito).

---

## Sesión 1 (cont.) — 2026-12-12 ≈ 20:25–20:40: Luis aprueba las fases; F0 parcial

- Luis aprueba la hoja de ruta (F0–F6) y dice que **ya tiene los datos de Copernicus Marine e INOCAR**. Todavía no están en el repo: se le preguntó cómo los entrega.
- `scripts/f0_descargar.py` bajó los datos públicos a `data/raw/`, con hash en `data/raw/registro.csv`:
  - PSMSL RLR 2348, 544, 1645 y 1472;
  - UHSLC 091 horario y diario (calidad investigación y entrega rápida);
  - NOAA ONI y Niño 1+2.
- La serie horaria de entrega rápida de La Libertad llega hasta el 31-10-2026, así que cubre el El Niño en curso.
- **Lectura, no cálculo:** el archivo `sstoi.indices` de NOAA da una anomalía Niño 1+2 de +5,68 °C en noviembre de 2026.
- Sigue sin calcularse ninguna tendencia. El pre-registro v1 queda congelado en el commit 71ad4014, anterior a estas descargas.

---

## Sesión 2 — sábado 2026-12-12 (20:27–23:27 tope): F1, GNSS, F5 y arranque de F3

Luis pidió avanzar las otras fases con tope de 3 horas. Los datos de Copernicus e INOCAR siguen sin llegar, así que el orden fue F1 → GNSS (parte de F2) → F5 → F3.

### Pre-registro v2 (agregado, sin borrar la v1)
- **M2a:** el archivo CPC `sstoi.indices` empieza en 1982, de modo que el Niño 1+2 CPC **no cubre** la ventana completa 1949–2024. Se añade el Niño 1+2 de ERSST v6 (NOAA PSL, desde 1948), con anomalía respecto a 1991–2020 (la misma base que CPC). Se reportan **ambos** donde existen. Se añade además la ventana 1982–2024, donde CPC sí cubre. La regla de no escoger el mejor desfase se mantiene.
- **M7 (InSAR, escrito antes de correr):** ver el encabezado de `scripts/f3_insar.py`.
  - Marcos LiCSAR 018A_09253_131313 y 040D_09102_131313.
  - Caja de Guayaquil, multilook 2×2.
  - Interferogramas 2016–2026 con separación ≤ 48 días.
  - Coherencia ≥ 0,30, apilamiento con ≥ 40 interferogramas por píxel.
  - Referencia a la mediana de la escena; sensibilidad con la caja de cerros del oeste.
  - Sin corrección atmosférica.

### Resultados F1 — tendencias (`results/f1_tendencias.csv`, `scripts/f1_tendencias.py`)
Modelo M1/M2 con errores ARMA(1,1). La cifra entre paréntesis es el IC 95 %. Unidades: mm/año.

| Estación | Ventana | M1 | M2a Niño1+2 ERSST | M2a Niño1+2 CPC | M2a ONI | M2b sin Niño fuerte |
|---|---|---|---|---|---|---|
| La Libertad III | 1993–2024 | 3,0 (±2,2) | 2,8 (±0,9) | 2,9 (±1,1) | 2,9 (±1,4) | 3,5 (±1,7) |
| La Libertad III | 1982–2024 | 2,3 (±1,4) | 2,2 (±0,7) | 2,2 (±0,8) | 2,4 (±0,9) | 2,9 (±1,2) |
| La Libertad III | 1949–2024 | 5,3 (±0,9) | 4,9 (±0,7) | — | 5,3 (±0,7) | 5,3 (±0,8) |
| Baltra-B | 1985–2024 | 2,6 (±1,9) | 2,1 (±1,0) | 2,1 (±1,1) | 2,5 (±0,9) | 2,7 (±1,7) |
| Santa Cruz | 1978–2024 | 1,6 (±1,7) | 1,4 (±0,7) | 1,5 (±0,9) | 1,8 (±0,8) | 2,0 (±1,3) |

- Separar El Niño **no cambia** la tendencia de 1993–2024 (2,8–3,5 según el método), pero **reduce a la mitad** su incertidumbre.
- Sensibilidad del nivel del mar a El Niño (M2a, lag 0): **32–45 mm por °C** de anomalía Niño 1+2 en las tres estaciones.

**Hallazgo importante: escalones de dátum en La Libertad** (`results/f1_escalones.txt`, `results/f1b_*`)
- Las dos versiones públicas del mismo mareógrafo (PSMSL 544, con control de dátum, y PSMSL 2348, copia del UHSLC) difieren en escalones: 206 mm (1949–69), 151 (1970–80), 11 (1981–84) y −80 (1985–94).
- Contra vecinos (Santa Cruz, Puerto Bolívar, Talara), la 2348 muestra un salto de unos +12 cm en 1981 que la 544 no tiene.
- Por eso la tendencia larga de La Libertad **no está determinada** con los datos públicos:
  - 544, 1949–1994: −1,0 (±1,3) mm/año;
  - 2348 sin corregir: +5,3 mm/año;
  - 2348 con escalones libres: +2,2 a +3,1 mm/año (salto estimado en 1981: +12,4 cm).
- La tendencia confiable es la de **1993–2024**, posterior a los escalones.
- Para la serie larga hace falta el historial de nivelaciones del INOCAR. Coincide con la tesis de Wong (2011), que obtuvo −0,6 mm/año con datos del INOCAR.
- Según el pre-registro (M1.3), el escalón no documentado **no** se corrige en la estimación principal; se reporta.

### Resultados M4 — huella de El Niño (`results/f1_eventos.csv`; sensibilidad con base 1993–2024 en `results/f1c_*`)

| Evento | La Libertad pico (cm), mes | Meses ≥ 10 cm | Baltra pico | Santa Cruz pico |
|---|---|---|---|---|
| 1982–83 | 34 (ene-1983) | 11 | — | 35 |
| 1997–98 | 34–37 (dic-1997) | 11–14 | 38 | 38–39 |
| 2015–16 | 15–17 (nov-2015) | 2 | 25 | 22 |
| 2023–24 | 12–15 (may-2023) | 1–4 | 17 | 16–17 |
| **2026 (en curso)** | **33–38 (oct-2026, último mes con dato)** | 3–6 hasta ahora | — | — |

- En 2026 la anomalía mensual de La Libertad subió así: mayo 11, agosto 15, septiembre 25, octubre 33 cm. En 1997 iba con alrededor de un mes de retraso: octubre 28, noviembre 33, diciembre 37.
- El ERFEN reportó 40 cm el 20 de agosto de 2026. Nuestra media mensual de agosto es 15 cm. Lo más probable es que la diferencia venga de la climatología de referencia y de comparar picos diarios con medias mensuales. **Queda por aclarar** y no se usa la cifra del ERFEN en nuestros cálculos.

### Resultados GNSS (parte de F2; SIRGAS2022, `data/raw/sirgas/`)
Velocidad vertical (positivo = el suelo sube), ±1σ formal:

| Antena | Dónde | Tramo | Vertical (mm/año) |
|---|---|---|---|
| SEEC | 400 m del mareógrafo de La Libertad | 2012–abr 2016 | −1,5 ± 1,1 |
| SEEC | ídem | abr 2016–2022 (tras el sismo de Pedernales) | **+2,9 ± 1,4** |
| GYEC | edificio del IGM, Guayaquil | 2008–2014 | **−1,8 ± 0,7** |
| GLPS | Santa Cruz, Galápagos | 2012–2022 | −1,1 ± 0,3 |

- El suelo de La Libertad **cambió de bajar a subir** después del sismo de 2016. Eso complica la prueba de cierre: la velocidad del suelo no fue constante en 1993–2024.
- GYEC está sobre un edificio de 3 pisos: mide ese edificio, no necesariamente los rellenos.
- Pendiente: la altimetría (Copernicus) para cerrar el balance.

### Resultados F5 — proyecciones AR6 (`results/f5_ar6_*.csv`)
- El AR6 no incluye la estación 2348; usa la 544, en el mismo lugar.
- Mediana del ascenso relativo respecto a 1995–2014, en La Libertad:

| | 2050 | 2100 |
|---|---|---|
| SSP1-2.6 | 16 cm | 39 cm |
| SSP2-4.5 | 17 cm | 49 cm |
| SSP5-8.5 | 21 cm | 71 cm |

- El AR6 supone que el suelo de La Libertad **sube** (−8 cm de contribución a 2100).
- **Variante hipotética:** cambiar ese suelo por el hundimiento medido en GYEC (−1,8 mm/año, supuesto constante hasta 2100) da en Guayaquil, con SSP2-4.5, **30 cm a 2050 y 75 cm a 2100** (rango 53–96 cm). Es una extrapolación con un supuesto fuerte, no una predicción.

### Resultados F4a — pleamares en La Libertad (exploratorio, `results/f4a_*`)
- Tendencias 1993–2024: nivel medio +3,2 (±2,0) mm/año; media de las pleamares más altas +1,9 (±2,8); percentil 99 +1,5 (±2,9).
- Las pleamares **no** suben más rápido que el nivel medio (dentro de la incertidumbre).
- Componentes de marea (utide, con corrección nodal) estables en 1993–2026: M2 de 77 a 80 cm, S2 de 22 a 24 cm. La marea en sí no ha cambiado en La Libertad.

### Pre-registro v3 (M7), 2026-12-12 ≈ 22:00
- El marco 040D_09102 tiene datos válidos solo al norte de una diagonal (latitud −2,10 a −2,17). Su recuadro nominal llega hasta −2,44, pero no cubre el centro, el sur, el Suburbio ni la antena GYEC.
- Se añade el marco descendente **040D_09302_131313**, que cubre el sur, **con las mismas reglas de M7**. Ninguna otra regla cambia.
- Corrida de 040D_09102 (Actions 49052692561): 626 interferogramas usados y 678 fallidos por límites del servidor de LiCSAR.
- Resultado preliminar: la velocidad referida a la mediana de la escena sale sesgada por píxeles de baja coherencia (manglar, campo abierto al este). Se presentará con máscara de coherencia ≥ 0,4 y con la referencia de cerros, como estaba previsto.
- **Error encontrado y corregido (22:05):**
  - En `f3_insar.py`, la variante "referencia de cerros" dividía por el Δt de todos los interferogramas, aunque la caja de referencia no tuviera dato en algunos. Eso sesgaba esa variante hacia 0.
  - Se corrigió el script para corridas futuras.
  - Para las corridas ya lanzadas, `f3b_vertical.py` aplica la referencia de cerros a posteriori (velocidad de la escena menos la mediana en la caja).
  - La estimación principal (mediana de la escena) no estaba afectada.

### F3 — estado al cierre de la sesión 2 (≈ 23:00), PRELIMINAR

| Corrida (Actions) | Marco | Interferogramas usados / seleccionados | Estado |
|---|---|---|---|
| 49052691014 | 018A_09253 (ascendente) | 625 / 1999 (1372 fallidos por el servidor) | terminada |
| 49052692561 | 040D_09102 (descendente norte) | 626 / 1319 (678 fallidos) | terminada |
| 49058665416 | 040D_09302 (descendente sur) | — | en curso; guarda sus resultados sola al terminar |

Mapas LOS por marco y medianas por zona: `scripts/f3c_mapas_los.py` → `results/f3c_*`.

- **Ascendente (cubre toda la ciudad):** el sur (zona Guasmo/Trinitaria, aproximada) se aleja del satélite unos 4,5 mm/año más que el centro y el norte (mediana −6,9 frente a −2,4 y −1,1 mm/año LOS). El signo concuerda con la subsidencia del suroeste de Cuervas-Mons et al. (2021).
- **No interpretable todavía:**
  - Durán sale con +24 mm/año en la ascendente y −5 en la descendente.
  - El norte sale −1 en la ascendente y +7 en la descendente.
  - Lo más probable son saltos de desenvolvimiento de fase entre zonas separadas por el río, más la referencia a la mediana de una escena dominada por píxeles poco coherentes. **No se afirma ninguna cifra de hundimiento de Guayaquil a partir de esto.**
- **Pendiente para la próxima sesión:**
  1. Integrar el marco descendente sur.
  2. Comprobar los saltos de fase con cierres de triángulos de interferogramas (como hace LiCSBAS).
  3. Usar una referencia común coherente para las dos geometrías.
  4. Descomponer en vertical/este (`f3b_vertical.py`) y comparar con GYEC. Ojo: GYEC solo tiene datos hasta 2014.
  5. Bajar la carga al servidor de LiCSAR (menos hilos, reintentos más largos) para no perder más de la mitad de los interferogramas.

### Cierre de la sesión 2
- Hecho: F1 completa, M4, GNSS (parte de F2), F5, F4a; F3 en marcha con resultados preliminares.
- Bloqueado: F2 cierre (credenciales de Copernicus) y F4 (serie del INOCAR).
- Máquinas usadas en Actions: hasta 3 a la vez (tope 4). No se canceló ninguna corrida.

---

## Sesión 3 — 2026-12-12 22:57 → ~00:57: F3 robusto

### Pre-registro v4 (M7b), escrito antes de correr
Motivo: en M7 (apilamiento simple) la ascendente y la descendente se contradicen en Durán y Samborondón, y más de la mitad de las lecturas fallaron. Se cambia la arquitectura y se mantienen las mismas reglas de selección de M7: marcos, caja, fechas, Δt ≤ 48 días, coherencia ≥ 0,30, multilook 2×2.

1. **Recortes guardados** (`f3d_recortes.py`): cada interferograma recortado se guarda como desplazamiento LOS en mm (float16) y coherencia. Los archivos van a un Release del repo (`datos-insar`), no al git. Descarga con 4 hilos, 6 reintentos con espera creciente y una segunda pasada por los fallidos.
2. **Detección de saltos de fase** (`f3e_sbas.py`): para cada triángulo de interferogramas (A–B, B–C, A–C) presente en la red, residuo por píxel r = d_AB + d_BC − d_AC. Si |r| > λ/4 ≈ 13,9 mm (media vuelta de fase), los tres valores de ese píxel quedan marcados. Un interferograma se descarta en un píxel si está marcado en ≥ 50 % de sus triángulos.
3. **Inversión** por píxel, mínimos cuadrados de la velocidad sobre la red (d_ij = v·(t_j − t_i)), con ≥ 40 interferogramas válidos y error estándar por residuos.
4. **Referencia común:** a cada interferograma se le resta la mediana de los píxeles con coherencia media ≥ 0,5 en **las dos** geometrías dentro de la caja. Sensibilidad: caja de cerros del oeste.
5. **Vertical/este** con E y U de LiCSAR (`f3b_vertical.py`). Se reporta la diferencia con GYEC sabiendo que GYEC termina en 2014. No se exige que coincidan; se informa.
6. Se reporta lo que salga, incluso si la ascendente y la descendente siguen sin cuadrar.

**Causa de los fallos de lectura (23:10):**
- No era un límite del servidor. Desde 2025, parte de los interferogramas, sobre todo los antiguos, está en el archivo CEDA (`data.ceda.ac.uk/neodc/comet/...`) y no en `LiCSAR_products.public`.
- La página de cada interferograma indica la ubicación real. `f3d_recortes.py` ahora la lee, igual que LiCSBAS. Prueba de humo: 8 de 8 interferogramas guardados.
- Por eso las corridas M7 de la sesión 2 usaron solo los interferogramas alojados en `.public`, sesgados hacia los más recientes.

### Pre-registro v5 — F4 por transferencia (escrito antes de calcular, 23:20)
Datos nuevos: predicciones oficiales del INOCAR de pleamares y bajamares (26-oct a 13-dic-2026) para Guayaquil-Río y La Libertad, entre otros puertos. Es el plan B de F4 previsto en la sesión 1: predicción armónica + transferencia desde La Libertad.

1. **Dátum en La Libertad:**
   - Modelo armónico (utide) ajustado a UHSLC 091 horario 2016–2025.
   - Se predice para el 26-oct al 13-dic-2026 y se emparejan sus extremos con los del INOCAR en La Libertad (ventana ±2 h).
   - Desplazamiento UHSLC→MLWS = mediana de (INOCAR − utide) en pleamares.
   - Se reporta la diferencia de amplitud como control.
2. **Transferencia de pleamares:**
   - Cada pleamar del INOCAR en Guayaquil-Río se empareja con la pleamar de La Libertad inmediatamente anterior (2 a 6 h antes).
   - Ajuste H_GYE = a + b·H_LL por mínimos cuadrados con las del 26-oct al 19-nov.
   - **Validación** con las del 20-nov al 13-dic: error cuadrático medio y error máximo.
3. **Serie histórica estimada de pleamares en Guayaquil:**
   - Para cada pleamar medida en La Libertad (máximo de cada ciclo de 12,42 h, UHSLC 1993–2026): H_GYE = a + b·H_astro + c·(H_medida − H_astro).
   - H_astro es la pleamar armónica predicha. **Supuesto c = 1:** la anomalía no mareal (El Niño, etc.) llega igual a Guayaquil. Sensibilidad: c = b.
   - Se pasa a MLWS con el desplazamiento del paso 1.
4. **Frecuencia (M5):** días por año con al menos una pleamar estimada ≥ 4,3 / 4,5 / 4,7 / 4,9 m. Todos se reportan.
5. **Futuro (M6 + M5):**
   - Pleamares estimadas 2005–2024, con su tendencia retirada hasta el nivel de 2024, más el ascenso AR6 a 2050 y 2100 (SSP2-4.5 y SSP5-8.5, medianas, en La Libertad).
   - Variante con el hundimiento GYEC (hipotética).
   - Días por año sobre cada umbral.
6. **Limitaciones declaradas:**
   - La transferencia se calibra con 7 semanas de **predicciones**, no de mediciones.
   - El caudal del río (crecidas) no entra.
   - c = 1 es un supuesto.

### Resultados F4b — frecuencia de pleamares sobre umbral en Guayaquil-Río (`scripts/f4b_transferencia.py`)

**1. Dátum (`results/f4b_datum.csv`):**
- El modelo armónico de La Libertad (UHSLC) y la predicción del INOCAR coinciden en 95 pleamares y 94 bajamares.
- Diferencia de nivel: −1,167 m, con dispersión de 2–3 cm. Rango medio: 1,64 m (INOCAR) frente a 1,61 m (utide). Desfase: 2–3 min.
- Queda establecido el enlace UHSLC → MLWS en La Libertad.

**2. Transferencia (`results/f4b_transferencia.csv`):**
- H_GYE = 1,52 + 1,225·H_LL. La pleamar llega a Guayaquil unas 3,5 h después que a La Libertad.
- **Validación** con 47 pleamares no usadas para ajustar: error cuadrático medio de 18 cm, máximo de 35 cm. Es una incertidumbre importante frente a umbrales separados 20 cm.

**3–4. Días por año con al menos una pleamar estimada sobre cada umbral** (c = 1; `results/f4b_dias_umbral.csv`):

| Año | ≥ 4,3 m | ≥ 4,5 m | ≥ 4,7 m | ≥ 4,9 m | ≥ 4,5 m solo marea astronómica |
|---|---|---|---|---|---|
| 1997 (El Niño) | 166 | 97 | 39 | 4 | 48 |
| 1998 (El Niño) | 154 | 78 | 29 | 9 | 45 |
| 2015 (El Niño) | 180 | 80 | 34 | 4 | 56 |
| 2023 (El Niño) | 154 | 66 | 24 | 2 | 38 |
| 2024 | 95 | 42 | 16 | 0 | 45 |
| 2025 | 108 | 41 | 12 | 1 | 42 |
| **2026 (hasta el 31-oct)** | **154** | **89** | **37** | **5** | 42 |

- En años normales hay unos 30–60 días con pleamar ≥ 4,5 m. En años de El Niño ese número se duplica, porque el mar entero está más alto.
- **2026 ya superó a 1997 en días ≥ 4,5 m, con dos meses por contar.**
- Con c = b (la anomalía también se amplifica) 2026 da 97 días; el resultado no cambia.
- Lectura práctica: durante El Niño, el agua real en el río sube por encima de lo que dice la tabla de mareas del INOCAR, que solo predice la marea astronómica.

**5. Futuro** (`results/f4b_futuro.csv`): días por año ≥ umbral, con la variabilidad de 2005–2024 llevada al nivel de 2024 y desplazada por el ascenso del AR6 (medianas):

| Caso | Ascenso desde 2024 | ≥ 4,3 m | ≥ 4,5 m | ≥ 4,7 m | ≥ 4,9 m |
|---|---|---|---|---|---|
| Nivel 2024 | 0 | 134 | 60 | 18 | 1 |
| 2050 SSP2-4.5 | 12 cm | 193 | 98 | 39 | 7 |
| 2050 SSP2-4.5 + hundimiento GYEC (hipotético) | 19 cm | 227 | 129 | 56 | 16 |
| 2050 SSP5-8.5 | 15 cm | 210 | 111 | 47 | 10 |
| 2100 SSP2-4.5 | 44 cm | 318 | 249 | 154 | 72 |
| 2100 SSP5-8.5 | 65 cm | 353 | 322 | 255 | 161 |

**Limitaciones:**
- La transferencia sale de 7 semanas de predicciones, no de mediciones, y tiene un error de 18 cm.
- No incluye el caudal del río ni la lluvia.
- c = 1 es un supuesto.
- El hundimiento de GYEC es de un solo edificio y se supone constante.
- Los umbrales son una familia documentada en prensa, no un umbral oficial.
- **Validación pendiente:** comparar con la serie medida del mareógrafo de Guayaquil cuando se consiga.

### Resultados F3 robusto (M7b; `f3d_recortes.py`, `f3e_sbas.py` → `results/f3e_*`)
- **Descarga completa:** 1999/1999 interferogramas (ascendente), 1318/1319 (descendente norte), 1108/1108 (descendente sur). Recortes en el Release `datos-insar`.
- **Saltos de fase:** 3.852, 1.879 y 1.800 triángulos revisados; se descartaron el 9 %, 7 % y 17 % de los valores píxel-interferograma.
- **Referencia común:** 14.147 píxeles con coherencia ≥ 0,5 en ambas geometrías, el núcleo urbano. Por construcción, **las velocidades son relativas a ese núcleo, no absolutas**. GYEC sugiere que el núcleo mismo podría bajar unos 2 mm/año (dato 2008–2014).

Mediana LOS por zona, en mm/año, con coherencia media ≥ 0,4 (negativo = se aleja del satélite, compatible con hundimiento):

| Zona (aproximada) | Ascendente | Descendente norte | Descendente sur |
|---|---|---|---|
| Sur (Guasmo/Trinitaria) | −1,0 | sin cobertura | −1,7 |
| Centro | +0,2 | sin cobertura | −0,4 |
| Norte (Urdesa/Kennedy) | −0,7 | +0,8 | −0,3 |
| **Samborondón (La Puntilla)** | **−9,3** | **−5,8** | **−4,1** |
| Durán | −2,3 | −5,3 (29 px) | **+29,4 (inconsistente)** |

**Lectura:**
- **Samborondón se aleja del satélite en las tres series** (−4 a −9 mm/año respecto al núcleo urbano). Es la única señal consistente entre geometrías independientes y es compatible con hundimiento de rellenos.
- El resto de Guayaquil queda dentro de ±2 mm/año del núcleo.
- La cifra preliminar de "Durán +24" de la sesión 2 era un artefacto: en la ascendente robusta sale −2,3.
- Durán en el descendente sur (+29) sigue inconsistente; probable salto de fase sistemático a través del río en ese marco. **No se usa.**
- Pendiente:
  - descomposición vertical/este con las nuevas velocidades (adaptar `f3b_vertical.py` a `f3e_*`);
  - paso de relativo a absoluto con una referencia GNSS contemporánea, que no existe en el período 2016–2026;
  - mapa final.

### Cierre de la sesión 3 (00:50)
- Hecho: F4b completa y validada; F3 robusto con descarga completa y primer resultado consistente (Samborondón).
- Errores encontrados y corregidos: ubicación CEDA de los interferogramas (causa de los fallos de la sesión 2).
- Máquinas: hasta 4 a la vez (tope). La corrida obsoleta M7 del marco sur (49058665416) terminó sola; no se canceló nada.

---

## Sesión 4 — lunes 2026-12-14 (≈ 10:25): prueba de cierre con altimetría C3S

### Pre-registro v6 (M3 adaptado al dato recibido), escrito antes de calcular
Luis entregó altimetría **C3S vDT2021** (no CMEMS L4), diaria, de 1993-01 a 2023-09. La celda de La Libertad está a unos 15 km del mareógrafo. Cambios frente a M3 v1, todos forzados por el dato:

1. **Producto:** C3S "two-satellite" en lugar de CMEMS L4. Es el recomendado para tendencias, así que la regla de cierre no cambia.
2. **Serie de altimetría:** media mensual de la celda más cercana, que está dentro de los 30 km de M3. **Sensibilidad:** la media de 1°.
3. **Ventana:** meses comunes de 1993-01 a 2023-08 con el mareógrafo (PSMSL 2348 en La Libertad; 1472 en Santa Cruz, sensibilidad 1645 Baltra).
4. **Suelo estimado:** VLM_est = tendencia(altimetría − mareógrafo), con el mismo modelo ARMA(1,1) + ciclos de M1. Positivo = el suelo sube.
5. **Comparación con GNSS:**
   - Santa Cruz: GLPS 2012–2022 (un tramo), con la diferencia calculada en la ventana completa y en 2012–2022.
   - La Libertad: SEEC tiene dos tramos separados por el sismo del 16-abr-2016. Se calcula la diferencia en 2012-01..2016-03 y en 2016-05..2022-04 y se compara cada una con su tramo GNSS.
   - En la ventana completa no hay GNSS contemporáneo: se reporta el VLM estimado sin "cierre".
   - Regla de cierre: |VLM_est − VLM_GNSS| ≤ 2·√(σ₁² + σ₂²).
6. **Limitación declarada:** el DUACS quita el efecto de presión y viento (DAC) y el mareógrafo no; no se corrige. Se espera un efecto pequeño en tendencias.

### Resultados F2 — cierre (`scripts/f2b_cierre_c3s.py` → `results/f2b_*`; `scripts/f2c_escalon_sismo.py`)
En mm/año. Suelo estimado = tendencia(altimetría − mareógrafo), positivo = sube; ±1σ para el suelo y IC 95 % para las tendencias.

| Sitio | Ventana | Altimetría | Mareógrafo | Suelo estimado | GNSS | ¿Cierra (2σ)? |
|---|---|---|---|---|---|---|
| La Libertad | 1993–2023 | +2,4 (±2,1) | +3,3 (±2,3) | **−0,9 ± 0,5** | (no hay GNSS contemporáneo) | — |
| La Libertad | dic-2012 a mar-2016 | | | −4,0 ± 2,6 | SEEC −1,5 ± 1,1 | sí |
| La Libertad | may-2016 a abr-2022 | | | −0,5 ± 1,2 | SEEC +2,9 ± 1,4 | sí, justo (diferencia 3,4; límite 3,6) |
| Santa Cruz | 1993–2023 | +2,2 (±2,4) | +2,1 (±2,8) | +0,1 ± 0,4 | — | — |
| Santa Cruz | 2003–2022 | | | 0,0 ± 0,6 | GLPS −1,1 ± 0,5 | sí |
| Santa Cruz | nov-2012 a abr-2022 | | | −0,6 ± 0,6 | GLPS −1,1 ± 0,3 | sí |

- **Cierra en todas las ventanas con GNSS** (también con la media de 1° y con Baltra-B en lugar de Santa Cruz; ver CSV).
- **Balance de La Libertad 1993–2023:** el mar sube +2,4 mm/año respecto al centro de la Tierra (satélite), el suelo del mareógrafo baja −0,9 ± 0,5 mm/año, y para la costa el mar sube +3,3 mm/año. Los números cuadran: 2,4 + 0,9 ≈ 3,3.
- **Tensión:** después del sismo de 2016, SEEC indica que el suelo sube 2,9 mm/año, pero el mareógrafo frente al satélite da −0,5 ± 1,2. Cierra solo en el límite. Posibles causas: SEEC (sobre un edificio, a 400 m) no se mueve igual que el muelle del mareógrafo, o la serie posterior al sismo es corta (6 años, con El Niño 2023 al final).
- **Escalón en el sismo (descriptivo, no pre-registrado como prueba):** la diferencia altimetría − mareógrafo en La Libertad sube 13,5 ± 5,9 mm (12 meses a cada lado) o 7,3 ± 4,0 mm (24 meses) entre antes y después de abril de 2016. En Santa Cruz, que sirve de control lejano, no cambia (+2,9 ± 6,6 y −1,0 ± 4,5 mm). Es compatible con un levantamiento cosísmico del mareógrafo de alrededor de 1 cm, pero sugerente, no concluyente.
- **Consecuencia para Guayaquil:** la tendencia "de fondo" del océano frente a Ecuador en 1993–2023 es de unos 2,4 mm/año, con IC ±2,1. El resto del ascenso que ve cada lugar depende de su propio suelo.

---

## Sesión 5 — lunes 2026-12-14, 10:27 → 13:27

### Pre-registro v7 (F3, vertical/este a partir de M7b), escrito antes de calcular
1. **Entrada:** `results/f3e_*.npz`, con velocidad LOS relativa a la referencia común (núcleo urbano coherente), su error estándar y los vectores E/N/U de LiCSAR.
2. **Mosaico descendente:**
   - Los dos marcos descendentes se llevan a la malla del ascendente.
   - Donde se solapan, se usa el valor con menor error estándar.
   - Antes se resta la mediana de la diferencia norte − sur en el solape. Por construcción debería ser cerca de 0, porque ambos usan la misma referencia; se reporta.
3. **Máscara:** coherencia media ≥ 0,4 en la geometría ascendente **y** en la descendente usada.
4. **Descomposición:** se resuelve el sistema 2×2 por píxel con E y U, suponiendo movimiento norte = 0. El error vertical se propaga de los errores LOS, suponiendo errores independientes.
5. **Resultados:**
   - mediana vertical por zona (mismas cajas aproximadas de `f3c_mapas_los.py`);
   - mapa;
   - comparación con GYEC, sabiendo que GYEC es de 2008–2014 y el radar de 2016–2026, y que ambos están en marcos de referencia distintos: relativo frente a absoluto.
6. **Durán** se reporta, pero se marca como no confiable si los dos marcos descendentes difieren en más de 10 mm/año LOS en esa zona.

### Resultados F3 — velocidad vertical (`scripts/f3f_vertical.py` → `results/f3f_*`)
- Mosaico descendente: el desplazamiento norte − sur en el solape es +0,9 mm/año LOS (7.800 píxeles). Cerca de 0, como se esperaba.
- 18.449 píxeles con velocidad vertical (unos 110 m cada uno).
- **Filtro v7b (agregado DESPUÉS de ver los datos; motivo declarado):**
  - Apareció un foco de −60 mm/año en el suroeste (2,238° S, 79,923° O) que solo veía la ascendente, con 97 interferogramas y error de ±52 mm/año. La descendente, con 467, daba +2,6 ± 6.
  - Se añadió como filtro de fiabilidad: error vertical ≤ 5 mm/año y mismo signo en ambas geometrías cuando |LOS| > 3 mm/año.
  - Se reportan las dos versiones (`f3f_zonas.csv`). El filtro no cambia ninguna zona confiable; solo elimina ese artefacto y Durán.

Mediana vertical por zona, en mm/año, **relativa al núcleo urbano coherente**:

| Zona | Sin filtro | Con filtro v7b | Píxeles | ¿Confiable (regla v7.6)? |
|---|---|---|---|---|
| Sur (Guasmo/Trinitaria aprox.) | −1,2 | −1,0 | 2.555 / 2.419 | sí |
| Centro | +0,4 | +0,4 | 610 | sí |
| Norte (Urdesa/Kennedy aprox.) | 0,0 | 0,0 | 1.869 | sí |
| **Samborondón (La Puntilla aprox.)** | **−9,1** | **−9,1** | 504 | sí |
| Durán | +16,9 | (19 px) | 1.472 | **no**: los dos marcos descendentes discrepan en 35 mm/año |

**Focos de hundimiento** (descriptivo: grupos conectados de ≥ 20 píxeles fiables con < −5 mm/año; `f3f_focos.csv`):
1. Samborondón, alrededor de 2,036° S, 79,869° O: 3,7 km², mediana −10,2 mm/año (p10 −15,4).
2. Suroeste de Guayaquil, en la margen del Estero Salado (2,219° S, 79,941° O y 2,218° S, 79,925° O): 2,9 + 2,5 km², alrededor de −7 mm/año. Concuerda en lugar y signo con la zona "Suroeste de Guayaquil" de Cuervas-Mons et al. (2021, Envisat 2003–05).
3. Focos menores al norte de Samborondón y cerca de Durán (0,3–1 km²).

**Sobre GYEC:** el radar da +0,2 mm/año en GYEC respecto al núcleo; es lógico, porque GYEC está dentro del núcleo de referencia. GNSS 2008–2014 da −1,8 mm/año absoluto. **Si** ese hundimiento del núcleo siguiera igual en 2016–2026 (supuesto no verificable sin GNSS contemporáneo), los valores absolutos serían unos 1,8 mm/año más negativos: Samborondón alrededor de −11 mm/año.

**Precisión (sesión 5):** la sensibilidad a El Niño reportada en la sesión 2 como "32–45 mm por °C" es, revisada en `f1_tendencias.csv`, de **31–46 mm/°C** con Niño 1+2 (ERSST y CPC, lag 0, todas las estaciones y ventanas). Con el ONI sale 51–77 mm/°C, porque es otro índice y con menor amplitud frente a Ecuador.

### Reproducibilidad y guía de auditoría (sesión 5)
- `reproducir.sh` → `scripts/reproducir_todo.sh` → `scripts/verificar_reproduccion.py`: recalcula 23 archivos de resultados desde los datos crudos y los compara con los guardados. En local: **23/23 idénticos** dentro de la tolerancia (0,01 + 0,5 %).
- Versiones de librerías fijadas en `requirements.txt`.
- `GUIA-AUDITORIA.md`: 13 afirmaciones con su script y archivo, puntos a revisar y lo que el trabajo NO afirma.
- **Paper (sesión 5):** borrador completo ES y EN (`paper/main_es.tex`, `paper/main.tex`; 9 páginas cada uno; 4 figuras de `results/`; 19 referencias). Los DOI se verificaron uno por uno contra Crossref, DataCite o doi.org.
- **Reproducción en GitHub Actions** (corrida 49323231931, máquina limpia, desde los datos crudos y el Release): **23/23 archivos idénticos**, 0 diferencias.
- **Prueba de sabotaje:** en una copia aparte del proyecto se subió +300 mm un solo mes de La Libertad (2010-01). El verificador marcó como `DIFIERE` los 4 archivos que recalcula `f1_tendencias.py` (tendencias, anomalías, eventos, escalones). La verificación detecta cambios en los datos.
- Prompt de auditoría para Gemini Hydrogen guardado en el proyecto de Claude (`claude/prompt-gemini-auditoria-nivel-mar.md`).

### Pre-registro v8 (escrito antes de calcular, sesión 5)
**A. Transferencia armónica (sensibilidad de F4b; la principal sigue siendo la lineal v5)**
1. Con UTide se ajustan constantes armónicas de Guayaquil-Río a partir de las pleamares y bajamares predichas por el INOCAR del 26-oct al 19-nov (tiempos irregulares).
   - Componentes: M2, S2, N2, K1, O1, M4, MS4, MN4, M6. Las de aguas someras (M4, MS4, MN4, M6) se incluyen porque el estuario deforma la onda.
2. **Validación** con los extremos del 20-nov al 13-dic. Se predice la serie a 1 minuto, se toman sus extremos y se emparejan (±2 h). Se reportan el error cuadrático medio y el máximo, en altura y en hora, igual que la lineal.
3. Si el error de pleamares baja del de la lineal (18 cm), se recalculan los días por año con H_GYE = H_astro,GYE(t) + c·anomalía_LL(t − 3,5 h) y c = 1, como **variante reportada junto a la principal**. No reemplaza a la principal.
4. **Límite declarado:** 7 semanas no separan K2 de S2 ni P1 de K1. Las constantes valen solo para reproducir la tabla del INOCAR, no son un análisis armónico oficial.

**B. Discrepancia con el ERFEN (descriptivo):** para agosto de 2026 en La Libertad se calculan:
- media mensual menos la climatología 1993–2024 del mismo mes, sin quitar la tendencia;
- máximo de la media diaria menos esa climatología;
- lo mismo con la tendencia quitada (M4).

El objetivo es ver qué definición se acerca a los 40 cm reportados.

### Resultados v8
**A. Transferencia armónica** (`scripts/f4c_transferencia_armonica.py` → `results/f4c_*`):
- Ajustada solo con extremos predichos, en validación da un error de 33 cm en pleamares (máximo 57), 54 cm en bajamares y unos 80 min en la hora.
- **No mejora** a la lineal (18 cm). Según la regla v8 A.3 no se calcula la variante de días.
- Conclusión: con 7 semanas de solo pleamares y bajamares, un modelo armónico propio de Guayaquil no es fiable. Para mejorar la transferencia hace falta la serie horaria (medida o predicha) de Guayaquil-Río.

**B. Discrepancia con el ERFEN** (`scripts/f1d_erfen_agosto2026.py` → `results/f1d_erfen.csv`). Anomalía de agosto de 2026 en La Libertad según la definición:

| Definición | cm |
|---|---|
| media de agosto menos climatología 1993–2024, sin quitar tendencia | 25,0 |
| máximo de la media diaria de agosto menos climatología diaria 1993–2024 | 32,8 |
| media diaria del 20-ago menos climatología diaria | 25,0 |
| media de agosto menos (tendencia 1993–2024 + climatología) | 19,6 |
| media de agosto menos climatología 1981–2010 | 28,2 |
| (M4 principal, con la tendencia de la ventana completa) | 15 |

- La cifra baja de M4 (15 cm) se debe sobre todo a que la tendencia de la ventana completa (5,3 mm/año) está inflada por los escalones de dátum. Extrapolada a 2026, sube la línea base.
- Para eventos recientes, la base 1993–2024 (`f1c`) es la más adecuada; está reportada como sensibilidad.
- Con definiciones simples se llega a 25–33 cm. Los 40 cm del ERFEN pueden venir de otra climatología, de otra estación costera o de valores diarios u horarios máximos. **No se puede reproducir con los datos públicos de La Libertad**, y queda dicho.

### Pre-registro v9 (escrito antes de calcular): radar relativo → absoluto con GUEC
- SIRGAS2022 incluye **GUEC** (sur de Guayaquil, 2,2717° S, 79,9040° O), con −2,09 ± 0,61 mm/año (2014-10 a 2019-05) y −2,09 ± 0,78 (2019-05 a 2020-09). Se solapa con el radar 2016–2026.
- **Ancla:** desplazamiento = v_GUEC − mediana(v_radar,rel) en una ventana de 5 × 5 píxeles (~550 m) centrada en GUEC, con píxeles fiables (v7b).
- Absoluto = relativo + desplazamiento. Incertidumbre del ancla = √(σ_GUEC² + (1,4826·MAD/√n)²).
- **Control independiente:** el valor absoluto resultante en GYEC se compara con su GNSS de 2008–2014 (−1,79 ± 0,72). No es contemporáneo, así que solo es indicativo.
- **Supuesto declarado:** el monumento de GUEC se mueve como el terreno de los píxeles de su entorno y el ritmo de 2014–2020 vale para 2016–2026.

### Resultados v9 — radar en valores absolutos (`scripts/f3g_absoluto_guec.py` → `results/f3g_*`)
- **Validación independiente:**
  - En GUEC (no usada como referencia) el radar da −1,89 mm/año relativo (7 píxeles fiables en ~550 m); el GNSS da −2,09 ± 0,78 (2014–2020).
  - Diferencia: −0,20 ± 0,81 mm/año. **El radar coincide con el GNSS** y la referencia común (núcleo urbano) es prácticamente estable en términos absolutos.
- En GYEC el absoluto da −0,05 mm/año (2016–2026), frente a −1,79 ± 0,87 del GNSS de 2008–2014. No es contemporáneo; la diferencia (1,7) está dentro de 2σ combinada.
- **Velocidad vertical absoluta 2016–2026, en mm/año (ancla ±0,8):**

| Zona | mm/año |
|---|---|
| Sur | −1,3 |
| Centro | +0,2 |
| Norte | −0,2 |
| **Samborondón** | **−9,3** |
| Foco La Puntilla (3,7 km²) | −10,4 |
| Focos del suroeste, margen del Estero Salado | −7,0 a −7,4 |

### Pre-registro v10 (descriptivo, escrito antes de calcular): series de tiempo por zona
- Para cada marco y cada zona (las cajas de `f3f`) y por cada interferograma: mediana del desplazamiento LOS en los píxeles fiables de la zona, menos la mediana de la referencia común (igual que en M7b).
- Serie temporal por fecha con la inversión SBAS clásica (mínimos cuadrados de incrementos entre fechas consecutivas, primera fecha = 0, sin regularización). Si la red tiene componentes desconectadas, se usa la componente más grande.
- Se reporta la curva de desplazamiento acumulado por zona y geometría y la pendiente lineal. Se compara con la velocidad de `f3e`; deberían coincidir.
- Solo se mira si la subsidencia es aproximadamente lineal o tiene saltos. No cambia ninguna cifra principal.

### Hallazgo crítico y pre-registro v11 (sensibilidad obligatoria, escrita antes de recalcular)
- Las series de tiempo por zona (v10), que **no** aplican el filtro de cierre de triángulos, dan para Samborondón pendientes LOS de +3,5 (asc), −0,6 (desc N) y +17,7 (desc S) mm/año. Con filtro (M7b) eran −9,3, −5,8 y −4,1.
- Diagnóstico en la ascendente:
  - sin filtro, la mediana por píxel de Samborondón es +5,0 mm/año; con filtro, −9,3;
  - el filtro descarta el 20 % de los valores de esa zona, contra el 9 % de la escena;
  - en toda la escena ascendente, el filtro desplaza la velocidad −2,2 mm/año en píxeles de coherencia 0,4–0,5 y −1,4 en 0,5–0,6, y casi nada en coherencia ≥ 0,6. En la descendente no hay desplazamiento sistemático.
- **Conclusión provisional:** en zonas de baja coherencia, el resultado M7b depende del filtro. **La cifra de Samborondón (−9 mm/año) no es robusta frente al método** y no puede afirmarse como está.
- **v11:** `f3e_sbas.py` guarda también la velocidad **sin** filtro (misma referencia común) y `f3f_vertical.py` reporta la vertical y los focos en las dos versiones. Una zona se declara "con hundimiento robusto" solo si ambas versiones dan < −3 mm/año y el mismo signo. Si no, queda "indeterminada".

### Resultados v10/v11 — robustez del hundimiento (`f3h_series_zonas.py`, `f3i_robustez.py`)
| Zona | Con filtro | Sin filtro | Clase |
|---|---|---|---|
| Sur (aprox.) | −1,05 | −4,03 | indeterminada |
| Centro | +0,42 | −0,97 | estable |
| Norte | −0,04 | −0,33 | estable |
| Durán | (no confiable) | | indeterminada |
| **Samborondón** | **−9,13** | **+3,20** | **indeterminada** |

- **Focos robustos** (< −3 mm/año en ambas versiones), por área:
  1. Suroeste de Guayaquil, 2,213° S, 79,931° O: **10,0 km²**, −5,3 / −7,1 mm/año. Es la margen del Estero Salado, zona Isla Trinitaria/Suburbio aproximada.
  2. 2,236° S, 79,909° O: 1,9 km², −4,5 / −7,1.
  3. Varios de 0,3–0,8 km² a lo largo del Estero Salado y parches pequeños en Samborondón.
- **GUEC:** con filtro −1,89, sin filtro −4,60, GNSS −2,09 ± 0,78. En ese punto la versión con filtro coincide con el GNSS y la sin filtro no (diferencia 2,5, mayor que 2σ).
- **Corrección de conclusiones anteriores:** lo que este diario dijo en las sesiones 3 y 5 sobre Samborondón ("la única señal consistente", "−9 mm/año") queda **corregido**: no es robusto frente al método. El hallazgo firme de hundimiento es el suroeste (Estero Salado).
- Paper, guía y REVIEW actualizados en consecuencia.

- Reproducción en GitHub Actions (corrida 49328926039, 14-dic 11:08 hora Ecuador): 37/37 archivos idénticos.

### Pre-registro v12 (14-dic 11:30, antes de calcular): ¿por qué sesga el filtro?
Es un diagnóstico **descriptivo**, decidido después de ver v11; no cambia ninguna cifra del paper.
- Para cada zona (las 5 de `f3f`) y cada marco, sobre los píxeles de la zona con dato, separar las observaciones (píxel × interferograma) en **descartadas** por el filtro de cierre de triángulos y **conservadas**.
- Comparar la tasa media (desplazamiento / Δt, mm/año, positiva = acercamiento al satélite) de ambos grupos.
- Calcular la fracción descartada según el mes de la primera fecha del interferograma.
- **Hipótesis:** en Samborondón ascendente, el filtro descarta sobre todo observaciones de tasa positiva, concentradas en algunos meses (por ejemplo, la temporada lluviosa, ene–abr). Si fuera así, el sesgo es un efecto de selección del filtro y no un hundimiento real.
- Script: `scripts/f3j_diagnostico_filtro.py` → `results/f3j_diagnostico.csv`, `results/f3j_por_mes.csv`.

### Resultados v12 (`f3j_diagnostico_filtro.py`)
- **Samborondón** (coherencia 0,25–0,28):
  - El filtro descarta el 14–26 % de las observaciones: el 32–67 % en ene–mar y solo el 2–22 % en jul–nov.
  - Las descartadas tienen tasa +34 (ascendente) y +33 (descendente sur) mm/año; las conservadas, −23 a −26.
  - **Se confirma la hipótesis:** el filtro se queda con la época seca y fabrica hundimiento.
  - Es compatible con el sesgo de fase de interferogramas cortos multivista (Maghsoudi et al. 2022, doi:10.1016/j.rse.2022.113022, verificado).
- **Foco robusto suroeste** (caja ±0,015°, coherencia 0,53–0,67): descarta < 2 %, sin patrón estacional. El hallazgo robusto queda reforzado.
- **Limitación agregada al paper:** no corregimos el sesgo de fase, que también puede afectar a la versión sin filtro.
- Paper ES/EN actualizado (10 páginas) y guía con la afirmación A8c.

### v13 (14-dic 11:55): reproducibilidad entre procesadores
- En GitHub Actions (corrida 49334579275) tres archivos difirieron: `f1_tendencias.csv`, `f1b_sensibilidad_escalones.csv` y `f2b_cierre.csv`. La corrida anterior (49328926039), con el mismo código, había dado 0 diferencias.
- **Causa:** el optimizador del modelo ARMA se detiene un poco antes del óptimo, y dónde se detiene depende del procesador (núcleos de álgebra lineal distintos). Lo reproduje localmente forzando otro núcleo (`OPENBLAS_CORETYPE=Haswell`): 7 celdas cambian hasta 0,08 mm/año, todas en filas de sensibilidad con desfases 2–3 que el paper no cita.
- **Arreglo:** después del ajuste original se agrega un refinamiento de Newton desde ese punto, con tolerancia 1e-12, en `ajustar` (f1) y en f1b. No cambia el modelo, solo asegura que se llegue al óptimo.
- **Comprobación:** con el refinamiento, ambos núcleos dan resultados idénticos (0 celdas fuera de tolerancia), y también idénticos a los publicados.
- **Corrección del comprobante anterior:** la primera prueba con Newton dio "0 diferencias" en falso. Newton fallaba en un ajuste (error de Schur) y el archivo no se reescribía. Se reemplazó por una función `refinar`, que prueba Newton, luego BFGS estricto, y conserva el ajuste original si ambos fallan o empeoran la verosimilitud.
- **Con `refinar`:**
  - Los dos núcleos (normal y `OPENBLAS_CORETYPE=Haswell` con 1 hilo) coinciden en `f1_tendencias.csv`, con una diferencia máxima de 0,001.
  - Frente a los valores publicados, 24 celdas cambian hasta 0,10 mm/año. Los publicados estaban un poco antes del óptimo.
- **Cifras del paper que cambian:**
  - Tendencia larga: de "−1,0 a +5,3" pasa a **"−1,1 a +5,3"** (544, M1 1949–1994: −1,031 → −1,091).
  - Cierre SEEC 2012–2016: de "−4,0 ± 2,6" pasa a **"−3,9 ± 2,6"**.
  - Las demás cifras citadas (tabla de tendencias, cierre 1993–2023, picos de El Niño, 31–46 mm/°C) no cambian al redondear.
- Se actualizan los resultados guardados de f1, f1b, f1c y f2b, y se relanza la reproducción en Actions para confirmar que coincide entre procesadores.
- Reproducción en GitHub Actions tras v13 (corrida 49342555596, 14-dic): **39/39 idénticos**, en otro procesador.

### Resumen de la sesión 7 (14-dic, 10:27–13:27, hora Ecuador)
- **v11:** Samborondón pasa a "indeterminado". El hundimiento robusto es el suroeste de Guayaquil (margen del Estero Salado), ~10 km² a −5/−7 mm/año. Corregidos el paper, la guía, el README y el REVIEW.
- **v12:** el mecanismo del sesgo es una selección estacional del filtro en zonas de baja coherencia. Se agregó la referencia Maghsoudi et al. 2022 (ahora son 20 referencias, ordenadas por primera cita).
- **v13:** el ajuste ARMA se refina hasta el óptimo y ya no depende del procesador. Dos cifras se ajustan en el último decimal (−1,1 y −3,9).
- **Reproducción:** 39/39 local y 39/39 en Actions (corrida 49342555596). Máximo 1 máquina a la vez.
- **Paper:** 10 páginas en español y 9 en inglés, recompilados. Prompt de auditoría para Gemini actualizado en el Proyecto (v11–v13).
- **Pendiente:** auditoría de Gemini Hydrogen; luego, respuesta a la auditoría y subida a Zenodo (otra sesión).

## Auditoría de Gemini Hydrogen (14-dic-2026) y v14
- Informe guardado en `problems/sea-level-gulf-guayaquil/auditoria/2026-12-14-gemini-hydrogen.md`.
- **Resultado:** 12 afirmaciones correctas, 6 dudosas, 0 incorrectas. Sabotajes 2/2 detectados. Reprodujo 37/39 con otro pandas: 1 diferencia de encabezado y 1 de IC en un tramo de 24 meses.
- **v14 — cambios en respuesta a la auditoría** (todos después de verla; la respuesta punto por punto está en `auditoria/RESPUESTA.md`):
  1. **Error de la versión sin filtro (A8b).** `f3e` calcula `se_sin_filtro` con los residuos de la versión sin filtro, y `f3f` lo usa con `F3_SIN_FILTRO=1`.
     - Efecto: Samborondón sin filtro pasa de +3,20 a +3,14.
     - Se pierde un foco robusto de 0,27 km² (−79,770; −2,144).
     - El foco del suroeste y las demás zonas no cambian.
  2. **Sigma de GNSS (A7).** SIRGAS2022 impone la misma velocidad en los tramos de una estación; se usa la mayor sigma de esos tramos (GYEC ±0,87; GUEC ±0,78, sin cambio). Unificado en `f5` y `f3g`.
  3. **Días por año (A11).** El rango "30–60 en años normales" era impreciso. Nuevo `f4d_resumen_dias.py`: en años sin El Niño fuerte (cobertura ≥ 90 %), mediana 44, p10–p90 de 29 a 56, extremos 26 (1996) y 71 (2014). Con El Niño fuerte (1997, 1998, 2015, 2023): 66–97, mediana 79.
  4. **GUEC (A8d).** Texto matizado: un solo punto con GNSS hasta 2020 no justifica preferir la versión con filtro en general; leer las cifras como absolutas supone que el ancla vale para toda la ciudad.
  5. **El Niño 1997–98 (A4).** 34–37 cm en La Libertad y 38–39 en Galápagos; el resumen aclara que 39 es Galápagos.
  6. **ERSST.** La cita pasa a ERSSTv6 (Huang et al. 2025, J. Climate 38, 1105–1121, doi:10.1175/JCLI-D-23-0707.1, verificado en Crossref).
  7. **Código.** `f2b` escribe el índice sin nombre (compatibilidad entre versiones de pandas). Se dejó de versionar `__pycache__`.
- **No se cambia:**
  - La mención "Claude Opus 5.5": es el modelo real de esta sesión.
  - El modo append de `f1_escalones.txt`: un archivo incompleto lo detectaría el verificador.
  - A10: la limitación de calibrar con predicciones ya está declarada y no tiene arreglo con datos públicos.
  - La diferencia de IC en el tramo de 24 meses (Santa Cruz con Baltra-B 2003–2008) no cambia ninguna conclusión. Se registra como sensibilidad numérica de un tramo corto.
- Reproducción tras v14: 40/40 local y 40/40 en GitHub Actions (corrida 49369122893).
