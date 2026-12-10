# Diario — Corrosividad atmosférica del acero y del galvanizado en el Ecuador (ISO 9223)

**Fecha:** 2026-12-09 (hora de Ecuador, UTC−5)
**Autor del proyecto:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090)
**Sesión:** Claude (Opus 5.5). Primera sesión: disección, revisión de literatura, subproblemas y hoja de ruta. **No se ha calculado nada todavía.**
**Código (cuando lo haya):** `problems/atmospheric-corrosivity-ecuador/`
**Problema hermano (referencia de estilo):** `problems/cold-formed-distortional-buckling/` (DOI 10.5281/zenodo.24990340)

> Regla de esta sesión: ningún número propio sin script. Todos los números de este diario vienen de fuentes publicadas, y cada uno lleva su enlace. Se marcan así:
> **[PUBLICADO]** sale de una fuente leída · **[SUPUESTO]** es una decisión nuestra que habrá que justificar · **[HIPÓTESIS]** es lo que se quiere probar.

---

## 1. Disección en español sencillo

### 1.1 Qué es la corrosión atmosférica

La **corrosión** es el metal que vuelve a su estado natural, que es el óxido. Para que ocurra hacen falta **agua** y algo que conduzca la electricidad entre zonas del metal (un **electrolito**, que es agua con sales disueltas).

Al aire libre ese electrolito es una **película finísima de agua** sobre la pieza. Se forma por rocío, lluvia o niebla, o porque la humedad del aire es alta.

**Analogía de planta:** piense en una línea de decapado. El acero no se ataca mientras está seco en el patio, sino cuando entra a la tina. En la atmósfera, la "tina" es esa película de agua; cuánto tiempo está mojada la pieza y qué tan "sucia" está el agua decide cuánto metal se pierde.

Tres factores mandan:

- **Tiempo de humectación (TOW, *time of wetness*):** horas al año en que la superficie está mojada. La norma lo aproxima como las horas con humedad relativa (HR) mayor a 80 % y temperatura mayor a 0 °C. Es el **tiempo que la pieza pasa dentro de la tina**.
- **Cloruros (Cl⁻):** sal marina que el viento lleva tierra adentro. Se mide como **depósito**, en mg de cloruro por m² por día (mg/m²·d). Hace el agua mucho más conductora y rompe la capa protectora de óxido. Es **echarle sal a la tina**.
- **Dióxido de azufre (SO₂):** gas de la quema de combustibles (refinerías, termoeléctricas, tráfico pesado). Al disolverse forma ácido. También se mide como depósito, en mg/m²·d. Es **ponerle ácido a la tina**.

### 1.2 El galvanizado

El **galvanizado en caliente** es una capa de **zinc** sobre el acero, obtenida sumergiendo la pieza en zinc fundido. El zinc protege de dos maneras:

- **Como barrera:** tapa el acero.
- **Como ánodo de sacrificio:** si hay un rayón, el zinc se corroe primero y "se sacrifica" por el acero.

El zinc se corroe mucho más lento que el acero, pero sí se gasta. **La vida útil del galvanizado** es, en primera aproximación, *espesor de zinc ÷ velocidad de pérdida de zinc*. Es como un **ánodo de sacrificio en un tanque**: dura según su espesor y según qué tan agresiva sea el agua.

### 1.3 Cómo funciona la ISO 9223:2012

La **ISO 9223:2012** (*Corrosion of metals and alloys — Corrosivity of atmospheres — Classification, determination and estimation*) es la norma internacional que **clasifica qué tan agresivo es un ambiente** en seis categorías, de C1 (muy baja) a CX (extrema). La edición de 2012 es la vigente y fue confirmada en 2022.

Ofrece **dos caminos** para asignar la categoría:

1. **Medir (el camino patrón).** Se expone durante **un año** una probeta (placa de ensayo) de acero, zinc, cobre o aluminio, y se pesa cuánto metal perdió. La pérdida del primer año define la categoría.
2. **Estimar con datos del ambiente.** Si no hay probetas, se usan las **funciones dosis-respuesta (FDR)**: ecuaciones que calculan la pérdida del primer año a partir de:
   - temperatura (T),
   - humedad relativa (HR),
   - depósito de SO₂ (llamado *Pd*),
   - depósito de cloruros (llamado *Sd*).

   "Dosis" es cuánta agresión recibe el metal; "respuesta" es cuánto se corroe.

**Analogía:** el camino 1 es hacer el ensayo en el laboratorio de la planta. El camino 2 es estimar el resultado con una correlación del proceso. La correlación es más barata, pero solo vale dentro del rango de datos con que se ajustó. La norma dice que la estimación tiene una incertidumbre mucho mayor que la medición.

**Categorías por pérdida del primer año [PUBLICADO]:** valores de la ISO 9223:2012 reproducidos en la Tabla 1 de PMC8467660 (<https://pmc.ncbi.nlm.nih.gov/articles/PMC8467660/>).

| Categoría | Corrosividad | Acero al carbono (µm/año) | Zinc (µm/año) |
|---|---|---|---|
| C1 | muy baja | ≤ 1,3 | ≤ 0,1 |
| C2 | baja | 1,3 – 25 | 0,1 – 0,7 |
| C3 | media | 25 – 50 | 0,7 – 2,1 |
| C4 | alta | 50 – 80 | 2,1 – 4,2 |
| C5 | muy alta | 80 – 200 | 4,2 – 8,4 |
| CX | extrema | 200 – 700 | 8,4 – 25 |

(µm/año = micras de metal perdidas por año.)

**Vida del galvanizado por categoría [PUBLICADO]:** HDGASA (Asociación de Galvanizadores de Sudáfrica), Info Sheet No. 8. Son años hasta el primer mantenimiento, para un recubrimiento de **85 µm** (acero de más de 6 mm de espesor).

| Categoría | Vida típica del galvanizado en caliente |
|---|---|
| C3 | 40 a más de 80 años |
| C4 | 20 – 40 años |
| C5 | 10 – 20 años |
| CX | 3,4 – 10 años |

En palabras de auditoría: **la misma pieza galvanizada que dura medio siglo en Quito puede durar menos de diez años a pocos metros del mar en Salinas.** Pedir el mismo espesor en los dos sitios es sobre-especificar en uno y quedarse corto en el otro.

> **Pendiente de verificar:** los coeficientes exactos de las FDR de la ISO 9223:2012 (acero, zinc, cobre, aluminio). La norma es de pago y **no encontré una copia abierta y textual de las ecuaciones**. No las voy a escribir de memoria. Ver §6, "lo que necesito de Luis".

### 1.4 Diagrama del flujo

```mermaid
flowchart LR
    A["Clima<br/>(T, HR horaria)"] --> B["Tiempo de humectación<br/>TOW: horas con HR>80% y T>0°C"]
    M["Mar + viento<br/>(distancia a la costa)"] --> C["Depósito de cloruros<br/>Sd, mg/m²·d"]
    I["Industria, tráfico,<br/>refinerías"] --> D["Depósito de SO₂<br/>Pd, mg/m²·d"]
    A --> E
    B --> E["Función dosis-respuesta<br/>ISO 9223 (o medición con probetas)"]
    C --> E
    D --> E
    E --> F["Pérdida del 1er año<br/>acero y zinc, µm/año"]
    F --> G["Categoría C1…CX"]
    G --> H["Vida del galvanizado<br/>≈ espesor de zinc ÷ pérdida de zinc"]
    H --> J["Decisión de auditoría:<br/>¿el espesor pedido alcanza<br/>para la vida de diseño?"]
```

### 1.5 Por qué importa en el Ecuador

El país tiene en poca distancia casi todos los ambientes de la tabla:

- **Costa:** caliente y húmeda; cerca del mar llegan cloruros. Por ejemplo Salinas, Manta, Puerto López y Esmeraldas, esta última con refinería, es decir, con SO₂.
- **Sierra:** fría y más seca; corrosión baja salvo puntos urbanos con tráfico (Quito).
- **Oriente:** muy húmedo pero lejos del mar; tiene SO₂ local de la actividad petrolera.
- **Galápagos:** marino, con instalaciones aisladas donde reponer una estructura es caro.

Un mapa grueso, o la idea de "costa = agresivo, sierra = suave", esconde diferencias de un factor de 10 en la vida del galvanizado.

---

## 2. Revisión de literatura (fuentes verificadas)

Leyenda:

- **Leído:** abrí el texto.
- **Verificado:** el DOI y los metadatos se comprobaron en Crossref o en el repositorio de origen.
- **Solo resumen/fragmento:** no pude abrir el documento completo.

### 2.1 MICAT: el antecedente principal

El **MICAT** (Mapa Iberoamericano de Corrosividad Atmosférica) arrancó en 1988 con apoyo del programa CYTED: 14 países y unas 70 estaciones. **El Ecuador participó.**

- **Morcillo, Chico, de la Fuente, Simancas (2012).** *Looking Back on Contributions in the Field of Atmospheric Corrosion Offered by the MICAT Ibero-American Testing Network.* Int. J. Corrosion 2012, 1–24. DOI **10.1155/2012/824365** (verificado). Copia abierta: <https://core.ac.uk/download/36113601.pdf>.
  - Leído: el Ecuador está entre los países y su representante fue J. Peña (ESPOL).
  - La tabla de estaciones no aparece en la copia abierta.
- **Chico, de la Fuente, Díaz, Simancas, Morcillo (2017).** *Annual Atmospheric Corrosion of Carbon Steel Worldwide. An Integration of ISOCORRAG, ICP/UNECE and MICAT Databases.* Materials 10:601. DOI **10.3390/ma10060601** (verificado). Abierto: <https://pmc.ncbi.nlm.nih.gov/articles/PMC5553418/>. Leído:
  - **La Tabla 3 lista las cinco estaciones ecuatorianas del MICAT:** M35 Guayaquil, M36 Riobamba, M37 Salinas, M38 Esmeraldas y M39 San Cristóbal (Galápagos).
  - **Esas cinco estaciones NO aparecen en la Tabla 6**, que tiene los datos usados en el ajuste. Es decir, **los datos ecuatorianos del MICAT no están en la base mundial integrada.** El artículo no explica por qué.
  - Funciones propias del artículo [PUBLICADO]:
    - no marina: C = −26,32 + 0,43·T + 0,45·HR + 0,82·SO₂ (R² = 0,725; N = 333);
    - marina: C = −24,50 + 0,75·Cl + 0,67·SO₂ + 77,32·TOW (R² = 0,474; N = 206).

    Note el R² bajo en ambiente marino: **incluso con miles de datos mundiales, la costa se predice mal.**
- **W. J. Quito Toro (1994).** *Evaluación de la corrosión atmosférica en el Ecuador dentro del marco del proyecto MICAT.* Tesis de Ingeniería Mecánica, ESPOL. <https://www.dspace.espol.edu.ec/bitstream/123456789/45552/1/T-28532%20QUITO%20TORO.pdf>
  - Solo fragmentos: la descarga directa falló desde mi entorno.
  - Según el índice, es el primer trabajo experimental del país. Cubre las 5 estaciones; mide TOW, SO₂ y cloruros; ajusta ecuaciones; asigna categorías ISO; trae mapas de isotermas e isoyetas.
  - **Es la fuente más valiosa y la que más necesito leer completa.**
- **C. J. Monge Valverde (1990),** tesis ESPOL. Depósito de cloruros por el método de la candela húmeda en Salinas (marino) y en el campus ESPOL (rural), como apoyo al MICAT. Solo resumen.
- **Moreta y Peña (2000),** ESPOL, "Proyecto Pátina": recubrimientos de aluminio en la Refinería Esmeraldas, continuación del MICAT desde 1994. <https://www.dspace.espol.edu.ec/bitstream/123456789/2581/1/5019.pdf>. Solo resumen.

### 2.2 Mediciones ecuatorianas recientes

- **Cadena, Quiroz, Aldás, Lascano, Valle (2014).** *Corrosión metálica en ambientes exteriores e interiores en las ciudades de Quito y Esmeraldas.* Revista Politécnica (EPN) 33(2). <https://revistapolitecnica.epn.edu.ec/ojs2/index.php/revista_politecnica2/article/download/118/pdf/1666>. **Leído.** Exposición de 1 año [PUBLICADO]:

  | Sitio | Acero | Galvanizado |
  |---|---|---|
  | Quito | 8–18 µm (C2) | 0,33–0,43 µm |
  | Esmeraldas | 32,6 µm (C3) | 0,90 µm |

  Clasificación ambiental con la norma de 1992:
  - Quito: P0–P1, S0, τ4.
  - Esmeraldas: P1–P2, S1, τ4.

  No publica los valores numéricos de SO₂ ni de Cl.
- **Guerra-Mera, García, Pin-Mera, Rodríguez-Díaz, Castañeda-Valdés (2024).** *Assessment of atmospheric corrosivity in coastal zones: Case study in port Lopez, Manabí, Ecuador.* Case Studies in Chemical and Environmental Engineering 9:100703. DOI **10.1016/j.cscee.2024.100703** (verificado). PDF abierto: <https://repositorio.puce.edu.ec/bitstreams/d5c6525a-9f66-412e-92fa-9fef7ed5e14f/download>.
  - Seis sitios a distintas distancias del mar.
  - Categoría C3 tierra adentro.
  - Umbral de viento para que llegue el cloruro.
- **Guerra, Castañeda, Corvo, Howland, Rodríguez (2018).** *Atmospheric corrosion of low carbon steel in a coastal zone of Ecuador: Anomalous behavior of chloride deposit.* Materials and Corrosion 70:444–460. DOI **10.1002/maco.201810442** (verificado).
  - Zona de estuario en Manabí; predomina C4.
  - **El cloruro no baja con la distancia al mar como predicen los modelos clásicos.** Esto es una advertencia directa para cualquier mapa basado solo en "distancia a la costa".
- **Revista CENIC 47 (2016) 17–29.** Estudio preliminar de la agresividad corrosiva de la atmósfera en el puente de Los Caras (Manabí). <https://www.redalyc.org/pdf/1816/181648522003.pdf>. El cloruro es el agente principal.
- **Chunga y Gaibor (2022–2023).** *Análisis de la corrosión en aleaciones metálicas en Salinas (Ecuador).* Tesis ESPOL. <https://www.dspace.espol.edu.ec/bitstream/123456789/57068/1/T-112999%20CHUNGA%20GIOVANNY-GAIBOR%20FERNANDO-2023-03-02-JP-signed-signed.pdf>. Fragmento [PUBLICADO]:
  - acero A36: 372,64 g/m²·año;
  - galvanizado en acople galvánico: 41,39 g/m²·año;
  - sulfatos: 17,37 mg/m²·d.
- **Vinueza Madrigal (EPN).** *Determinación de la corrosividad atmosférica en la ciudad de Esmeraldas, Parte II.* Tesis CD-1957. <https://bibdigital.epn.edu.ec/bitstream/15000/1705/1/CD-1957.pdf>. Solo índice.
- **"Resistance of Anticorrosive Coatings on Carbon Steel in Nine Cities of Ecuador."** Prog. Color Colorants Coat. 15 (2022) 213–223.
  - 11 estaciones: Quito ×2, Guayaquil ×2, Santo Domingo, Manta, Portoviejo, Machala, Latacunga, Cuenca y Esmeraldas. Las más agresivas fueron Esmeraldas y Cuenca.
  - Es sobre pinturas, no sobre metal desnudo.
  - **DOI no confirmado todavía** (Crossref me limitó por exceso de consultas).
- **EPN, tesis CD-4052:** corrosión en las zonas más contaminadas de Quito. Solo título.

### 2.3 Mapas y modelos de otros países (para comparar el método)

- **España:** Morcillo y Feliu, más de 200 estaciones. **India:** 37 estaciones. **Canarias:** 39 estaciones (<https://core.ac.uk/download/481431045.pdf>).
- **Costa Rica:** mapa (Redalyc, artículo 515655213010). Los modelos locales ajustan mejor que las FDR de la ISO.
- **Bogotá:** C2–C3 (Redalyc, artículo 49637154017). La estimación ISO a partir de datos meteorológicos **salió menor** que la medición.
- **Japón:** Ohara (2018, J-STAGE). La FDR de la ISO concordó mal y se reajustó con datos locales.
- **Rusia y continentes:** Panchenko, Marshakov, Nikolaeva, Igonin (2020). *Estimating the First-year Corrosion Losses of Structural Metals for Continental Regions of the World.* Civil Eng. J. 6:1503–1519. DOI **10.28991/cej-2020-03091563** (verificado). Proponen FDR nuevas porque las de la ISO fallan.
- **Cloruro vs distancia al mar:** Feliu, Morcillo, Chico (1999). *Effect of Distance from Sea on Atmospheric Corrosion Rate.* Corrosion 55:883–891. DOI **10.5006/1.3284045** (verificado). Es el modelo de decaimiento exponencial clásico.
- **China:** modelo de cloruros (Corros. Rev., DOI 10.1515/corrrev-2024-0132). **Aprendizaje automático costero:** Sensors 25:4231 (2025), DOI 10.3390/s25134231. Ninguno de los dos metadatos se ha verificado todavía en Crossref.

### 2.4 Normas ecuatorianas

- **NTE INEN-ISO 1461:2017:** espesores mínimos del galvanizado en caliente según el espesor del acero. Es adopción de la ISO 1461.
- **NTE INEN 672** (sujetadores) y **NTE INEN 2470** (tubería galvanizada); también se usan ASTM A123, A153 y A653.
- **NEC (Norma Ecuatoriana de la Construcción):** **no he confirmado** si el capítulo de estructuras de acero fija categorías de corrosividad o espesores por zona. Queda pendiente.
- **¿Existe una NTE INEN que adopte la ISO 9223?** No lo encontré. Queda pendiente.

### 2.5 Qué está hecho y qué no

**Hecho:**
- mediciones puntuales con probetas en unas 15–20 localidades, en dos épocas: MICAT (1990–1994) y mediciones de 2014 a 2024;
- concentradas en la **costa central y norte** (Manabí, Salinas, Esmeraldas) y en **Quito**;
- un estudio de pinturas en 11 estaciones.

**No hecho (por lo que encontré):**
1. **Un mapa nacional de corrosividad** que cubra costa, sierra, oriente y Galápagos. Hice búsquedas web ("mapa de corrosividad Ecuador", "mapa de corrosión Ecuador", MICAT Ecuador, etc.), que devolvieron tesis y artículos de los repositorios de ESPOL, EPN, PUCE, UPS, UIDE y UTA, y de Redalyc. Solo aparecen mediciones locales y el MICAT, que tenía 5 puntos.
2. **Una validación de las FDR de la ISO 9223:2012 con datos ecuatorianos.** El caso de Bogotá sugiere que pueden subestimar en los Andes.
3. **Un mapa del tiempo de humectación del país** hecho con datos horarios modernos (reanálisis).
4. **Una tabla de vida del galvanizado por zona del Ecuador** para usar en especificación y auditoría.
5. **Los datos ecuatorianos del MICAT no están en la base integrada mundial** (Chico et al. 2017).

**Conclusión de la revisión:** el mapa fino que se propone **no parece existir**. Hay piezas (puntos medidos) pero no el rompecabezas armado. Como toda búsqueda negativa, esta afirmación es "no encontrado", no "demostrado que no existe". La reconfirmaré antes del paper.

---

## 3. Subproblemas candidatos

**S1. Mapa nacional del tiempo de humectación (TOW).**
- **Qué sería nuevo:** el primer mapa del Ecuador del tiempo de humectación según ISO 9223, calculado con humedad y temperatura **horarias** del reanálisis ERA5-Land (~9 km, 10 años o más), clasificado en τ1–τ5 y comparado con los τ medidos y publicados (Quito τ4, Esmeraldas τ4, estaciones del MICAT).
  - Un **reanálisis** es la "historia reconstruida" del clima: un modelo meteorológico que combina todas las observaciones disponibles y entrega datos para cada punto del mapa, cada hora.
- **¿Sin laboratorio?** Sí, 100 % de escritorio.
- **Datos:** ERA5-Land horario (T a 2 m y punto de rocío, de donde sale la HR). Se puede bajar por la API de Copernicus (CDS) o por Open-Meteo, que es gratis y sin clave. Para contrastar, estaciones INAMHI.
- **Probabilidad de éxito:** **alta (~85 %)** [SUPUESTO].
- **Límite:** el TOW solo es uno de los tres ingredientes.

**S2. Validación de la ISO 9223 en el Ecuador.**
- **Qué sería nuevo:** tomar todas las mediciones ecuatorianas publicadas de pérdida del primer año (acero y zinc), estimar la categoría con la FDR de la ISO usando clima de reanálisis y los Cl/SO₂ publicados del mismo sitio, y medir **cuánto se equivoca la norma en el Ecuador** y hacia qué lado.
- **¿Sin laboratorio?** Sí.
- **Datos:** las tablas de Quito Toro 1994, EPN 2014, Puerto López 2024, Guerra 2018, Salinas 2022 y CENIC 2016; ERA5-Land; **el texto de las FDR de la ISO 9223** (falta).
- **Probabilidad de éxito:** **media-alta (~65 %)** [SUPUESTO]. Depende de dos cosas:
  1. conseguir las tablas completas del MICAT ecuatoriano;
  2. conseguir el texto exacto de las FDR.
- **Valor:** es el resultado más "publicable": dice si la estimación de escritorio que hacen muchos consultores sirve o no en el país.

**S3. Cloruros en el litoral ecuatoriano.**
- **Qué sería nuevo:** ajustar un modelo de depósito de cloruros en función de la distancia al mar y del viento marino (ERA5), calibrado solo con mediciones ecuatorianas publicadas. Debe reconocer explícitamente el comportamiento "anómalo" de los estuarios (Guerra 2018).
- **¿Sin laboratorio?** Sí.
- **Datos:** perfiles publicados (Puerto López, con 6 distancias; Manabí; Salinas; Esmeraldas); viento horario ERA5; línea de costa (Natural Earth u OpenStreetMap).
- **Probabilidad de éxito:** **media (~45 %)** [SUPUESTO]. Hay pocos puntos y se concentran en Manabí. El riesgo es ajustar una curva con 10 datos y venderla como nacional.

**S4. Mapa de categorías (acero y zinc) con incertidumbre, más tabla de vida del galvanizado por zona.**
- **Qué sería nuevo:** el mapa de "primera aproximación" (*screening*) de costa, sierra, oriente y Galápagos, con **bandas de incertidumbre** en vez de una sola categoría por sitio, y la tabla "zona → categoría probable → años de vida para 45, 55, 70 y 85 µm de zinc" (los espesores de la INEN-ISO 1461).
- **¿Sin laboratorio?** Sí.
- **Datos:**
  - S1, S2 y S3;
  - SO₂ de un reanálisis químico público (CAMS, de Copernicus). Pasar de **concentración** de SO₂ a **depósito** requiere una conversión [SUPUESTO] que la propia ISO 9223 contempla y que habrá que verificar.
- **Probabilidad de éxito:** **media (~50 %)** como mapa publicable. **Alta** como herramienta interna de auditoría si se rotula como "estimación, no reemplaza la medición".

**S5. Tabla de auditoría: espesor de galvanizado exigido vs vida de diseño.**
- **Qué sería nuevo:** traducir S4 a una regla de chequeo. Para una estructura en la zona X con vida de diseño de N años, ¿el espesor mínimo de la INEN-ISO 1461 alcanza?
- **¿Sin laboratorio?** Sí.
- **Probabilidad de éxito:** **alta (~80 %)** una vez exista S4. Por sí solo no es nuevo (es aritmética sobre S4), pero es lo más útil en planta.

---

## 4. Recomendación

**Atacar primero S1 y, en paralelo, preparar S2.** Razones:

1. **S1 es verificable de punta a punta:** el cálculo es reproducible y hay categorías τ medidas y publicadas contra las cuales contrastarlo (Quito, Esmeraldas, MICAT). Es la parte **segura** del proyecto.
2. **S2 es el corazón científico.** Responde "¿sirve la norma aquí?" y se valida directamente contra **mediciones reales publicadas**, como pidió Luis.
3. **S4 y S5** dan el producto útil para auditoría, pero solo tienen sentido después de saber cuánto se equivoca la estimación (S2). Hacer el mapa antes sería pintar colores sin saber si están bien.
4. **S3** se hace solo si S2 muestra que el error grande está en los cloruros, que es lo más probable según el R² marino de Chico 2017.

**Analogía:** primero calibramos el instrumento (S1 y S2) con patrones conocidos, que son las probetas publicadas. Solo después medimos toda la planta (S4) y escribimos el procedimiento de inspección (S5).

---

## 5. Hoja de ruta por fases

Las horas de Claude son horas de sesión (trabajo mío). Las horas de Actions son **horas-máquina** en GitHub Actions. **Tope: 8 máquinas a la vez en este problema, 16 en total.** No cancelo corridas sin preguntar. Horas en Ecuador (UTC−5).

| Fase | Qué se hace | Criterio de "terminado" | Claude (h) | Actions (h-máq) |
|---|---|---|---|---|
| **F0. Fuentes** | Conseguir el PDF completo de Quito Toro 1994 y las tablas de los demás estudios; transcribirlas a `data/mediciones_publicadas.csv` con su fuente fila por fila; conseguir el texto de las FDR de la ISO 9223 | CSV con ≥ 15 sitios ecuatorianos, cada fila con DOI o enlace y página; FDR transcrita y cotejada con un ejemplo numérico publicado | 3–4 | 0 |
| **F1. Clima** | Descargar ERA5-Land horario (T, punto de rocío) del Ecuador continental y Galápagos, 2015–2024; workflow con hasta 8 trabajos en paralelo (uno por bloque de años) | Archivos crudos en el repo (o con su script de descarga si pesan demasiado), suma de verificación y prueba de que T y HR coinciden con 3–5 estaciones INAMHI dentro de un margen declarado | 2–3 | 4–10 (depende de la cola de Copernicus) |
| **F2. TOW (S1)** | Calcular TOW por celda y año; mapa τ1–τ5; comparar con los τ publicados | Mapa + tabla de acierto contra τ medidos; script único que regenera todo | 2–3 | 1–2 |
| **F3. Validación ISO (S2)** | FDR ISO con clima de reanálisis + Cl/SO₂ publicados del sitio → categoría estimada vs medida | Tabla "sitio × medido × estimado × error" y conclusión: sesgo y tasa de acierto de categoría, con intervalo | 3–4 | < 1 |
| **F4. Cloruros (S3, condicional)** | Ajuste distancia/viento con datos ecuatorianos; validación cruzada dejando un sitio fuera | Error fuera de muestra declarado; si es peor que "una categoría", se reporta como resultado negativo | 2–3 | < 1 |
| **F5. Mapa y tabla de auditoría (S4 + S5)** | Mapa de categorías con incertidumbre; tabla de vida del zinc por zona y espesor INEN-ISO 1461 | Mapa con leyenda de incertidumbre + tabla; todo con script | 3–4 | 1–2 |
| **F6. Revisión y paper** | `REVIEW.md` interno; Gemini Hydrogen hace la auditoría independiente (Luis la trae en Markdown); respuesta; paper en español e inglés | Auditoría respondida punto por punto; paper listo para que otra sesión lo suba a Zenodo | 6–8 | 0 |
| **Total** | | | **21–29 h** | **~7–16 h-máq** |

Plazo realista: **2 a 4 sesiones de trabajo** hasta F3, que es el primer resultado sólido, y otras 2 a 3 hasta el paper. El cómputo es liviano; **el cuello de botella son las fuentes (F0), no las máquinas.**

---

## 6. Recursos

**Datos públicos** (pueden ir al repo):
- **ERA5-Land horario:**
  - Copernicus CDS: <https://cds.climate.copernicus.eu>. Necesita cuenta gratuita y clave.
  - O Open-Meteo Historical API: gratis, sin clave, sirve los mismos datos de ERA5/ERA5-Land.
- **NASA POWER:** diario y horario, sin clave. Para contrastar.
- **INAMHI:** anuarios meteorológicos de estaciones, para validar.
- **CAMS** (reanálisis de composición atmosférica de Copernicus): SO₂. Necesita cuenta en ADS.
- **Línea de costa:** Natural Earth u OpenStreetMap.

**Herramientas:** Python 3.12 con xarray, netCDF4, pandas, numpy, geopandas, shapely, matplotlib y cdsapi. Todo libre.

**Cómputo:** GitHub Actions del repo (≤ 8 máquinas). Si hiciera falta más almacenamiento, Oracle solo con recursos Always Free.

**Lo que necesito de Luis:**
1. **El PDF de la tesis de Quito Toro (1994)**, ESPOL. Desde mi entorno no se descarga; Luis puede bajarlo del DSpace de ESPOL y subirlo aquí. Es la fuente clave.
2. **Acceso al texto de la ISO 9223:2012**, si lo tiene por la empresa, el INEN o la biblioteca de ESPOL. Solo para transcribir las ecuaciones en el código con su cita; no se sube la norma al repo.
3. **Decidir la fuente de clima:**
   - (a) cuenta gratuita de Copernicus, guardando la clave como *secret* del repo;
   - (b) Open-Meteo, sin clave;
   - (c) las descargas crudas de los robots de DataLab Ec, si ya tienen T y HR horarias. Solo los datos crudos; nada del modelo ni de la calibración.
4. Si la tiene, la información de si la NEC o alguna NTE INEN fija categorías de corrosividad o espesores por zona.

**Reglas de privacidad que aplico:**
- Nada del modelo, la calibración ni los "cerebros" de DataLab Ec va al repo ni al paper.
- Nada de los informes de auditoría de Luis va al repo ni al paper, ni agregado ni anónimo.

---

## 7. Riesgos y plan B

| Riesgo | Probabilidad [SUPUESTO] | Plan B |
|---|---|---|
| No se consiguen las tablas del MICAT ecuatoriano | media | Validar solo con 2014–2024 (unos 10 sitios); declararlo como limitación; pedir los datos a ESPOL o al grupo MICAT |
| No se consigue el texto de las FDR ISO 9223 | media | Usar las funciones publicadas abiertas (Chico 2017, Panchenko 2020) y declarar que se valida "la familia de FDR", no la ISO textual |
| Faltan Cl y SO₂ medidos en muchos sitios | alta | Limitar S2 a los sitios que sí los tienen; para el resto, trabajar con categorías de TOW y rangos |
| ERA5-Land falla en la sierra (relieve) o en costa (celdas mitad mar) | media | Corregir con estaciones INAMHI; marcar celdas de borde costero; reportar el error |
| Cloruros "anómalos" en estuarios (Guerra 2018) | alta | No extrapolar la curva; zonificar por tipo de costa (abierta / estuario / bahía) |
| La búsqueda negativa ("no existe el mapa") falla | baja | Si aparece un mapa previo, el aporte pasa a ser actualizarlo y validarlo con datos modernos |
| Resultado poco "nuevo" | media | Aun así quedan dos aportes: la validación de la ISO en el Ecuador (S2) y la tabla de auditoría; ambos sirven aunque el mapa quede grueso |

---

## 8. Estado al cierre de esta sesión

- **Calculado:** nada.
- **Publicado y verificado:** la literatura de §2.
- **Supuesto:** las probabilidades de éxito y los tiempos de §3 y §5.
- **Hipótesis principal [HIPÓTESIS]:** las FDR de la ISO 9223 estimadas con clima de reanálisis subestiman la corrosividad medida en la costa ecuatoriana, por los cloruros, y la sobreestiman o aciertan en la sierra.
- **Siguiente paso:** F0, fuentes. Espera las decisiones de Luis en §6.

---

# Sesión 2 — 16:19 a 19:20 (hora de Ecuador)

**Decisiones de Luis (16:19):**
- Subió la tesis de Quito Toro (1994) y una copia de la ISO 9223:2012.
- Descartó la opción (c): **no se usa nada de DataLab Ec**.
- Pidió no dañar nada, una sesión de 3 horas y un informe cada hora.

**Fuente de clima elegida:** ERA5, horario, a 0,25°, leído del **espejo público de NSF NCAR en AWS** (bucket `nsf-ncar-era5`, conjunto ds633.0).
- Ventajas: no necesita cuenta ni clave, y se leen solo los bloques del Ecuador (lectura parcial de HDF5).
- Las opciones (a) Copernicus y (b) Open-Meteo no hicieron falta. Open-Meteo, además, tiene un límite diario de consultas que no alcanza para 10 años horarios del país.

Nota: copia de la norma no va al repo. Solo se transcriben las ecuaciones y los límites, con su cita, en `src/iso9223.py`.

## F0 — Fuentes (terminado)

- `data/micat_ecuador_1993_94.csv`: las 5 estaciones MICAT del Ecuador, con lo siguiente por estación:
  - coordenadas y altura (págs. 34–37 de la tesis);
  - T, HR, TDH, precipitación, SO₂ y Cl⁻ medidos (Tablas XII–XVI, págs. 101–105);
  - pérdida de un año del acero y del zinc, con sus 3 probetas.

  Cotejado contra las imágenes escaneadas. Detalle en `data/FUENTES.md`.
- `data/otras_mediciones_ecuador.csv`: EPN 2014 (Quito, Esmeraldas) y Puerto López 2024. **No traen SO₂ ni Cl numéricos**, así que no sirven para probar la FDR; quedan para contrastar categorías.
- **Revisadas y descartadas para la prueba de la FDR:**
  - Chunga y Gaibor (ESPOL 2022): alambre sobre perno, ASTM G116, 3 meses. No es la placa de 1 año de la ISO 9226.
  - CENIC 2016 (Los Caras): solo cloruros, sin corrosión.
  - Vinueza (EPN, CD-1957): corrosión en Esmeraldas, pero sin SO₂ ni Cl propios.
- `src/iso9223.py`: transcribe de la ISO 9223:2012 las ecuaciones (1) acero y (2) zinc, la Tabla 2 (categorías), la Tabla 3 (rango de ajuste), la Tabla A.1 (incertidumbre de −33 % a +50 %) y las Tablas B.1, B.3 y B.4.
- **Validaciones:**
  - `validacion/v01_categorias_micat.py` **PASA**. Las categorías calculadas desde las pérdidas medidas reproducen la Tabla XVIII de la tesis en las 10 parejas estación-metal. Hay que usar la media sin redondear de las 3 probetas: en Riobamba la tesis redondea el zinc a 0,10, que es justo el límite C1/C2; la media real es 0,1033, es decir C2.
  - `validacion/v02_fdr_independiente.py` **PASA**. Compara con una reimplementación aparte, revisa la continuidad en 10 °C y la monotonía. Límite de esta prueba: la escribió el mismo autor. La transcripción se cotejó a ojo contra la pág. 5 de la norma.

## F1 — Clima ERA5 (terminado)

- `scripts/f1_era5_mensual.py`: agregados mensuales por celda de 0,25° (horas totales, horas con HR > 80 % y T > 0 °C, suma de T y de HR). Cubre 1993–1994 y 2015–2024, es decir 144 meses.
- Corrida en Actions: **48408652703**, de 16:23 a 16:36, con 8 máquinas.
  - Los 8 trabajos duraron entre 7,4 y 11,4 min; en total, unos **76 minutos-máquina**.
  - El trabajo "reunir" tomó 16 s.
  - Resultado: 144 archivos en `results/era5_mensual/` (unos 30 kB cada uno).
- `scripts/f1_invariantes.py`: máscara tierra-mar y altura del terreno de ERA5 (`data/era5_invariantes.npz`).
- La HR se calcula desde T y el punto de rocío con la fórmula de saturación del IFS de ECMWF.

## F2 — Mapa de tiempo de humectación (primera versión)

`scripts/f2_mapa_tow.py` → `results/f2/mapa_tow.png`, `resumen_tow.csv` y `tow_2015_2024.npz`. Las celdas del país salen del polígono de Natural Earth 1:50m.

**[CALCULADO] Mediana del TOW, 2015–2024:** tabla regenerada en la sesión 3 con la regla de regiones común de `src/geo.py`.

| Región | Celdas | Mediana (h/año) | P10–P90 (h/año) | Niveles |
|---|---|---|---|---|
| Costa | 127 | 5.878 | 4.263–7.759 | τ3 4, τ4 46, τ5 77 |
| Sierra (≥ 1.200 m) | 127 | 6.483 | 4.863–7.691 | τ4 28, τ5 99 |
| Oriente | 119 | 6.792 | — | τ5 en las 119 |
| Galápagos | 27 | 7.863 | — | 21 de 27 celdas son mayormente mar: poco fiable |

La primera versión de esta tabla usaba otra regla (sierra ≥ 1.500 m y división en 78,5°W) y daba medianas parecidas.

**[CALCULADO] Prueba contra el TDH medido por el MICAT** (columnas `TOW_era5` y `TDH_med` en `results/f3/validacion_micat.csv`):

| Estación | ERA5 (h/año) | Medido (h/año) | Nivel |
|---|---|---|---|
| Riobamba | 5.178 | 4.936 | τ4 = τ4 |
| Esmeraldas | 5.986 | 6.216 | τ5 = τ5 |
| Guayaquil | 5.394 | 2.800 | τ4 = τ4, pero casi el doble |
| Salinas | 4.497 | 2.105 | τ4 vs τ3 |
| San Cristóbal | 7.966 | 1.767 | τ5 vs τ3; la celda es 81 % mar |

**Conclusión:** ERA5 de 0,25° **sobreestima mucho las horas mojadas en la costa seca y en las islas.** No sirve tal cual para un mapa de TOW costero.

**[HIPÓTESIS]** La celda suaviza el ciclo diario de la humedad. Se prueba con `scripts/f2b_diagnostico_tow.py` (resultado abajo).

## F2c — ¿Mejora ERA5-Land a 0,1°? (`scripts/f2c_era5land_estaciones.py`)

**Datos:** ERA5-Land horario de 1993–1994 en las coordenadas de cada estación, vía la API de archivo de Open-Meteo (modelo `era5_land`).
- Se descargó en Actions, corrida **48419553808**: 5 máquinas útiles, unos 30 s cada una. Desde el entorno de Claude, Open-Meteo devolvía 429 (límite de consultas).
- Los crudos están en `results/f2c/`.

**[CALCULADO]**

| Estación | HR ERA5-Land | HR medida | TOW ERA5-Land (h) | TDH medido (h) |
|---|---|---|---|---|
| Guayaquil | 82,8 % | 75,0 % | 5.610 | 2.800 |
| Riobamba | 88,1 % | 71,0 % | 6.632 | 4.936 |
| Salinas | 80,9 % | 78,7 % | 5.090 | 2.105 |
| Esmeraldas | 83,7 % | 78,4 % | 5.793 | 6.216 |
| San Cristóbal | 85,3 % | 80,3 % | 7.092 | 1.767 |

- La FDR con T y HR de ERA5-Land da: **acero** 4 de 5 categorías; **zinc** 3 de 5 (Riobamba y Salinas suben de categoría).

**Lectura:** la resolución fina **no corrige** el problema. ERA5-Land es **más húmedo** que las estaciones en las 5, entre +2 y +17 puntos de HR media, y da todavía más horas mojadas.

**Conclusión firme:** el reanálisis tiene un sesgo húmedo en el Ecuador. **Un mapa de TOW o de corrosividad hecho con reanálisis, sin corrección con estaciones del INAMHI, sobreestimaría la agresividad climática.**

## F7 — Validación independiente con estaciones NOAA ISD-Lite (`scripts/f7a/b/c`)

**Datos:** observaciones horarias de superficie (NOAA Integrated Surface Database, versión Lite; espejo público en AWS `noaa-isd-pds`, sin clave).
- 80 estaciones ecuatorianas en la lista; 447 archivos de año-estación para 1993–94 y 2015–24.
- Los crudos están en `data/isd/`, que se permite por ser descarga cruda pública.

**Método:** comparación con ERA5 **a las mismas horas** (`f7b`). Corrida en Actions **48420570409**:
- 8 máquinas, de 6,6 a 11,3 min cada una, unos **72 min-máquina**;
- "reunir" tomó 15 s.

**Criterio [SUPUESTO]:** para estimar TOW se exige un "año horario", es decir, al menos 70 % de las horas con dato y al menos 10 meses.

**[CALCULADO] Resultado clave: Guayaquil, 1993–94.** El aeropuerto está en las mismas coordenadas que la estación MICAT; cobertura del 78 %.

| Fuente | HR media | TOW (h/año) |
|---|---|---|
| ISD (aeropuerto) | 74,95 % | 3.042 |
| Tesis MICAT | 75,0 % | 2.800 (TDH) |
| ERA5, mismas horas | 81,2 % | 5.268 |

- **Dos fuentes independientes coinciden entre sí**: el aeropuerto da 3.042 h y la tesis 2.800 h, un 9 % de diferencia. La tesis queda validada.
- **ERA5 es el que falla**: +6 puntos de HR y +73 % de horas mojadas.
- En Quito (Mariscal Sucre, 1993–94) pasa lo mismo: ISD 4.091 h frente a ERA5 5.335 h.

**[CALCULADO] Años horarios de 2015–2024 (TOW):**

| Estación | ISD (h) | ERA5 (h) |
|---|---|---|
| Guayaquil | 2.740 | 5.375 |
| Cuenca (Mariscal Lamar) | 4.105 | 5.680 |
| Latacunga (Cotopaxi) | 4.823 | 5.847 |
| Quito (nuevo aeropuerto) | 4.808 | 5.334 |
| Manta (Eloy Alfaro) | 5.115 | 4.482 |

Manta es la excepción: allí ERA5 da **menos** horas mojadas que la estación.

**[CALCULADO] Sesgo de HR de ERA5 menos ISD, mediana por región** (estaciones con 1.000 o más observaciones; `results/f7/resumen_regiones.csv`). Recalculado en la sesión 3 con la regla de regiones común de `src/geo.py`; aquí sin excluir ninguna estación.

| Región | Estaciones | Mediana | Rango |
|---|---|---|---|
| Sierra | 17 | **+6,5 pts** | −7,7 a +10,2 |
| Galápagos | 3 | +4,6 pts | — |
| Oriente | 8 | −0,5 pts | −6,2 a +14,5 |
| Costa | 10 | −2,4 pts | −5,9 a +7,3 |

La primera versión, con otra regla de regiones, daba sierra +6,4 (16 estaciones) y costa −2,4 (12 estaciones; rango hasta +10,2).

**F7d (`scripts/f7d_tow_isd_estratificado.py`):** TOW de 2015–2024 con un estimador estratificado en 8 bloques de 3 h, que exige datos en las 24 h. Solo 6 estaciones cumplen; la mayoría de las estaciones ISD no observan de noche.

| Estación | ISD (h) | ERA5, todas las horas (h) | Razón ERA5/ISD |
|---|---|---|---|
| Guayaquil | 2.701 | 5.424 | 2,01 |
| Cuenca | 4.492 | 6.002 | 1,34 |
| Latacunga | 5.266 | 6.188 | 1,18 |
| Quito (nuevo aeropuerto) | 4.802 | 5.338 | 1,11 |
| Manta | 5.251 | 4.643 | 0,88 |
| "General Rivadeneira" | 6.830 | 5.791 | 0,85 |

- Coincide el nivel τ en 4 de 6 estaciones. Figura en `results/f7/tow_isd_vs_era5.png`.
- **Nota:** el catálogo ISD ubica "General Rivadeneira" (aeropuerto de Esmeraldas) en −0,983°, que parece un error de signo, porque Tachina está en +0,97°. Hay que revisarlo antes de usarlo.

**Conclusión:**
- El error del reanálisis **depende del sitio**: en la sierra y en Guayaquil sobra humedad; en Manta falta.
- **Un mapa de TOW o de corrosividad del Ecuador necesita una corrección con estaciones, sitio por sitio o por régimen.** Hacerlo directo desde ERA5 o ERA5-Land da resultados sesgados.
- Esta es la base para el siguiente paso: un mapa de TOW corregido con las estaciones ISD como ancla.

## F3 — ¿Acierta la ISO 9223 en el Ecuador? (`scripts/f3_validacion_micat.py`)

**Prueba A [CALCULADO].** FDR con T, HR, Pd y Sd medidos en cada estación. Ninguna variable sale del rango de ajuste de la Tabla 3.

| Estación | Acero medido | FDR | Razón | Cat. med/FDR | Zinc medido | FDR | Razón | Cat. med/FDR |
|---|---|---|---|---|---|---|---|---|
| Guayaquil | 13,1 | 8,9 | 0,68 | C2/C2 | 0,33 | 0,53 | 1,59 | C2/C2 |
| Riobamba | 4,3 | 10,4 | 2,41 | C2/C2 | 0,103 | 0,46 | 4,49 | C2/C2 |
| Salinas | 44,8 | 37,7 | 0,84 | C3/C3 | 0,63 | 2,10 | 3,35 | C2/**C3** |
| Esmeraldas | 58,4 | 18,9 | 0,32 | C4/**C2** | 1,00 | 0,97 | 0,97 | C3/C3 |
| San Cristóbal | 29,8 | 32,5 | 1,09 | C3/C3 | 1,12 | 1,88 | 1,67 | C3/C3 |

Pérdidas en µm/año; razón = FDR ÷ medido.

- **Acero:** media geométrica de la razón 0,87. Acierta la categoría en 4 de 5. Solo 3 de 5 caen dentro de la banda de −33/+50 % de la norma.
- **Zinc:** media geométrica 2,08, es decir, **la FDR duplica en promedio la pérdida de zinc medida**. Acierta la categoría en 4 de 5. Solo 1 de 5 cae dentro de la banda.
- **Esmeraldas (acero):** para que la FDR diera lo medido haría falta Pd ≈ 181 mg/m²·d, contra 10,5 medido. Eso supera el máximo del rango de ajuste (150,4). **[HIPÓTESIS]** La FDR no capta la agresividad de Esmeraldas. Posibles causas: otros contaminantes de la refinería y la termoeléctrica (NOx, hollín, partículas ácidas), o un SO₂ subestimado por el método de dióxido de plomo.

**Prueba B [CALCULADO].** Igual que la A, pero con T y HR de ERA5 (celda de 0,25°, media 1993–1994) y los Pd y Sd medidos.
- La T se corrige por altura con 6,5 K/km **[SUPUESTO]**: la celda de Riobamba está a 3.684 m y la estación a 2.760 m.
- En San Cristóbal no hay celda con más tierra que mar; se usa la de más tierra dentro de 0,3° (lsm 0,19).
- **Acero:** media geométrica 0,99, 4 de 5 aciertos. **Zinc:** media geométrica 2,33, 4 de 5 aciertos.
- **Conclusión:** cambiar la meteorología de estación por ERA5 casi no cambia el error. **El error dominante es el de la FDR y el de los depósitos, no el del clima.**

**Límites:** son 5 estaciones y un solo año (1993–94). Las probetas MICAT pueden diferir de las actuales. Es una señal, no una ley.

## F4 — Vida del galvanizado (`scripts/f4_vida_galvanizado.py`)

- Espesores medios mínimos de la ISO 1461 (no centrifugado): 85, 70, 55 y 45 µm, según el espesor del acero. Fuente: tabla publicada por la Galvanizers Association (Reino Unido), <https://galvanizing.org.uk/?p=33776>.
- **[SUPUESTO] Pérdida constante:** años = espesor ÷ pérdida del primer año. La propia ISO 9223 (cláusula 7) advierte que la pérdida del primer año no se extrapola simplemente.
- **[CALCULADO]** Para 85 µm, con lo medido:

  | Estación | Años |
  |---|---|
  | San Cristóbal | 76 |
  | Esmeraldas | 85 |
  | Salinas | 136 |
  | Guayaquil | 258 |
  | Riobamba | 823 |

  Con la FDR ISO: 45, 88, 41, 162 y 183 años, en el mismo orden.
- **Lectura honesta:** los números absurdos de Riobamba y Guayaquil solo dicen "el zinc no será el límite". La señal útil está en la costa marina. Ahí la norma da vidas **más cortas** que lo medido: Salinas 41 frente a 136 años; San Cristóbal 45 frente a 76. Para auditoría, la ISO es del lado seguro en zinc, pero puede **sobre-especificar** espesores en la costa.

## F2b — Diagnóstico del exceso de horas mojadas en ERA5

`scripts/f2b_diagnostico_tow.py` usa las celdas de la prueba B y 4 meses de 1993 (enero, abril, julio y octubre). Resultado en `results/f2/diagnostico_tow_1993.csv`.

**[CALCULADO]**

| Estación | HR media ERA5 | Horas con HR > 80 % | Amplitud diaria de HR | Amplitud diaria de T |
|---|---|---|---|---|
| Guayaquil | 81,5 % | 60 % | 26 pts | 6,3 °C |
| Riobamba | 78,2 % | 57 % | 46 pts | 10,5 °C |
| Salinas | 76,9 % | 49 % | 28 pts | 5,8 °C |
| Esmeraldas | 84,9 % | 72 % | 24 pts | 5,9 °C |
| San Cristóbal | 85,7 % | 93 % | 6 pts | 0,8 °C |

**Lectura:**
- **San Cristóbal:** la celda es prácticamente océano. Casi no tiene ciclo diario (0,8 °C de amplitud), y por eso marca humedad casi todo el tiempo. La hipótesis se confirma para las islas: **con ERA5 de 0,25° no se puede hacer un mapa de TOW en Galápagos.**
- **Guayaquil:** ERA5 es más húmedo en promedio que la estación: 81,5 % contra 75 % medido en 1993–94. Es un sesgo de humedad media, no solo de forma.
- **Salinas:** la humedad media coincide (76,9 % contra 78,7 %), pero ERA5 pasa el doble de horas sobre 80 % (49 % del tiempo contra 24 % medido). Encaja con una distribución de HR más "aplastada" en la celda. También puede pesar el método de la tesis (termohigrógrafo).
- **Hipótesis en conjunto:** **parcialmente confirmada.** Para afinar hace falta comparar con estaciones horarias del INAMHI.

## F5 — ¿Es típico el error ecuatoriano? (`scripts/f5_contexto_micat.py`)

**Datos:** Tabla 6 de Chico et al. 2017, con 54 filas-año de 24 estaciones MICAT de otros países. Fue extraída por lectura automática dos veces y las dos coinciden; falta el cotejo manual contra el PDF (ver `data/FUENTES.md`).

**[CALCULADO] FDR del acero en otros países MICAT:**
- media geométrica de la razón FDR/medido: 0,79;
- desviación típica de ln(razón): 0,66, es decir, un error típico de **factor ~2**;
- **aciertos de categoría: 33 de 54 (61 %)**. La FDR baja la categoría en 17 casos y la sube en 4;
- dentro de la banda de −33/+50 %: 26 de 54.

**Ecuador:**
- media geométrica 0,87, desviación de ln 0,73, 4 de 5 aciertos;
- percentiles de cada estación dentro de la distribución ajena: Guayaquil 41, Riobamba 94, Salinas 56, **Esmeraldas 9**, San Cristóbal 65;
- prueba de permutación Ecuador vs resto, diferencia de medias de ln(razón): **p = 0,75**. **No hay evidencia de que el Ecuador sea distinto.** Ojo: las filas de un mismo sitio no son independientes.

**Lectura:**
- El error de la norma en el Ecuador es el **mismo** que tiene en toda Iberoamérica.
- La FDR del acero **tiende a quedarse corta**: en el 31 % de los casos da una categoría menor que la real.
- Para auditoría, esto significa que **estimar la categoría con la FDR, sin probetas, no es suficiente para justificar una protección más liviana.**

## F6 — ¿Cuánta sal cambia la categoría? (`scripts/f6_umbral_cloruros.py`)

Climas **[SUPUESTO]**, redondeados de las medias MICAT: costa 25 °C y 78 % de HR; sierra 13 °C y 71 %.

**[CALCULADO]** Depósito de cloruros Sd (mg/m²·d) en que la FDR cruza cada límite, con Pd = 1,5 (SO₂ típico fuera de Esmeraldas), estimación central:

| Clima y metal | C2→C3 | C3→C4 | C4→C5 | C5→CX |
|---|---|---|---|---|
| Costa, acero | 16 | 59 | 133 | 617 |
| Costa, zinc | 3 | 30 | 111 | 391 |
| Sierra, acero | 39 | 165 | 391 | 1.894 |
| Sierra, zinc | 11 | 176 | 691 | 2.506 |

En `results/f6/umbral_cloruros.csv` están también Pd = 10 y los extremos de la banda de −33/+50 %.

**Contraste con lo medido:**
- Salinas (Sd 36) y San Cristóbal (Sd 25) quedan en C3 para el acero, igual que lo medido.
- Para el zinc, la FDR pone la costa en C3 desde apenas 3 mg/m²·d. Sin embargo, en Salinas, con 36 mg/m²·d, se midió C2. Es el mismo sesgo de F3.
- Los Caras (CENIC 2016, Sd ≈ 148 por candela húmeda, sin corrosión medida) quedaría en C5 para el acero según la FDR.

**Uso en auditoría (propuesta, no validada):** en costa, una medición de cloruros con candela húmeda (ISO 9225) por encima de ~60 mg/m²·d ya indica C4 para el acero según la norma. Medir la sal es más barato que exponer probetas un año, aunque no las reemplaza.

## Limitaciones nuevas

- El MICAT usó **acero galvanizado** como probeta de "zinc", no zinc puro como pide la ISO 9226. Esto puede explicar parte de la sobreestimación de la FDR del zinc. **[HIPÓTESIS]**
- La tesis no da el mes exacto de inicio de la exposición. Para ERA5 se promedia 1993–1994 completo. **[SUPUESTO]**

## Hoja de ruta revisada a mitad de la sesión 2 (los puntos 2 y 3 ya se hicieron en F5, F2c y F7; ver la versión final abajo)

1. Ampliar la prueba de la FDR con más estaciones ecuatorianas que tengan SO₂ y Cl numéricos:
   - Guerra et al. 2018 (de pago: pedir a Luis o a los autores);
   - años 2 y 3 del MICAT (Moreta y Peña 2000);
   - el estudio de pinturas de 9 ciudades, si trae depósitos.
2. Contexto mundial: repetir la prueba A con la Tabla 6 de Chico et al. 2017 (MICAT de otros países) para ver si el error ecuatoriano es típico.
3. TOW: validar contra estaciones horarias del INAMHI y probar ERA5-Land (0,1°), que se ajusta mejor a la costa.
4. Cloruros (S3): sin más mediciones costeras, el mapa de categorías sigue en espera.
5. Producto de auditoría: por ahora, **solo** la conclusión cualitativa de F4. No hay todavía un mapa de categorías publicable.

## Cómputo de esta sesión

Todas las corridas, con 8 máquinas como máximo:

| Corrida | Qué hizo | Uso |
|---|---|---|
| 48408652703 | ERA5 mensual | ~76 min-máquina |
| 48419553808 | ERA5-Land en las estaciones, vía Open-Meteo | ~4 min-máquina |
| 48420570409 | ERA5 frente a ISD | ~72 min-máquina |

- **Total:** unas **2,5 horas-máquina** de Actions. Ninguna corrida cancelada.
- **Entorno de Claude:** las descargas ISD (9 MB) y los análisis F2b, F2c, F3–F7 (minutos).

## Hoja de ruta actualizada (después de la sesión 2)

| Fase | Qué falta | Criterio de terminado | Claude (h) | Actions (h-máq) |
|---|---|---|---|---|
| F0b | Cotejo manual de la Tabla 6 de Chico 2017 contra el PDF. Buscar más estaciones ecuatorianas con SO₂ y Cl (Guerra 2018, MICAT años 2–3) | CSV verificado; n ≥ 8 estaciones para la FDR | 2–3 | 0 |
| F7e | Corrección de ERA5 con estaciones: HR por régimen (costa, sierra, oriente) usando ISD y anuarios INAMHI | Error de TOW fuera de muestra (dejando una estación fuera) menor que 1 nivel τ | 3–4 | 1–2 |
| F8 | Mapa de TOW corregido, con incertidumbre; Galápagos solo con estaciones | Mapa y tabla con banda de error | 2–3 | 1 |
| F9 | Producto de auditoría: categoría probable por zona con la banda de la FDR (−33/+50 %), y regla "medir cloruros" en la costa | Tabla revisada contra lo medido | 2 | 0 |
| F10 | `REVIEW.md` interno, auditoría de Gemini Hydrogen, paper en español e inglés | Auditoría respondida | 6–8 | 0 |


---

# Sesión 3 — 17:50 a ~21:50 (hora de Ecuador)

Luis dio 4 horas más y pidió concentrarse en este problema. Lo de la diapositiva del pandeo queda descartado.

## F8a — Histogramas horarios de HR por celda (`scripts/f8a_hist_rh.py`)

**Qué es:** para cada mes y cada una de las 400 celdas del país, un histograma de la HR horaria (bins de 0,5 %, solo horas con T > 0 °C). Sirve para corregir la HR y recalcular el TOW sin volver a leer ERA5.

**Comprobación:** en marzo de 2020, el conteo de horas con HR ≥ 80 % coincide exactamente con F1 en las 400 celdas.

**Corrida en Actions 48424299047:**
- 8 máquinas, de 7,3 a 12,3 min cada una, unos **77 min-máquina**;
- "reunir" tomó 15 s;
- 144 archivos.

## F7e — ¿Se puede corregir la HR de ERA5? (`scripts/f7e_correccion_sesgo.py`)

**Datos:** 36 estaciones ISD con 1.000 o más observaciones.
- Se excluyen dos **[SUPUESTO]**: General Rivadeneira (coordenadas dudosas) y Limoncocha (sesgo de T de +9,9 °C, dato sospechoso).
- La validación deja fuera **la celda completa** de la estación objetivo, es decir, todas las estaciones que comparten esa celda.
- Regla de regiones nueva, en `src/geo.py` **[SUPUESTO]**: Galápagos si lon < −85; sierra si la altura es de 1.200 m o más; si no, costa u oriente según un eje andino aproximado (lon = −78,6 + 0,2·lat). Con 1.000 m, Puyo, Macas y Shell caían en la sierra; con 1.200 m, Catamayo queda en la sierra.

**Modelos probados:**
- M0: sin corrección;
- M1: mediana de la región;
- M2: recta según la diferencia de altura entre celda y estación;
- M3: M1 más la recta dentro de la región.

**[CALCULADO] Error absoluto medio del sesgo de HR predicho, en puntos, dejando uno fuera:**

| Región | Estaciones | M0 | M1 | M2 | M3 |
|---|---|---|---|---|---|
| Todas | 36 | 4,61 | 3,95 | 4,26 | **3,88** |
| Sierra | 17 | 5,99 | 3,94 | 4,27 | **3,81** |
| Costa | 9 | 3,61 | **3,44** | 4,39 | 4,44 |
| Oriente | 7 | 3,00 | 4,22 | 4,37 | **2,88** |
| Galápagos | 3 | 3,60 | 4,90 | 3,46 | 4,90 |

**Lectura:**
- **Solo en la sierra la corrección mejora de verdad:** ERA5 es +6,5 puntos más húmedo de forma sistemática, y corregirlo baja el error de 6,0 a 3,9 puntos.
- En la costa y el oriente el sesgo es de cada sitio (microclima): ningún modelo regional lo reduce.
- **Queda un error irreducible de unos ±4 puntos de HR por sitio.**
- Para el mapa se usa M1 en la sierra, porque M3 necesita la altura del sitio, y M0 en el resto.

## F8b — TOW corregido y su validación (`scripts/f8b_tow_corregido.py`)

**Corrección:** sierra, HR − 6,54 puntos; resto, sin cambio. Banda: ± el error absoluto medio de la región.

**[CALCULADO] Validación con 10 sitios.** En la sierra, la corrección de cada sitio se calcula sin las estaciones de su propia celda.

| Sitio | Medido (h) | ERA5 (h) | Corregido (h) | Banda (h) | ¿Dentro? |
|---|---|---|---|---|---|
| Latacunga (ISD) | 5.266 | 6.188 | 5.168 | 4.368–5.798 | sí |
| Cuenca (ISD) | 4.492 | 5.937 | 4.825 | 3.883–5.546 | sí |
| Quito, nuevo aeropuerto (ISD) | 4.802 | 5.338 | 3.967 | 2.815–4.871 | sí |
| Riobamba (MICAT) | 4.936 | 5.178 | 4.248 | 3.496–4.837 | no (por poco) |
| Manta (ISD) | 5.251 | 4.643 | 4.643 | — | sí |
| Esmeraldas (MICAT) | 6.216 | 5.986 | 5.986 | — | sí |
| Guayaquil (ISD 2015–24) | 2.701 | 5.423 | 5.423 | — | **no** |
| Guayaquil (MICAT) | 2.800 | 5.394 | 5.394 | — | **no** |
| Salinas (MICAT) | 2.105 | 4.497 | 4.497 | — | **no** |
| San Cristóbal (MICAT) | 1.767 | 7.966 | 7.966 | — | **no** (celda de mar) |

- Nivel τ correcto: 6 de 10 sin corregir, **8 de 10 corregido**.
- Error absoluto medio: 1.789 h sin corregir, 1.670 h corregido.
- Lo medido cae dentro de la banda en 5 de 10 sitios.

**Conclusión:**
- **En la sierra el TOW corregido es útil** (3 de 4 dentro de la banda).
- **En la costa seca (Guayaquil y Salinas) el reanálisis falla por más del doble y no hay corrección regional que lo arregle.** Ahí hacen falta estaciones locales.
- En Galápagos no se puede usar ERA5 de 0,25°.

**[CALCULADO] Mediana del TOW corregido por región (h/año):**

| Región | TOW | Banda |
|---|---|---|
| Sierra | 5.100 | 3.752–6.034 |
| Costa | 5.878 | sin corrección; no fiable en la franja seca |
| Oriente | 6.792 | — |

Mapa en `results/f8/mapa_tow_corregido.png`.

## F9 — Categoría "base", lejos del mar y de la industria (`scripts/f9_categoria_base.py`)

**Supuestos:**
- Clima: medias 2015–2024 de ERA5, corregidas en la sierra (HR − 6,54 puntos; T + 3,04 °C).
- Contaminación de fondo **[SUPUESTO]**, tomada de Guayaquil y Riobamba del MICAT: Pd = 1,5 y Sd = 2 mg/m²·d.

**[CALCULADO]**
- **Acero:** C2 en las 373 celdas continentales (costa 127, oriente 119, sierra 127). La banda de −33/+50 % no cruza ningún límite. Pérdida mediana: costa 11,9; oriente 13,3; sierra 11,2 µm/año.
- **Zinc:** en el límite C2/C3 en casi todo el país (la banda cruza el límite en 361 de 373 celdas). La FDR pone C3 en 101 de 119 celdas del oriente y en 34 de 127 de la costa.
- Contraste con lo medido tierra adentro y sin sal: Guayaquil 0,33 µm/año y Riobamba 0,10 µm/año de zinc dan C2 (F3); el acero, Quito y Guayaquil C2. **Coincide con C2.** Recordar que la FDR del zinc duplica lo medido (F3).

**Lectura (el hallazgo de fondo):** el clima por sí solo deja casi todo el Ecuador continental en **C2**.

**Lo que sube la categoría es la sal o el SO₂, no el clima.** Por eso un mapa de corrosividad basado en clima (TOW, HR, T) dice muy poco. Lo que hace falta es un **mapa de depósito de cloruros** en la franja costera y de SO₂ junto a las fuentes industriales.

Para la costa, la regla de F6: en el acero, ~16 mg/m²·d de cloruro llevan a C3, ~59 a C4 y ~133 a C5.

## F10 — La FDR en el gradiente costero de Puerto López (`scripts/f10a`, `f10b`)

**Datos:**
- Acero: Tabla 5 de Guerra-Mera et al. 2024, tres réplicas de un año (dic-2016 a nov-2017), cotejadas contra el PDF.
- Cloruros: **digitalizados de la Fig. 3** con un script (marcadores ubicados por píxel; 1 px = 0,28 mg/m²·d). Resultados en mg/m²·d: OES-1 (−100 m) 126,1; OES-2 (20 m) 51,3; 100 m 48,5; 250 m 43,2; 600 m 37,0; 930 m 34,1; 1.000 m 37,6. Coinciden con la curva ajustada por los autores.
- **Importante:** los cloruros se midieron con **placa seca**, no con la candela húmeda que usa la ISO.
- Clima del área según el texto: HR 92 %, T 24 °C.

**Supuestos:**
- Pd = 1,5, con sensibilidad para 0,7 y 5.
- Conversión de placa seca a candela húmeda: ×2,40, que es la razón medida en el mismo litoral por CENIC 2016 (148,00/61,66).

**[CALCULADO]** Con Pd = 1,5, en las 6 estaciones de tierra firme:

| Caso de cloruros | Razón FDR/medido (media geométrica) | Categorías acertadas |
|---|---|---|
| (A) Placa seca tal cual | 1,76 | **0 de 6** (FDR C4, medido C3) |
| (B) Equivalente de candela | 2,90 | 0 de 6 (FDR C5) |

- OES-1, sobre el mar: FDR C5 contra C4 medido.
- Con Pd = 0,7 o 5 el resultado casi no cambia (razón de 1,70 a 3,06).

**Sensibilidad a la humedad:**
- La celda ERA5 del área (dic-2016 a nov-2017) da HR 84,5 % y T 24,1 °C, más seca que el 92 % del artículo.
- Para que la FDR igualara lo medido (caso A) haría falta una HR de 70,6 % a 80,6 %. **No hay una humedad plausible que la cuadre.**

**Lectura:**
- En la costa de Manabí la FDR del acero **sobreestima** la corrosión entre 1,8 y 2,9 veces, y sube la categoría en 1 o 2 niveles.
- En Salinas y San Cristóbal (MICAT) casi acertó. En Esmeraldas subestimó 3 veces.
- **En el Ecuador la FDR se equivoca por un factor de ~2 hacia ambos lados.** Es el mismo orden de error que en todo el MICAT (F5: desviación de ln(razón) 0,66).
- **Consecuencia para F6:** los umbrales de cloruros de la FDR pueden **adelantar** la categoría en la costa. La regla útil sigue siendo **medir**: probetas de un año, o al menos cloruros con candela húmeda junto con una probeta de acero.

## v03 — Tabla 6 de Chico 2017, verificada

`validacion/v03_chico_tabla6.py` coteja el CSV celda por celda contra el XML de texto completo de Europe PMC (PMC5553418): **PASA**, 54 filas × 8 columnas. El pendiente de F5 queda cerrado.

## F11 — Síntesis de la prueba de la FDR del acero (`scripts/f11_sintesis_fdr.py`)

**[CALCULADO]**

| Grupo | n | Razón FDR/medido (media geométrica) | Desviación de ln | Aciertos | FDR baja | FDR sube | Error ≥ 2 categorías |
|---|---|---|---|---|---|---|---|
| Ecuador MICAT 1993–94 | 5 | 0,87 | 0,73 | 4 | 1 | 0 | 1 |
| Ecuador Puerto López (Cl placa seca) | 6 | 1,76 | 0,11 | 0 | 0 | 6 | 0 |
| Ecuador Puerto López (Cl ×2,40) | 6 | 2,90 | 0,11 | 0 | 0 | 6 | 6 |
| MICAT de otros países | 54 | 0,79 | 0,66 | 33 | 17 | 4 | 7 |

- **Ecuador, MICAT más Puerto López (caso A), 11 sitios:** 4 aciertos, la FDR baja 1 categoría y sube 6.
- Ojo: los 6 sitios de Puerto López son un solo estudio, con el mismo clima y el mismo método; en la práctica cuentan como **un** sesgo, no como seis datos independientes.

**Figura:** `results/f11/fdr_vs_medido.png`, la FDR contra lo medido en escala logarítmica, con la banda ISO y los límites de categoría.

**Conclusión central del trabajo hasta aquí:** la estimación de escritorio de la ISO 9223 para el acero tiene un error típico de **factor 2** en el Ecuador y en Iberoamérica.
- En los sitios ecuatorianos con datos completos acierta la categoría en menos de la mitad de los casos (4 de 11).
- Se equivoca **hacia ambos lados**: subestima donde hay contaminación industrial (Esmeraldas) y sobreestima en la costa muy húmeda de Manabí.
- **Para auditoría:** la categoría de la FDR es una primera aproximación. Para decidir espesores de protección hace falta **medir** (probetas de un año según ISO 9226, o al menos cloruros y SO₂ según ISO 9225).

## F12 — ¿Por qué falla ERA5? Ciclo diario de la HR en 2020 (`scripts/f12_ciclo_diario.py`)

**Método:** HR media por hora local, en la estación (ISD) y en su celda ERA5, solo en las horas con observación.

**[CALCULADO] Sesgo ERA5 − estación (puntos de HR) y amplitud diaria:**

| Sitio | Noche (0–6 h) | Tarde (11–16 h) | Amplitud estación | Amplitud ERA5 |
|---|---|---|---|---|
| Quito (Tababela) | +1,6 | **+19,4** | 49,6 | 29,4 |
| Cuenca | +1,5 | **+13,5** | 42,2 | 26,2 |
| Latacunga | +4,5 | **+12,2** | 37,0 | 28,3 |
| Guayaquil | **+6,0** | +7,5 | 22,7 | 20,8 |
| Manta | −0,9 | **−9,6** | 14,2 | 23,8 |
| Salinas | −3,9 | **−9,4** | 21,6 | 22,1 |

En Salinas la estación no observa de noche: el valor de "noche" sale de las 6 h.

**Lectura:**
- **Sierra:** ERA5 acierta las noches húmedas, pero **no seca lo suficiente en la tarde**. El ciclo diario es la mitad de amplio que el real. Por eso en la sierra cuenta de más las horas sobre 80 %.
- **Guayaquil:** ERA5 es más húmedo **todo el día**. De noche pasa de 85 %, mientras la estación queda cerca del 80 %. Esa franja nocturna justo sobre el umbral explica que el TOW se duplique.
- **Manta y Salinas:** pasa lo contrario. ERA5 es **más seco en la tarde**: la celda mezcla mar con el desierto costero.
- **Conclusión:** el error no es un desplazamiento constante sino una **deformación del ciclo diario**, distinta según el régimen. Una corrección seria tendría que ajustar el ciclo hora por hora (mapeo de cuantiles por hora), y para eso hacen falta estaciones horarias. Esto explica por qué la corrección regional de F7e solo funciona en la sierra.
- Figura: `results/f12/ciclo_diario_2020.png`.

## F13 — Corrección hora por hora (`scripts/f13a`, `f13b`)

**F13a:** series horarias de ERA5 en las celdas de las estaciones ISD y MICAT.
- Corrida en Actions **48429239308**: 8 máquinas, de 7,0 a 10,8 min cada una, unos **72 min-máquina**; "reunir" tomó 24 s.
- Resultado: 18 MB en `results/f13a/`.

**F13b:**
- Sesgo de ERA5 por hora local y región: mediana de las estaciones, sin las de la celda objetivo.
- Tabla en `results/f13/sesgo_horario_region.csv`. **[CALCULADO]** En la sierra el sesgo va de +1 a +2 puntos de madrugada a **+11 a +13 puntos entre las 13 y las 17 h**. En la costa es de −4 a −8 puntos al mediodía, pero mezcla sitios opuestos (Guayaquil frente a Manta y Salinas).

**[CALCULADO] Validación en 9 sitios** (5 ISD de 2015–2024 y 4 MICAT de 1993–94; San Cristóbal excluida):

| Corrección | Error medio en sierra | Error medio en costa | Nivel τ correcto |
|---|---|---|---|
| Sin corrección | 782 h | 1.708 h | 6 de 9 |
| Constante (F8b, solo sierra) | 486 h | 1.708 h | **8 de 9** |
| Horaria (todas las regiones) | **385 h** | 2.312 h | 6 de 9 |

**Lectura:**
- En la **sierra**, la corrección horaria es la mejor: el error baja de 782 a 385 h, alrededor del 8 % del TOW.
- En la **costa**, la corrección horaria **empeora** el resultado. Lleva a Guayaquil a 6.470 h, porque aplica el patrón seco de Manta y Salinas a un sitio que ERA5 ya hace demasiado húmedo.
- **Elección para el mapa:** corrección horaria en la sierra y ninguna en la costa ni en el oriente. Así queda el error mínimo en cada región. Lo que sigue sin resolverse es la costa seca (Guayaquil y Salinas).

## F13c y F13d — Mapa final del TOW, 2015–2024

**Corrida en Actions 48431601416** (`f13c`): 8 máquinas, de 5,4 a 9,2 min cada una, unos **56 min-máquina**; "reunir" tomó 12 s.

**Corrección:** horaria en la sierra; sin corrección en el resto. Banda de ±MAE de F7e. La suma de horas se comprobó contra el calendario (87.672 h).

**[CALCULADO] Resumen por región** (`results/f13/resumen_region.csv`):

| Región | Celdas | Mediana sin corregir (h) | Mediana corregida (h) | P10–P90 (h) | τ4 / τ5 | Banda cruza nivel |
|---|---|---|---|---|---|---|
| Sierra | 127 | 6.483 | **5.375** | 4.115–6.221 | 73 / 54 | 83 celdas |
| Costa | 127 | 5.878 | 5.878 | 4.263–7.759 | 46 / 77 (τ3: 4) | 68 celdas |
| Oriente | 119 | 6.792 | 6.792 | — | 0 / 119 | 1 celda |
| Galápagos | 27 | 7.863 | — | — | — | no fiable (celdas de mar) |

**Figura:** `results/f13/mapa_tow_final.png`.

**Lectura:**
- Con la corrección, en la sierra **predomina τ4 en lugar de τ5**.
- **El límite τ4/τ5 (5.500 h) cae justo donde está el país:** en dos tercios de la sierra y la mitad de la costa, la banda de incertidumbre cruza ese límite.
- Por eso el nivel τ no discrimina bien dentro del Ecuador. Junto con F9, esto confirma que **el clima no es lo que separa las categorías aquí.**

## Producto para auditoría (borrador)

`GUIA-AUDITORIA.md`: qué dicen los datos, un procedimiento de 5 pasos (costero, industrial, de dónde sale la categoría declarada, cuándo medir, tierra adentro) y referencias rápidas. Cada afirmación remite a su script o fuente.

**Estado:** sin auditoría externa.

## F14 — ¿El error de la FDR viene de medir mal las entradas? (`scripts/f14_ruido_entradas.py`)

**Método:** Monte Carlo con 2.000 réplicas sobre 59 sitios (54 del MICAT de otros países y 5 de Ecuador).

**Supuestos [SUPUESTO]** sobre el error de medición de las entradas:
- Pd y Sd: ±35 % (desviación de ln 0,3);
- T: ±0,5 °C;
- HR: ±3 puntos.

**[CALCULADO]**

| Dispersión de ln(FDR/medido) | Valor |
|---|---|
| Observada | 0,657 |
| Solo por el error de las entradas (mediana) | 0,160 |
| Solo por el error de las entradas (percentil 95) | 0,186 |

El error de las entradas explica **~6 % de la varianza** observada.

**Lectura:**
- El error de factor 2 **no** se debe a medir mal el clima o la contaminación. Es estructural de la FDR: hay factores que la ecuación no incluye, como otros contaminantes, la lluvia o la orientación de la probeta.
- Coincide con lo que dice la propia norma (Anexo A.4): la incertidumbre de la función domina.

## F9b — ¿Depende la categoría base del fondo supuesto? (`scripts/f9b_sensibilidad_fondo.py`)

**Método:** Pd entre 0,7 y 5 y Sd entre 1 y 5 mg/m²·d, en 16 combinaciones, para las 373 celdas continentales.

**[CALCULADO]**
- **Acero:** C2 en las 373 celdas en 15 de las 16 combinaciones. Solo con Pd = 5 y Sd = 5 pasan 17 celdas a C3. **"Acero C2 tierra adentro" es robusto.**
- **Zinc:** depende del fondo:
  - con Sd = 1 casi todo es C2;
  - con Sd = 2 y Pd = 1,5, 232 celdas en C2 y 141 en C3;
  - con Sd ≥ 3, mayoría C3.

  Como la FDR del zinc duplica lo medido (F3), y lo medido tierra adentro es C2, la categoría del zinc **no se puede decidir con la FDR**. Hay que medirla.

## F15 — ¿Representa un solo año al clima? (`scripts/f15_variabilidad_anual.py`)

**Método:** ERA5 de 2015 a 2024, mediana regional por año.

**[CALCULADO] Coeficiente de variación entre años:**

| Región | TOW | Pérdida de acero (FDR, fondo Pd 1,5 y Sd 2) | Rango de la pérdida |
|---|---|---|---|
| Costa | 6,1 % | 3,3 % | 11,1–12,4 µm/año |
| Oriente | 4,9 % | 4,2 % | — |
| Sierra | 2,8 % | 2,3 % | — |

**Lectura:**
- La variación del clima de un año a otro cambia la estimación en unos pocos por ciento, muy por debajo del error de factor 2 de la FDR (F11).
- Que las mediciones sean de un solo año importa más por la contaminación (sal, SO₂) y por la propia probeta que por el clima.
- **Observación sin interpretar:** en las tres regiones la HR mediana de ERA5 baja hacia 2024 (costa de 85,0 % en 2015 a 81,0 % en 2024). No se analiza aquí si es una señal real o un artefacto del reanálisis.

## Monge (1990): cloruros de exposición corta, leídos

Tesis ESPOL, Tablas IV y V. Se incorporó a `data/inventario_cloruros_ecuador.csv`, que ahora tiene 28 filas.

**[PUBLICADO]** Método del mechero húmedo (candela):
- **Salinas, Base Naval, 12 días de mayo de 1990:** de 1.553 mg/m²·d a 20 m del mar a 444 a 240 m.
- **Campus ESPOL, 17 días de julio de 1990:** 52,2.

Los valores son coherentes con la fórmula de la tesis (mg Cl ÷ (0,01 m² × días)).

**Comparación con los promedios anuales del MICAT (1993–94):**
- Salinas: 36,3; el transecto de Monge está entre 12 y 43 veces por encima, aunque la distancia de la estación MICAT al mar no se publicó.
- Campus ESPOL: 1,59, es decir, **unas 33 veces menos** que la exposición corta.

**Lectura:**
- Las exposiciones cortas sobreestiman en un orden de magnitud el depósito anual. Pueden captar episodios de viento o pesar errores del método.
- **Consecuencia práctica:** para clasificar hay que medir **12 meses**. Se añadió a `GUIA-AUDITORIA.md` y a `PLAN-CAMPANA-CLORUROS.md`.

## Cierre de la sesión 3 (~19:00)

**Cómputo de la sesión 3** (Actions, 8 máquinas como máximo, sin cancelaciones):

| Corrida | Qué hizo | Uso |
|---|---|---|
| 48424299047 | F8a | ~77 min-máquina |
| 48429239308 | F13a | ~72 min-máquina |
| 48431601416 | F13c | ~56 min-máquina |

- **Total de la sesión:** unas 3,4 h-máquina.
- **Total del problema hasta hoy:** unas 5,9 h-máquina.

**Verificación final:** se volvieron a correr 3 validaciones y 18 scripts de análisis desde los datos del repositorio. Todos terminan sin error y reproducen exactamente los archivos versionados (`git status` limpio).

**Entregables nuevos:**
- `REVIEW.md` (revisión interna);
- `GUIA-AUDITORIA.md` (borrador para auditoría);
- `PLAN-CAMPANA-CLORUROS.md` (propuesta de campaña);
- `paper/borrador-es.md` y `paper/draft-en.md`;
- `data/inventario_cloruros_ecuador.csv` (28 mediciones);
- prompt para la auditoría de Gemini, en el proyecto de Claude (`claude/prompt-gemini-auditoria-corrosividad.md`).

**Queda pendiente, y depende de Luis o de terceros:**
1. La auditoría de Gemini Hydrogen.
2. Guerra et al. 2018 (de pago) y el estudio de Manta (Rev. CENIC, ref. 13 de Guerra-Mera 2024).
3. Datos horarios de estaciones de la costa seca (INAMHI), para corregir el reanálisis allí.
4. Socios con laboratorio para la campaña de cloruros.

---

# 2026-12-10 — Auditoría de Gemini y respuesta

**14:15, Gemini:** auditoría entregada por Luis a las 14:20, guardada en `problems/atmospheric-corrosivity-ecuador/AUDITORIA-GEMINI.md`.
- **Veredictos:** 5 correctos, 4 dudosos, 0 incorrectos.
- Gemini ejecutó v01–v03, f3, f5, f10a, f10b, f11, f14, f7e y f13b, y reprodujo los números.

**Respuesta de Claude:** detalle en `RESPUESTA-AUDITORIA.md`. Lo principal:
1. **La afirmación central cambia de intensidad.** Puerto López cuenta como **una** localidad, así que queda: 4 de 6 localidades ecuatorianas (4/5 MICAT y 0/1 transecto) y 61 % en el MICAT.
   - **[CALCULADO, `f11`]** Error mediano |FDR/medido|: factor 1,50 en el MICAT de otros países y 1,47 en el MICAT Ecuador.
   - Fracción con error mayor que el doble: 26 % y 40 %, respectivamente.
   - Se retira la frase "error típico de factor 2" en el paper, la guía, el README y el REVIEW. La sección F11 de arriba conserva la redacción original como registro histórico.
2. **Amazonía:** el C2 es una extrapolación sin mediciones. La Tabla C.1 de la ISO 9223 (informativa, pág. 13, **verificada en la copia de Luis**) asigna C3 a "Subtropical and tropical zone, atmosphere with low pollution". Así queda en el paper y en la guía.
3. **Puerto López:** la sensibilidad a la HR pasa a las limitaciones del paper.
4. **Guía:** el paso 1 queda en mar abierto, con estuarios como "evidencia mixta, medir"; el paso 5 queda solo para el acero en costa y sierra.
5. **Correcciones de código:**
   - `f14`: docstring corregido;
   - `f7d`: usa la regla de regiones común;
   - `f13b`: sin aviso de medianas vacías;
   - `f11`: imprime el conteo por localidades y la mediana del error.

   Se volvieron a correr: F13b da los mismos números (782/486/385 h en la sierra) y F14 los mismos (0,657 / 0,160).
6. **Novedad, referencia nueva:** proyecto EPN PIJ-17-02, director F. Cadena. Leímos el acta de finalización de 2021 (<https://bibdigital.epn.edu.ec/bitstream/15000/23549/2/PIJ-17-02-Acta%20Finalizacion.pdf>).
   - Tuvo estaciones en nueve ciudades, con categorías de C2 a C4 (C4 en Esmeraldas).
   - Las estaciones "siguen en pleno funcionamiento".
   - Propuso un "Mapa de corrosividad atmosférica del Ecuador", **presentado para financiamiento externo** con el Municipio de Quito.
   - No encontramos un mapa publicado. Se cita en el paper (ref. 15). **Socio natural para la campaña de cloruros.**

## 2026-12-10, 14:30 — Papers finales (ES y EN)

Carpeta: `papers/corrosividad-iso9223-ecuador/`.
- **LaTeX:** `paper.es.tex` y `paper.tex`, 8 páginas cada uno, sin avisos de compilación.
- **PDF:** `Campozano_2026_corrosividad_ISO9223_Ecuador_ES.pdf` y `Campozano_2026_atmospheric_corrosivity_ISO9223_Ecuador_EN.pdf`.
- **Figuras vectoriales** en los dos idiomas, generadas por `problems/atmospheric-corrosivity-ecuador/paper/figuras.py` a partir de los resultados versionados.
- **Contenido:** ya incorpora todas las correcciones de la auditoría.
- **Fecha:** 10 de diciembre de 2026. El DOI queda pendiente: la subida a Zenodo la hace otra sesión.
