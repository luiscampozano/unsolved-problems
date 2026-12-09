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
