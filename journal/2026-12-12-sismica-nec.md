# Diario: espectros de diseño de la NEC frente a los sismos registrados en el Ecuador

- **Fecha:** 2026-12-12 (hora de Ecuador, UTC−5)
- **Autor del proyecto:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090)
- **Sesión 1:** Claude (Opus 5.5). Disección, revisión de literatura, subproblemas y hoja de ruta. **Todavía no se ha calculado nada.**
- **Código (cuando lo haya):** `problems/seismic-design-spectra-ecuador/`
- **Problemas hermanos con el mismo esquema "norma frente a datos locales":**
  - pandeo distorsional, `problems/cold-formed-distortional-buckling/` (DOI 10.5281/zenodo.24990340);
  - corrosividad ISO 9223, `problems/atmospheric-corrosivity-ecuador/` (DOI 10.5281/zenodo.25069064).

> Regla de esta sesión: este diario no tiene números propios. Cada número viene de una fuente leída, con su enlace. Cada afirmación lleva una de estas marcas:
> - **[PUBLICADO]**: sale de una fuente que se leyó en esta sesión.
> - **[SUPUESTO]**: es una decisión nuestra, que habrá que justificar.
> - **[HIPÓTESIS]**: es lo que se quiere probar.
> - **[EXPLORACIÓN]**: es una consulta rápida a una fuente pública, sin cálculo; queda anotado cómo repetirla.

---

## 1. Disección del problema en español sencillo

### 1.1 Por qué tiembla el Ecuador: la tectónica

La corteza terrestre está partida en **placas**, como baldosas que flotan y se empujan.

Frente a la costa ecuatoriana, la **placa de Nazca** (fondo del Pacífico) se mete por debajo de la **placa Sudamericana** a unos pocos centímetros por año. Ese movimiento de meterse una placa bajo otra se llama **subducción**.

**Analogía de planta:** dos bandas transportadoras que se encuentran, una pasando por debajo de la otra. Si el contacto se traba, la tensión se acumula. Cuando se destraba de golpe, todo salta. Ese salto es el terremoto.

La subducción produce tres tipos de sismo, y conviene distinguirlos porque cada uno "suena" distinto en las estructuras:

| Tipo | Dónde ocurre | Ejemplo | Por qué importa |
|---|---|---|---|
| **Interfase** (*interface*) | En el contacto entre las dos placas, de 0 a ~50 km de profundidad, frente y bajo la costa | Pedernales, 16-abr-2016, Mw 7,8 | Los más grandes (Mw 8+). Duran mucho y tienen mucha energía en periodos largos |
| **Intraplaca o *inslab*** | Dentro de la placa de Nazca ya hundida, a 50–300 km bajo el continente | Sismos profundos bajo la sierra y el oriente | Llegan lejos con poca pérdida y sacuden ciudades del interior |
| **Cortical** (*crustal*) | En fallas dentro de la placa Sudamericana, a menos de ~30 km de profundidad, sobre todo en la sierra | Sistemas de fallas de Quito, Pallatanga, Chingual–Cosanga | De magnitud moderada, pero muy cerca de las ciudades. Pueden ser más destructivos que un megasismo lejano |

La revisión que actualizó las zonas fuente para el peligro sísmico del país divide la sismicidad en estos tipos. Separa la sismicidad superficial (0–50 km) de la intermedia (50–300 km) **[PUBLICADO]**: Yepes et al. (2016), *Tectonics* 35(5):1249–1279, DOI [10.1002/2015TC003941](https://doi.org/10.1002/2015TC003941).

Para dar una idea de la escala de esta costa: Pedernales rompió la misma zona del sismo Mw 7,8 de 1942 **[PUBLICADO]**. El análisis geodésico posterior propuso que esta zona tiene "superciclos" que incluyen el megasismo de 1906 (M 8,8) **[PUBLICADO]**: Nocquet et al. (2017), *Nature Geoscience* 10:145–149, DOI [10.1038/ngeo2864](https://doi.org/10.1038/ngeo2864).

### 1.2 Qué es un espectro de respuesta

Durante un sismo, un **acelerógrafo** (un sensor de aceleración anclado al suelo) graba cómo se mueve el terreno segundo a segundo. Esa curva es el **acelerograma**. Su valor máximo es la **PGA** (*peak ground acceleration*, aceleración máxima del suelo), medida en fracciones de **g** (la gravedad, 9,81 m/s²).

Pero a un edificio no le importa solo el pico del suelo. Le importa cómo **resuena** con ese movimiento.

Cada estructura tiene un **periodo natural T**: el tiempo que tarda en ir y volver si la empujas y la sueltas.
- Una nave industrial baja de acero rígida: T ≈ 0,2–0,5 s.
- Un edificio de 10 pisos: T ≈ 1 s.
- Una torre alta: T de varios segundos.

**Analogía de planta:** un tanque elevado sobre patas es como un péndulo invertido. Si la bomba vibra justo al ritmo natural del tanque, la oscilación crece aunque la vibración sea pequeña. Eso es **resonancia**.

El **espectro de respuesta** sale de hacer este experimento con la computadora:
1. Se imagina una fila de péndulos simples, cada uno con un periodo distinto (0,01 s, 0,02 s, … 4 s).
2. Todos tienen el mismo **amortiguamiento**: la fricción interna que apaga la oscilación. Por norma se usa el **5 %** del amortiguamiento crítico.
3. Se sacude la fila con el acelerograma registrado.
4. Se anota la aceleración máxima que sufre cada péndulo.

La curva "aceleración máxima frente a periodo" es el espectro, y se escribe **Sa(T)** (aceleración espectral). Se lee así: *"a un edificio de periodo T, este sismo le exigió Sa(T)"*.

### 1.3 Qué es un espectro de diseño

Un espectro registrado describe **un sismo en un sitio**. Un **espectro de diseño** es la curva que la norma manda usar para diseñar en un sitio. Representa **el sismo que se considera razonable esperar** en un periodo de retorno, no un sismo en particular.

En la NEC-SE-DS ese sismo es el que tiene **10 % de probabilidad de ser superado en 50 años**, es decir, un **periodo de retorno de 475 años** **[PUBLICADO]**: NEC-SE-DS (2014/2015), pp. 12 y 40; copia leída en <https://ce.berkeley.edu/sites/default/files/assets/news/NEC_SE_DS_%28peligro%20sismico%29.pdf>.

Es una curva **suavizada**: un "techo" plano en periodos cortos y una bajada en periodos largos. Envuelve muchos sismos posibles, pesados por su probabilidad.

**Analogía de planta:** el espectro de diseño es la **presión de diseño de un recipiente**. No es la presión de un día concreto. Es la que se fija para cubrir la operación esperada, con margen. Que un día la presión real la supere no significa que el cálculo esté mal. Pero si la supera **a menudo** o **por mucho**, hay que revisar la presión de diseño.

### 1.4 Cómo arma la NEC su espectro (NEC-SE-DS 2015, vigente)

Todo sale de la copia de la NEC-SE-DS citada arriba **[PUBLICADO]**. Los valores numéricos se transcribirán a código y se cotejarán contra el PDF en la fase F0.

**Factor de zona Z** (Tabla 1, p. 27). Es la aceleración del suelo en roca para el sismo de diseño, en fracción de g:

| Zona | I | II | III | IV | V | VI |
|---|---|---|---|---|---|---|
| Z | 0,15 | 0,25 | 0,30 | 0,35 | 0,40 | ≥ 0,50 |

La costa está en zona VI (Z = 0,50, valor saturado) o V. Guayaquil está en zona V (Z = 0,40).

**Tipos de perfil de suelo** (Tabla 2, pp. 29–30). Se clasifican por **Vs30**, la velocidad promedio de las ondas de corte en los primeros 30 m. Un suelo blando es "lento" y un suelo duro es "rápido".

| Tipo | Vs30 (m/s) | Qué es |
|---|---|---|
| A | ≥ 1500 | Roca dura |
| B | 760–1500 | Roca |
| C | 360–760 | Suelo muy denso o roca blanda |
| D | 180–360 | Suelo rígido |
| E | < 180 | Suelo blando, arcillas |
| F | — | Casos especiales: licuable, turba, etc. Requiere estudio del sitio |

**Factores de amplificación del suelo** (pp. 31–32). Son tres "multiplicadores" que dependen del tipo de suelo y de la zona:

- **Fa:** amplifica los **periodos cortos** (estructuras rígidas).
- **Fd:** amplifica el **desplazamiento** de roca en periodos intermedios.
- **Fs:** representa el **comportamiento no lineal del suelo**, que se "ablanda" con sacudidas fuertes. Mueve el punto donde termina el techo del espectro.

**Analogía de planta:** el suelo blando es como un **colchón de agua bajo una máquina**. Sacudida en la base, la máquina se mueve más que el piso de concreto, y con un ritmo más lento.

| Suelo | Fa (zonas I…VI) | Fd (zonas I…VI) | Fs (zonas I…VI) |
|---|---|---|---|
| A | 0,9 | 0,9 | 0,75 |
| B | 1 | 1 | 0,75 |
| C | 1,4 · 1,3 · 1,25 · 1,23 · 1,2 · 1,18 | 1,36 · 1,28 · 1,19 · 1,15 · 1,11 · 1,06 | 0,85 · 0,94 · 1,02 · 1,06 · 1,11 · 1,23 |
| D | 1,6 · 1,4 · 1,3 · 1,25 · 1,2 · 1,12 | 1,62 · 1,45 · 1,36 · 1,28 · 1,19 · 1,11 | 1,02 · 1,06 · 1,11 · 1,19 · 1,28 · 1,40 |
| E | 1,8 · 1,4 · 1,25 · 1,1 · 1,0 · 0,85 | 2,1 · 1,75 · 1,7 · 1,65 · 1,6 · 1,5 | 1,5 · 1,6 · 1,7 · 1,8 · 1,9 · 2 |

**Espectro elástico de diseño** (pp. 33–35), con amortiguamiento del 5 %:

- Techo plano: **Sa = η · Z · Fa**, para 0 ≤ T ≤ Tc.
- Bajada: **Sa = η · Z · Fa · (Tc/T)^r**, para T > Tc.
- Fin del techo: **Tc = 0,55 · Fs · Fd / Fa**.
- Otros periodos límite:
  - T0 = 0,1 · Fs · Fd / Fa;
  - TL = 2,4 · Fd, con tope de 4 s para suelos D y E.
- Forma de la bajada: **r = 1** para todos los suelos, salvo el E, donde r = 1,5.
- **η (eta)** es la razón entre la aceleración espectral del techo y la PGA en roca, y depende de la región:

  | Región | η |
  |---|---|
  | Costa (salvo Esmeraldas) | 1,80 |
  | Sierra, Esmeraldas y Galápagos | 2,48 |
  | Oriente | 2,60 |

Fíjese en un detalle: **la costa tiene el η más bajo del país (1,80)**, aunque es donde está la fuente de los megasismos. El texto de la norma no explica esa diferencia. Será una de las cosas a probar (subproblema S2).

**Factores que reducen o aumentan la demanda:**
- **Factor de importancia I** (Tabla 6, p. 39): 1,5 para edificaciones esenciales, 1,3 para estructuras de ocupación especial y 1,0 para las demás **[PUBLICADO]**.
- **Factor de reducción R**: depende de la ductilidad del sistema estructural (sección 6.3.4, tablas 15–16). Se cotejará en F0.

**Propuesta de actualización (borrador NEC-SE-DS 2024).** Hay un borrador del MIDUVI. Tesis de 2025–2026 lo comparan con la versión de 2015 y lo tratan como **borrador, no como norma vigente** **[PUBLICADO]**:
- UPS, Guayaquil 2026: <https://dspace.ups.edu.ec/bitstream/123456789/33796/1/UPS-GT007485.pdf>;
- UPS, Quito 2025: <https://dspace.ups.edu.ec/handle/123456789/30756>.

Según la tesis de Guayaquil, el borrador cambia la forma del espectro a **Sa = 2,4 · Z · Fa y Tc = 0,45 · Fs · Fd / Fa**. Es decir, un solo η en lugar de η por región. Una tesis de la ESPOL reporta que el espectro de la "NEC-2025" es un 28 % mayor en aceleración máxima que el de la NEC-15, para su caso de estudio **[PUBLICADO]**: <https://www.dspace.espol.edu.ec/bitstream/123456789/68450/1/T-116082%20POSTG233%20CARRILLO%20MORALES.pdf>.

**No he encontrado el texto oficial del borrador ni un acuerdo ministerial que lo ponga en vigencia.** El catálogo mundial de normas del IISEE sigue listando la NEC-2015 como vigente (<https://iisee.kenken.go.jp/worldlist/Web/15_Ecuador.htm>).
**[SUPUESTO]** Se compara contra la NEC-15 (vigente). Si Luis consigue el PDF del borrador, se añade como segunda curva.

### 1.5 Qué es una GMPE (ecuación de atenuación)

Una **GMPE** (*ground-motion prediction equation*), también llamada **GMM** (*ground-motion model*) o, en español, **ecuación de atenuación**, es una fórmula empírica. Predice cuánto se moverá el suelo en un sitio a partir de:
- la **magnitud** del sismo (Mw);
- la **distancia** a la falla (por ejemplo, Rrup, la distancia más corta a la superficie de ruptura);
- el **tipo de sismo** (interfase, intraplaca o cortical);
- el **suelo del sitio**, casi siempre resumido en Vs30;
- a veces, la profundidad y otros términos.

Devuelve dos cosas para cada periodo T:
1. una **mediana**, el valor "típico";
2. una **desviación estándar σ** en logaritmo, que dice cuánto se dispersan los registros reales alrededor de la mediana.

**Analogía de planta:** una GMPE es como la **correlación de caída de presión en una tubería**. Con caudal, diámetro y longitud se predice la caída. La caída real en una planta concreta difiere por rugosidad, codos, incrustaciones, etc. La correlación se ajustó con datos de otras plantas. Para saber si sirve en la nuestra hay que medir aquí.

**Residuos y su descomposición.** Para cada registro se calcula el **residuo**:

> residuo = ln(observado) − ln(predicho por la GMPE)

Si es positivo, el sismo real fue más fuerte de lo predicho. Los residuos se separan en piezas, y cada pieza se lee como un diagnóstico distinto:

- **Término de evento (δB, *between-event*):** cuánto más fuerte o más débil fue **todo el sismo** frente a la predicción. Es como **un lote de materia prima que vino más concentrado**: afecta a todas las estaciones por igual.
- **Residuo dentro del evento (δW, *within-event*):** cuánto difiere cada estación del promedio de su propio sismo. Se divide a su vez en:
  - un **término de sitio (δS2S)**, que se repite en todos los sismos que graba una estación. Es como **un instrumento descalibrado**: siempre marca alto. Revela si el suelo amplifica más o menos de lo que dice su Vs30.
  - un resto aleatorio.

Las σ correspondientes se llaman **τ (tau)** para la parte entre eventos y **φ (phi)** para la parte dentro del evento. Una GMPE "sirve" para una región si:
1. sus residuos tienen **media cerca de cero**, es decir, no hay sesgo;
2. no muestran **tendencias** con la distancia, la magnitud o el Vs30;
3. su **dispersión** es parecida a la σ que la propia GMPE declara.

Para ordenar varias GMPE de forma objetiva existen puntajes estándar. Por ejemplo, el **LLH** (*log-likelihood*, Scherbaum et al. 2009) mide qué tan probable era observar los datos si la GMPE fuera cierta. **[SUPUESTO]** Se usará LLH; la referencia se leerá y se citará con su DOI en F4.

Advertencia metodológica clave **[PUBLICADO]**: si los datos de prueba se usaron para construir una de las GMPE evaluadas, la comparación favorece a esa GMPE. Hace falta independencia: Mak, Cotton y Schorlemmer (2017), *Seismol. Res. Lett.* 88:1212–1217, DOI [10.1785/0220170097](https://doi.org/10.1785/0220170097). Aquí importa, porque el modelo de Arteta et al. (2021) se ajustó con registros del IG-EPN (sección 2.3).

### 1.6 El flujo completo: del sismo a la comparación

```mermaid
flowchart LR
    A["Sismo<br/>(fuente: magnitud,<br/>tipo, profundidad)"] --> B["Atenuación con la distancia<br/>(la onda pierde energía<br/>al viajar: GMPE)"]
    B --> C["Amplificación del suelo<br/>(Vs30, tipo A–E:<br/>Fa, Fd, Fs)"]
    C --> D["Movimiento en el sitio<br/>(acelerograma registrado)"]
    D --> E["Espectro de respuesta<br/>Sa(T) al 5 %<br/>(calculado con código abierto)"]
    F["Espectro de diseño NEC<br/>η·Z·Fa, Tc, r<br/>(475 años)"] --> G{"Comparación<br/>por periodo T"}
    E --> G
    B -. "predicción<br/>mediana ± σ" .-> H["Residuos<br/>δB, δW, δS2S"]
    E --> H
    G --> I["¿Supera, iguala<br/>o queda bajo?"]
    H --> J["¿Qué GMPE describe<br/>mejor al Ecuador?"]
```

En palabras: el sismo suelta energía (fuente), la energía se pierde con la distancia (atenuación) y el suelo del sitio la amplifica o la filtra. El resultado es lo que graba el acelerógrafo. De ese registro se calcula el espectro. Ese espectro se compara de dos formas:
- **contra la norma** (¿la NEC lo cubría?);
- **contra las GMPE** (¿las ecuaciones que se usan para hacer mapas de peligro lo predecían?).

### 1.7 Qué significa para una estructura de acero que el espectro real supere al de diseño

Primero, lo que **no** significa: que la estructura se caiga. La NEC no pide que el edificio resista el sismo de diseño en régimen elástico, sin deformarse.
1. El espectro elástico se **divide por R** (el factor de reducción).
2. La norma confía en que la estructura absorba el resto deformándose plásticamente, como un resorte que se estira más allá de su límite sin romperse. Esa capacidad se llama **ductilidad**.
3. Los pórticos de acero dúctiles tienen R altos justamente porque el acero bien detallado es muy dúctil.

Lo que **sí** significa: si el espectro real supera al de diseño en el periodo de la estructura, la **demanda de ductilidad** es mayor que la supuesta. Las piezas tienen que estirarse más veces y más lejos. Ahí aparece la conexión directa con la auditoría de productos de acero:

- **Relación entre fluencia y resistencia (Fy/Fu) y alargamiento.** La ductilidad depende de que el acero tenga margen entre fluir y romper. Un perfil con Fy muy por encima del nominal puede hacer que fluya otra pieza que no estaba prevista, por ejemplo una conexión o una columna en vez de la viga. El principio de "viga débil, columna fuerte" depende de que los valores reales sean como los nominales.
- **Espesor y tolerancias.** En perfiles conformados en frío (correas, perfiles G), un espesor bajo de tolerancia reduce la resistencia al **pandeo local y distorsional**, que es frágil, no dúctil. Este es el problema hermano `cold-formed-distortional-buckling`.
- **Varillas.** En hormigón armado, la relación Fu/Fy y el alargamiento de las varillas controlan la ductilidad de las rótulas plásticas.

**Analogía de planta:** el espectro de diseño fija la **carga de diseño de un puente grúa**, y R es el **factor de servicio** que da la ductilidad del cable. Si la carga real supera la de diseño, el puente no colapsa automáticamente, pero ahora todo depende de que el cable tenga la elongación que dice el certificado. Por eso importa lo que audita Luis.

Esta conexión se discutirá en el paper solo en términos generales. **Ningún dato de los informes de auditoría de Luis entra al repo ni al paper, ni agregado ni anónimo.**

---

## 2. Revisión de literatura (fuentes abiertas y leídas en esta sesión)

**Qué se hizo:**
- 19 búsquedas, 6 páginas o PDF abiertos, más consultas directas a las API del USGS y de Crossref.
- 10 DOI verificados en Crossref, con título, revista, volumen y páginas. Los de Yepes et al. 2016 y Mak et al. 2017 salen de la portada de sus PDF.
- Lo que no pude abrir se marca como tal.

### 2.1 Registros de Pedernales 2016

**Beauval et al. (2017).** *Comparison of observed ground-motion attenuation for the 16 April 2016 Mw 7.8 Ecuador megathrust earthquake and its two largest aftershocks with existing GMPEs.* *Seismol. Res. Lett.* 88(2A):287–299, DOI [10.1785/0220160150](https://doi.org/10.1785/0220160150). Versión abierta en arXiv: <https://arxiv.org/abs/1812.09124>. **[PUBLICADO, leído]**

Datos y procesamiento:
- El sismo principal lo grabaron **69 estaciones** acelerográficas, a distancias de falla de 26 a 427 km.
- Las réplicas del 18-may-2016, Mw 6,7 (07:57 UTC) y Mw 6,9 (16:46 UTC), las grabaron 64 y 61 estaciones.
- Red: RENAC del IG-EPN más 7 acelerógrafos del OCP.
- Procesamiento: corrección de línea base, revisión de la relación señal/ruido y espectros al 5 % **hasta 2 s**, con la **media geométrica** de las dos componentes horizontales.

Vs30 (el punto débil):
- **Quito:** 14 sitios con perfiles del metro y de microzonificación.
- **Guayaquil:** 3 sitios con Vera-Grunauer (2014).
- **Costa:** 3 sitios medidos con MASW.
- **Resto:**
  - 33 sitios estimados por el pico H/V, con Vs30 = 4H/Tg;
  - 16 sitios "blandos" con 200 m/s;
  - 6 sitios planos con 800 m/s;
  - 14 sitios sin pico con un valor **arbitrario de 400 m/s**.
- Como alternativa usaron el Vs30 por pendiente topográfica (Wald y Allen 2007). Las diferencias llegan a ~200 m/s en el antearco y a 600 m/s en la cordillera.

GMPE probadas, todas de interfase:

| GMPE | Resultado en el estudio |
|---|---|
| Abrahamson et al. (2016, BC Hydro) | Ajusta bien la PGA del sismo principal hasta ~130 km. Más lejos, la atenuación observada es mayor salvo que se aplique el término de **trasarco** |
| Ghofrani y Atkinson (2014) | Ajusta bien, con el término de trasarco |
| Zhao et al. (2006) | Descartada porque no distingue la atenuación de alta frecuencia del trasarco, que es mayor |
| Montalva et al. (2017) | Descartada por la misma razón; es solo de antearco |

Residuos:
- Términos de evento: positivos en las dos réplicas, dentro de lo esperado (τ = 0,43).
- La φ dentro del evento es mayor que la del modelo a 1–2 s. Los autores lo atribuyen al Vs30 mal conocido y a la **directividad**: las estaciones al sur de la ruptura, a 40–80 km, grabaron más.

Limitaciones y pasos siguientes, según los autores:
- La RENAC es joven y la mayoría de sitios no está caracterizada.
- Planean "constituir una base de datos de interfase y probar las GMPE con métodos más cuantitativos" y medir todos los sitios.
- **No comparan con el espectro de la NEC.**
- **No publican los acelerogramas.** No hay declaración de disponibilidad de datos.

**Comparaciones con la NEC (ingeniería local).** Hay un artículo y varias tesis:

| Fuente | Qué hace | Hallazgo o limitación |
|---|---|---|
| Aguiar (2017), *Revista Geofísica* 67 (IPGH), <https://revistasipgh.org/index.php/regeofi/article/download/159/166/313> **[PUBLICADO, fragmento leído]** | Calcula espectros elásticos al 5 % de los registros de Pedernales y los compara con la NEC-15 | Concluye que el espectro de la NEC para la costa "tiene ordenadas espectrales muy bajas" frente a los registrados. Propone espectros de peligro uniforme con mayores ordenadas en la zona de aceleración constante |
| Artículo en la *Revista Internacional de Ingeniería de Estructuras* (ESPE), <https://journal.espe.edu.ec/ojs/index.php/riie/article/download/706/542/2150> **[PUBLICADO, fragmento leído]** | Usa APED (Pedernales), ACHN (Chone), AMNT (Manta) y AGYE (Guayaquil) | Los espectros del terremoto en Pedernales fueron "mucho más altos" que el de la NEC-15 para suelo D |
| Tesis UPSE 2021, <https://repositorio.upse.edu.ec/bitstream/46000/6504/1/UPSE-TIC-2021-0025.pdf> | Compara la NEC-15 y la ASCE 7-16 con estaciones RENAC, usando el programa ViewWave | Solo para suelos C y D |
| Tesis USFQ, <https://repositorio.usfq.edu.ec/jspui/bitstream/23000/6614/1/131146.pdf> y <https://repositorio.usfq.edu.ec/bitstream/23000/7483/1/139430.pdf> | Espectros inelásticos del sismo principal y de las réplicas | — |
| Artículo ESPE (año por confirmar), <https://journal.espe.edu.ec/ojs/index.php/riie/article/download/3107/2382/11925> | Espectros de ductilidad en Esmeraldas, Pedernales, Portoviejo y Manta | — |

**Lectura crítica [SUPUESTO, a confirmar en F3].** Estas comparaciones comparten cuatro rasgos:
1. **Pocas estaciones**, casi siempre las de la costa cercana.
2. **Procesamiento no reproducible**: programas cerrados o hojas de cálculo, sin código publicado.
3. **Tipo de suelo asumido**, no medido.
4. **Comparación directa** de un registro contra la curva de 475 años, sin preguntar si ese registro era raro o típico para un Mw 7,8 a esa distancia.

El punto 4 es el importante. Que una estación a 30 km de un Mw 7,8 supere al espectro de 475 años **puede ser perfectamente coherente con la norma**, porque un Mw 7,8 cercano es justamente el tipo de evento que domina la cola del peligro. Lo que la norma promete es una **frecuencia** de superación, no que nunca se supere.

### 2.2 Modelo de peligro sísmico del Ecuador posterior a 2016

**Beauval et al. (2018).** *A new seismic hazard model for Ecuador.* *Bull. Seismol. Soc. Am.* 108(3A):1443–1464, DOI [10.1785/0120170259](https://doi.org/10.1785/0120170259). PDF: <https://www.isterre.fr/IMG/pdf/beauval-etal-bssa2018.pdf>. **[PUBLICADO, resumen y fragmentos leídos]**
- Modelo probabilista completo, con zonas fuente actualizadas después de Pedernales.
- Usa catálogos alternativos y un modelo de fallas.
- Donde la incertidumbre es mayor (diferencia entre los percentiles 84 y 16 > 0,4 g), la controla la incertidumbre del modelo de fuentes.
- Es el estado del arte de las zonas fuente según trabajos de 2023 (Revista Internacional de Ingeniería de Estructuras 28(3):173–195, <https://journal.espe.edu.ec/ojs/index.php/riie/article/download/3361/2618/13385>).
- **Pendiente para F0:** leer qué GMPE usa y comparar sus aceleraciones con los Z de la NEC.

Otros trabajos relacionados:
- **Yepes et al. (2016):** zonas fuente y geodinámica (citado en 1.1).
- **Marinière et al. (2021), BSSA:** recurrencia del megaempuje Colombia–Ecuador a partir de la geodesia, <https://www.isterre.fr/IMG/pdf/marinie_re-etal-bssa2021.pdf>. **[PUBLICADO, fragmento]**

**Qué GMPE usó el mapa de la NEC-15.** La copia de la NEC que leí no lo dice en las secciones visibles; el anexo metodológico quedó cortado. Tesis locales de peligro sísmico usan Youngs et al. (1997), Zhao et al. (2006), Kanno (2006), Boore y Atkinson (2008) y Akkar y Bommer (2010). **Eso no prueba que sean las del mapa oficial.** **Pendiente para F0:** leer el anexo 10.1 completo de la NEC-SE-DS (desde la posición 100000 del PDF) para confirmarlo.

### 2.3 GMPE para la región (Ecuador, Colombia, Perú y Chile)

| Referencia | Qué es | Relevancia |
|---|---|---|
| Abrahamson, Gregor y Addo (2016). *Earthq. Spectra* 32:23–44, DOI [10.1193/051712EQS188MR](https://doi.org/10.1193/051712EQS188MR) | "BC Hydro", modelo global de subducción | Es el preferido por Beauval et al. (2017) para el Ecuador |
| Zhao et al. (2006). *BSSA* 96:898–913, DOI [10.1785/0120050122](https://doi.org/10.1785/0120050122) | Modelo japonés, usado en muchos mapas | Sobreatenúa el trasarco ecuatoriano en alta frecuencia (Beauval 2017) |
| Montalva, Bastías y Rodriguez-Marek (2017). *BSSA* 107:901–911, DOI [10.1785/0120160221](https://doi.org/10.1785/0120160221) | Chile, adaptación del BC Hydro | Solo antearco |
| Parker et al. (2022). *Earthq. Spectra* 38:456–493, DOI [10.1177/87552930211034889](https://doi.org/10.1177/87552930211034889) | NGA-Sub, con ajustes regionales que incluyen **Sudamérica** | Moderno y regionalizado |
| Programa NGA-Sub: Bozorgnia et al. (2022). *Earthq. Spectra* 38:783–798, DOI [10.1177/87552930211056081](https://doi.org/10.1177/87552930211056081) | 214.020 registros de 1880 sismos de subducción. Los tres modelos globales tienen ajustes para Sudamérica. **La flatfile es pública** | Hay que revisar si incluye registros ecuatorianos (F0) |
| **Arteta et al. (2021).** *Ground-motion model for subduction earthquakes in northern South America.* *Earthq. Spectra* 37(4):2419–2452, DOI [10.1177/87552930211027585](https://doi.org/10.1177/87552930211027585) **[PUBLICADO, resumen leído]** | Regionaliza el modelo global AG2020 con **539 registros de 60 sismos de Colombia y Ecuador** (Mw ≥ 4,5, profundidad de 4–210 km, hasta 350 km). Usa datos del Servicio Geológico Colombiano y del **IG-EPN**. Tiene términos de antearco y trasarco y varianza parcialmente no ergódica | Parte de una observación fuerte: **los movimientos de subducción en el norte de Sudamérica son del orden de la mitad** que los de eventos similares en otras regiones. Como usa datos del IG-EPN, **no es independiente** de un conjunto de prueba ecuatoriano (ver Mak et al. 2017) |
| Arteta et al. (2023). *BSSA* 113:186–203, DOI [10.1785/0120220168](https://doi.org/10.1785/0120220168) | Modelo cortical "NoSAm" para el norte de Sudamérica | Para los sismos corticales de la sierra |
| Arango et al. (2012), BSSA, <https://core.ac.uk/download/249979888.pdf> **[PUBLICADO, resumen]** | Evalúa GMPE globales en Perú–Chile y Centroamérica | Antecedente metodológico |
| Charca, Gamarra y Parra (2019), IOS Press, <https://ebooks.iospress.nl/pdf/doi/10.3233/STAL190258> **[PUBLICADO, fragmento]** | Selección de GMPE para el Perú | Para interfase rinden mejor Youngs et al. y Zhao et al. El BC Hydro ajusta bien a más de 1 s, pero no sería aplicable al **norte del Perú**, la región vecina del Ecuador |
| Tesis doctoral de Bristol, base **SISMA**: <https://research-information.bris.ac.uk/en/studentTheses/a-regionalised-partially-non-ergodic-ground-motion-model-for-subd/> **[PUBLICADO, resumen]** | 38.841 registros de Perú, Chile, Colombia, Ecuador y Argentina | Los modelos globales **sobreestiman en el segmento norte de Nazca** (donde está el Ecuador) y subestiman en el sur de los Andes |
| Martinez-Jaramillo et al. (2026), *ESSD* 18:7403, DOI 10.5194/essd-18-7403-2026; datos en Zenodo, DOI 10.5281/zenodo.22031680 **[PUBLICADO, resumen]** | Flatfile abierta de sismos corticales de Colombia (7550 registros) | Ejemplo de cómo publicar una base de datos de este tipo |

**Software [PUBLICADO, documentación leída].** La librería `openquake.hazardlib` del GEM (código abierto) tiene implementadas, entre otras:
- `AbrahamsonEtAl2015SInter/SSlab` (BC Hydro);
- `AbrahamsonGulerce2020SInter/SSlab` (con región "SAM");
- `ArtetaEtAl2021Inter/Slab` y sus variantes con Vs30;
- `ArtetaEtAl2023` (cortical);
- `AtkinsonBoore2003SInter`;
- el módulo `montalva_2017`.

Documentación: <https://docs.openquake.org/oq-engine/3.25/manual/api-reference/openquake.hazardlib.gsim.html>. Las clases de Parker (2020/2022), Kuehn (2020) y Zhao (2006) no aparecieron en la parte de la página que alcancé a leer. Se confirmarán instalando la librería en F0.

### 2.4 Disponibilidad pública de los datos (exploración rápida)

- **[EXPLORACIÓN] El ShakeMap del USGS para Pedernales** (evento `us20005j32`) **no contiene estaciones de la RENAC**. Las tres versiones de su `stationlist.json` tienen una sola estación instrumental, TUM (Tumaco, Colombia, red CM). Para repetirlo: `https://earthquake.usgs.gov/fdsnws/event/1/query?eventid=us20005j32&format=geojson` → `products.shakemap[*].contents['download/stationlist.json']`. Consecuencia: **no se puede reemplazar a la RENAC con datos del USGS**.
- **IRIS/EarthScope**: el IG-EPN envía datos abiertos de **19 estaciones de banda ancha** de la RENSIG con el código de red **EC** (boletín IRIS, verano de 2016, <https://ds.iris.edu/ds/newsletter/vol18/no2/467/ecuador-rensig-data/>). El boletín no dice que los acelerógrafos de la RENAC estén incluidos. **Pendiente para F0:** consultar el servicio FDSN de IRIS para la red EC y ver si hay canales HN* (acelerómetro) para 2016. Si los hay, sería una fuente pública parcial.
- **Los registros de Pedernales de la RENAC** circulan en artículos y tesis ecuatorianas, con la cita "RENAC-IGEPN (2016)". No encontré un repositorio público descargable. **Lo más probable es que haya que pedirlos formalmente al IG-EPN** (sección 6.2).
- **Vs30:**
  - el servidor global de Vs30 por pendiente del USGS es público;
  - los Vs30 medidos de las estaciones de Quito y Guayaquil están en Laurendeau et al. (2017/2018, HAL <https://hal.archives-ouvertes.fr/hal-01737158>) y en Vera-Grunauer (2014);
  - el material suplementario de Beauval et al. (2017) muestra los Vs30 usados (por confirmar si los tabula).

### 2.5 Qué está hecho y qué queda abierto

| Pregunta | ¿Hecho? | Quién | Qué falta |
|---|---|---|---|
| ¿Cómo se atenuó Pedernales y qué GMPE de interfase lo describen? | **Parcial** | Beauval et al. 2017 | Fue cualitativo y con 3 eventos. Usó GMPE anteriores a NGA-Sub, Vs30 en buena parte arbitrario y espectros solo hasta 2 s |
| ¿Superaron los registros al espectro NEC? | **Parcial, no reproducible** | Aguiar 2017 y tesis | Pocas estaciones, sin código, suelo asumido y sin contexto probabilista |
| GMPE regional para Colombia + Ecuador | **Hecho (subducción y cortical)** | Arteta et al. 2021, 2023 | Ranking independiente con datos solo ecuatorianos y modelos NGA-Sub; separación Costa/Sierra |
| ¿Sobreestiman los modelos globales en el norte de Nazca? | **Indicio fuerte** | Arteta 2021; tesis SISMA | No está cuantificado para el diseño: ¿qué pasa con los Z y la forma del espectro de la NEC? |
| ¿Es correcta la forma del espectro NEC (η por región, Tc)? | **Abierto** | — | Nadie ha probado η = 1,80 (costa) frente a 2,48 (sierra) con registros ecuatorianos |
| ¿Son correctos Fa/Fd/Fs para el Ecuador? | **Abierto** | — | Hace falta medir términos de sitio empíricos frente al Vs30 medido |
| Modelo de peligro posterior a 2016 | **Hecho** | Beauval et al. 2018 | No está trasladado a la norma: el borrador NEC-24 no es oficial |
| ¿Implicaciones para el acero? | **Abierto** | — | Rangos de periodo T y demanda de ductilidad de naves y edificios de acero típicos |

---

## 3. Subproblemas candidatos

**Escala de probabilidad de lograrlo:** alta > 70 %; media 40–70 %; baja < 40 %. Es un juicio, no un cálculo **[SUPUESTO]**.

### S1. Secuencia de Pedernales frente a la NEC-15, estación por estación y con contexto probabilista

- **Pregunta:** en cada estación que grabó el sismo principal y las réplicas Mw ≥ 6, ¿en qué periodos el espectro registrado supera al espectro NEC del sitio, y por cuánto? ¿Es eso raro o esperable para un Mw 7,8 a esa distancia?
- **Aporte nuevo:**
  - todas las estaciones, no 4;
  - espectros recalculados con código abierto, en RotD50 (la media de todas las orientaciones; es el estándar NGA) y también en media geométrica, para comparar con Beauval;
  - tipo de suelo con su incertidumbre (medido, H/V o pendiente);
  - una medida probabilista: el **número de σ** a la que cae cada registro respecto de la mediana de las GMPE para ese escenario.

  Así se separa "la norma se quedó corta" de "fue un sismo fuerte, como era de esperar".
- **Datos:** acelerogramas de la RENAC de 3–10 eventos (≈ 70 estaciones cada uno), coordenadas, Vs30 y el texto de la NEC.
- **¿Alcanzan los datos públicos?** **No del todo.** Hacen falta los registros del IG-EPN (solicitud formal). La NEC, Vs30 y catálogo son públicos.
- **Probabilidad:** alta si el IG-EPN entrega los datos; baja si no.

### S2. Forma del espectro: ¿se sostiene η = 1,80 en la costa frente a 2,48 en la sierra?

- **Pregunta:** ¿la forma media de los espectros registrados, Sa(T)/PGA, apoya los valores de η y de Tc de la NEC por región? ¿Y el η único de 2,4 del borrador NEC-24?
- **Aporte nuevo:** nadie ha probado η con registros ecuatorianos (sección 2.5). Es directo para el diseño: η multiplica todo el techo del espectro.
- **Datos:** los mismos de S1, idealmente más eventos de 2009–2026 para tener sismos de sierra.
- **¿Alcanzan los datos públicos?** Igual que S1.
- **Probabilidad:** media-alta. Riesgo: con pocos eventos grandes de sierra, la forma de la sierra quedaría poco restringida.

### S3. Ranking de GMPE para el Ecuador con residuos descompuestos

- **Pregunta:** ¿qué GMPE predicen mejor los registros ecuatorianos? Candidatas:
  - BC Hydro 2016;
  - Zhao 2006;
  - Montalva 2017;
  - NGA-Sub: Parker 2022, AG2020-SAM y Kuehn 2020;
  - Arteta 2021 (con la advertencia de independencia);
  - Arteta 2023 para corticales.

  Se medirá con LLH, sesgo de δB, tendencias de δW y φ frente a la σ declarada, separando interfase, intraplaca y cortical, y antearco y trasarco.
- **Aporte nuevo:** ranking cuantitativo y reproducible para el Ecuador. Beauval 2017 lo anunció como siguiente paso. Separaría además lo que es "Ecuador" de lo que es "Colombia" dentro del factor 2 de Arteta.
- **Datos:** muchos eventos (decenas), 2009–2026; catálogo con mecanismo focal (GCMT) y geometría de la losa.
- **¿Alcanzan los datos públicos?** No. Hace falta la base de la RENAC. Si la NGA-Sub incluye registros ecuatorianos, se podría hacer una versión reducida.
- **Probabilidad:** media. Es el más grande y el que más depende de los datos.

### S4. Amplificación del suelo: Fa/Fd/Fs de la NEC frente a los términos de sitio medidos

- **Pregunta:** en las estaciones con Vs30 medido (Quito, Guayaquil y algunos sitios costeros), ¿el término de sitio empírico δS2S coincide con lo que implican Fa/Fd/Fs?
- **Aporte nuevo:** primera verificación empírica de los coeficientes de sitio de la NEC.
- **Datos:** varios registros por estación (la RENAC de Quito graba desde 2009) y Vs30 medidos (publicados).
- **Probabilidad:** media. Pocas estaciones con Vs30 medido fuera de Quito.

### S5. Traducción al acero: periodos y demanda de ductilidad

- **Pregunta:** en los rangos de periodo de las estructuras de acero típicas del Ecuador (naves con correas, galpones y edificios bajos de pórticos), ¿cuánto excedieron los registros al espectro reducido por R? ¿Qué demanda de ductilidad implica eso?
- **Aporte nuevo:** puente explícito entre sismología y auditoría de materiales. Usa solo datos públicos y el texto de la norma. **Nunca los informes privados de Luis.**
- **Datos:** resultado de S1, más los periodos aproximados de la propia NEC (fórmula Ta = Ct·hn^α).
- **Probabilidad:** alta, una vez hecho S1. Es una capa de interpretación, no un problema aparte.

---

## 4. Recomendación: qué atacar primero

**Empezar por S1 + S2 sobre la secuencia de Pedernales, con S5 como capa de interpretación.**

Razones:
1. **Es verificable y reproducible.** Todo se reduce a calcular espectros desde acelerogramas con código abierto. Se puede comprobar contra programas independientes (por ejemplo, el cálculo de espectros de la librería `eqsig` u otro, y un oscilador de referencia con solución analítica).
2. **El volumen de datos es manejable.** ~200 registros de 3 eventos para empezar, en vez de miles.
3. **Responde la pregunta que más interesa al diseño y a la auditoría**, y corrige el defecto común de los estudios previos: compararon sin contexto probabilista.
4. **S2 casi no cuesta nada extra**: usa los mismos espectros.
5. **S3 (ranking de GMPE) queda para la fase 2**, si el IG-EPN entrega la base completa 2009–2026. Si solo entrega Pedernales, S3 se hace en versión reducida y se dice así.

**Pregunta central para el paper [HIPÓTESIS, a contrastar, no a confirmar]:**
- H1: en la secuencia de Pedernales, la fracción de estaciones cuyo espectro supera al de diseño NEC-15 en el rango de 0,1–1 s es mayor en la costa que en la sierra, aun corrigiendo por la distancia.
- H2: la forma espectral media registrada en la costa no es compatible con η = 1,80.

Ambas pueden salir falsas, y eso también sería un resultado publicable.

---

## 5. Hoja de ruta por fases

Supuestos de tiempo **[SUPUESTO]**:
- las horas de sesión son horas de trabajo de Claude;
- el cómputo es en máquinas-hora de GitHub Actions, con un **tope de 4 máquinas a la vez** mientras corra la complementariedad hidrológica y nunca más de 16 en total;
- Oracle solo con recursos Always Free.

El cálculo de espectros es liviano: ~0,1 s por registro y por periodo en Python vectorizado. El costo grande está en el bootstrap de los residuos.

| Fase | Qué se hace | Criterio de "terminado" | Sesión de Claude | Cómputo |
|---|---|---|---|---|
| **F0. Datos y norma** | (a) Transcribir la NEC-15 a código (`src/nec.py`: Z, Fa, Fd, Fs, η, Tc, TL, r), con pruebas que reproduzcan 3 espectros publicados en tesis o en la norma. (b) Leer el anexo 10.1 de la NEC (qué GMPE usó). (c) Catálogo de eventos: IG-EPN, USGS ComCat, ISC y GCMT. (d) Inventario de estaciones RENAC con coordenadas y Vs30 (medido, H/V y pendiente del USGS) en tres columnas separadas. (e) Consultar en IRIS FDSN si hay canales HN de la red EC. (f) Revisar si la flatfile NGA-Sub incluye registros del Ecuador. (g) Enviar la solicitud al IG-EPN (la gestiona Luis) | `validacion/v01_nec.py` pasa. Tabla de estaciones con fuente por cada Vs30. Respuesta (o acuse) del IG-EPN | 4–6 h | < 0,5 máq-h |
| **F1. Procesamiento de acelerogramas** | Lectura de los formatos entregados (miniSEED, SAC o ASCII) con ObsPy. Corrección instrumental si los datos vienen crudos. Corrección de línea base y filtrado pasa-banda con frecuencias de corte elegidas por la relación señal/ruido. Espectros al 5 % por integración exacta (Nigam–Jennings), en RotD50 y media geométrica, de 0,01 a 4 s (o hasta donde lo permita el filtro). Control de calidad: registros saturados, recortados, con espigas o mal orientados | Validación: (i) oscilador con solución analítica (seno → amplitud conocida); (ii) un registro procesado por otro programa coincide en ±2 %; (iii) PGA coincide con la publicada en Beauval 2017 (Fig. 2) para las estaciones de ejemplo. Lista de registros descartados con su motivo | 6–8 h | 1–3 máq-h (3 eventos); 5–10 si llega la base completa |
| **F2. Pre-registro** | Fijar en el diario, **antes de ver los resultados**: periodos (0,1; 0,2; 0,3; 0,5; 0,75; 1; 1,5; 2; 3 s), métrica de superación, regla de clasificación de suelo, región de cada estación, lista cerrada de GMPE y sus versiones, métricas (LLH, sesgo de δB, tendencias de δW), umbrales de "acierto" y corrección por comparaciones múltiples | Commit con hash anotado antes de correr F3 | 1–2 h | 0 |
| **F3. S1: registros frente a NEC** | Espectro NEC de cada sitio (Z y región por coordenadas, suelo por Vs30), razón observada/diseño por periodo, número de σ respecto de la mediana de las GMPE del escenario. Análisis de sensibilidad al Vs30 (medido, H/V o pendiente) | Tabla y figuras reproducibles con `make` o un script. Sensibilidad documentada | 4–6 h | < 1 máq-h |
| **F4. S2 y residuos** | Forma espectral media por región con intervalos por bootstrap. Residuos δB, δW y δS2S con modelo de efectos mixtos para las GMPE pre-registradas (OpenQuake hazardlib) | Resultados con intervalos y pruebas de sesgo. Comparación con los τ y φ publicados | 6–10 h | 2–6 máq-h (bootstrap en hasta 4 máquinas) |
| **F5. S5: traducción al acero** | Rangos de periodo con la fórmula de la NEC para tipologías de acero. Excedencias en esos rangos. Demanda de ductilidad implícita frente a R | Sección del paper y figura, sin ningún dato privado | 3–4 h | 0 |
| **F6. Revisión interna y guía para Gemini Hydrogen** | `REVIEW.md` (revisión adversarial propia), `GUIA-AUDITORIA.md` con instrucciones de reproducción y pruebas de sabotaje (alterar un dato y ver que el resultado cambie), `reproducir.sh` | `reproducir.sh` corre desde cero y da TODO OK | 3–4 h | 1–2 máq-h |
| **F7. Paper ES/EN** | LaTeX bilingüe. Autor único: Luis. Contribuciones de Claude y Gemini Hydrogen en su sección | PDF compilado. Lo audita Gemini Hydrogen; Zenodo lo sube otra sesión | 6–8 h | 0 |
| **Total** | | | **≈ 33–48 h** | **≈ 5–15 máq-h** (hasta ~25 si llega la base 2009–2026) |

**Ruta crítica:** la respuesta del IG-EPN. F0 (a–f) y F2 se pueden hacer sin ella. F1, F3 y F4 dependen de los registros.

---

## 6. Recursos

### 6.1 Datos

| Dato | Fuente | Formato | ¿Público? |
|---|---|---|---|
| Texto de la NEC-SE-DS 2015 | MIDUVI. Copia leída en el enlace de Berkeley (sección 1.4); sitio oficial listado por el IISEE: <https://www.habitatyvivienda.gob.ec/documentos-normativos-nec-norma-ecuatoriana-de-la-construccion/> | PDF | Sí |
| Borrador NEC-SE-DS 2024 | MIDUVI | PDF | **No encontrado.** Luis podría conseguirlo por el MIDUVI o la Cámara de la Construcción |
| Acelerogramas RENAC | IG-EPN | miniSEED, SAC o ASCII | **Solicitud formal** (6.2) |
| Canales HN de la red EC (si existen) | IRIS/EarthScope FDSN | miniSEED | Por verificar (F0-e) |
| Catálogo | IG-EPN, USGS ComCat, ISC | CSV/QuakeML | Sí |
| Mecanismos focales | GCMT | NDK | Sí |
| Modelo de ruptura de Pedernales | USGS (producto `finite-fault` del evento) y Nocquet et al. | Texto | Sí |
| Vs30 por pendiente | USGS global Vs30 | GeoTIFF | Sí |
| Vs30 medidos | Laurendeau et al. (Quito), Vera-Grunauer 2014 (Guayaquil), suplemento de Beauval 2017 | Artículos | Sí (transcribir con cita) |
| Flatfile NGA-Sub | UCLA/PEER, <https://www.risksciences.ucla.edu/nhr3/nga-sub-database-tables-r211022> | CSV/SQL | Sí |

### 6.2 Qué pedirle al IG-EPN (lo gestiona Luis)

El borrador de la carta está en `problems/seismic-design-spectra-ecuador/SOLICITUD-IGEPN.md`. En resumen:

- **A quién:** al Director del Instituto Geofísico de la EPN. En los informes de rendición de cuentas de 2024–2025 figura el PhD. Mario Ruiz Romero; confirmar quién lo ocupa hoy.
- **Correo institucional:** geofisico@igepn.edu.ec.
- **Dirección:** Av. Ladrón de Guevara E11-253, Facultad de Ingeniería Civil y Ambiental, 6.º piso, Quito.
- **Copia sugerida:** al área de la RENAC o de sismología.
- **Qué pedir:**
  1. Acelerogramas de 3 componentes de la RENAC (y de la red del OCP, si la administra el IG) del **16-abr-2016, 23:58 UTC, Mw 7,8** y de las réplicas con Mw ≥ 6,0 de 2016. Las dos del 18-may-2016 (07:57 y 16:46 UTC) son prioritarias.
  2. **Ideal:** todos los eventos con Mw ≥ 5,0 registrados por la RENAC entre 2009 y 2026, para los subproblemas S3 y S4.
  3. Formato preferido: miniSEED o SAC con respuesta instrumental (StationXML o RESP). Si solo hay datos corregidos, indicar qué corrección y qué filtros se aplicaron.
  4. Metadatos por estación: código, coordenadas, altitud, tipo de sensor y registrador, ganancia o sensibilidad, frecuencia de muestreo, orientación, fechas de operación y la información de sitio que tengan (Vs30 medido, f0 por H/V, clase NEC).
  5. Condiciones de uso: permiso para publicar en un repositorio abierto **los productos derivados** (espectros, PGA y residuos) y el código, con cita al IG-EPN. Los acelerogramas crudos no se redistribuyen si el IG lo prefiere.
- **Qué ofrecer a cambio:** el código abierto de procesamiento, los resultados antes de publicar y la cita y el agradecimiento en el paper.

### 6.3 Herramientas

- Python 3.
- **ObsPy:** lectura de formatos, respuesta instrumental, filtros.
- **NumPy/SciPy:** espectros por el método exacto de Nigam–Jennings, implementado y validado aquí.
- **openquake.hazardlib:** las GMPE.
- **pandas.**
- **statsmodels** o un ajuste propio de efectos mixtos para δB/δW.
- **matplotlib.**
- **pyproj/rasterio:** Vs30 del raster del USGS.
- Pruebas automáticas con pytest.
- Todo con versiones fijadas en `requirements.txt`.

### 6.4 Cómputo

- **GitHub Actions** en el repo, con un workflow nuevo `sismica-nec.yml`, con `max-parallel: 4`.
- **Oracle Always Free** solo si hace falta; no se prevé.
- **Nada en la laptop de Luis.**

### 6.5 Qué necesito de Luis

1. Gestionar la solicitud al IG-EPN.
2. Si puede, conseguir el PDF del borrador NEC-SE-DS 2024.
3. Aprobar el pre-registro de F2 antes de que corra F3.
4. Recordatorio: ningún dato de sus informes de auditoría entra al proyecto.

---

## 7. Riesgos y plan alternativo

| Riesgo | Qué pasaría | Plan alternativo |
|---|---|---|
| **El IG-EPN no entrega los datos o tarda meses** | No hay S1 ni S3 completos | (a) Buscar canales HN de la red EC en IRIS. (b) Revisar si la flatfile NGA-Sub tiene registros del Ecuador. (c) **Plan C:** hacer S2 y la parte probabilista con lo publicado (PGA y espectros de las figuras de Beauval 2017, digitalizados con su incertidumbre), declarado como reducido. (d) Pivotar a un enfoque de peligro: comparar los Z de la NEC con las aceleraciones de 475 años del modelo de Beauval 2018 |
| Metadatos de sitio incompletos | El tipo de suelo NEC de cada estación es incierto | Llevar siempre tres Vs30 (medido, H/V y pendiente) y reportar el resultado con los tres. Si una conclusión cambia según el Vs30, no se afirma |
| Vs30 estimado en vez de medido | Sesgo en Fa/Fd/Fs y en las GMPE | S4 solo con estaciones de Vs30 medido. Sensibilidad explícita en S1 |
| Registros saturados, recortados o mal orientados | Espectros falsos | Control de calidad automático (recorte = valores repetidos en el máximo; espigas). RotD50 no depende de la orientación |
| Registros ya corregidos con filtros desconocidos | Periodos largos poco confiables | Limitar el periodo útil al que permita el filtro declarado. Si no se declara, quedarse en T ≤ 2 s, como Beauval 2017 |
| Pocos eventos grandes de sierra | S2 débil en la sierra | Reportar la sierra con intervalos anchos. No forzar la conclusión |
| Elegir el resultado a posteriori | Sesgo de publicación | Pre-registro en F2 y corrección por comparaciones múltiples |
| Falta de independencia (Arteta 2021 usó datos del IG-EPN) | Ranking sesgado a su favor | Reportarlo aparte y con advertencia (Mak et al. 2017) |
| Confundir "superó el espectro" con "la norma está mal" | Conclusión errónea | El contexto probabilista (σ respecto del escenario) es parte obligatoria de S1 |
| Borrador NEC-24 no disponible | No se compara con la versión futura | Usar las fórmulas reportadas por las tesis (2,4·Z·Fa; Tc = 0,45·Fs·Fd/Fa), marcadas como [PUBLICADO en tesis, no en norma oficial] |

---

## 8. Estado al cierre de esta sesión

- **Hecho:** disección, revisión de literatura, 5 subproblemas, recomendación, hoja de ruta, recursos y riesgos.
- **Archivos nuevos:**
  - este diario;
  - `problems/seismic-design-spectra-ecuador/README.md`;
  - `problems/seismic-design-spectra-ecuador/SOLICITUD-IGEPN.md`.
- **Sin cálculo**, sin máquinas de Actions y sin Oracle.
- **Siguiente paso:** cuando Luis apruebe, ejecutar F0 (a–f). Luis envía la solicitud al IG-EPN.

---

## 9. Sesión 1, continuación (20:27–00:30, tope de 4 h): todas las fases solo con datos públicos

**Cambio de plan pedido por Luis (20:27):**
- No se envía ningún correo ni se le pide nada a nadie. La carta al IG-EPN queda archivada sin usar.
- Se hacen todas las fases con lo que es **público y descargable**.

### 9.1 Hallazgos de datos [EXPLORACIÓN, con script]

- **Hay acelerogramas públicos en IRIS/EarthScope** (FDSN): 9 estaciones con canales de acelerómetro en la región. Son EC.ARNL, EC.BOSC, EC.COHC, EC.MCRA, EC.SALI, EC.ZUMB (red del IG-EPN), IU.OTAV (Otavalo), CM.TUM y CM.FLO2 (Colombia).
- `scripts/f0_descarga_iris.py` busca los 133 sismos M ≥ 5 del USGS (2012–2026) a menos de 450 km. Hizo **703 consultas y obtuvo 145 registros de 3 componentes**.
- El sismo de Pedernales lo grabaron en IRIS **ARNL, BOSC, ZUMB y OTAV**, todas a más de 150 km. Las estaciones cercanas (APED, AMNT, etc.) no son públicas.
- **NEC oficial:** el Ministerio de Infraestructura y Transporte (MIT) volvió a publicar en marzo de 2026 la NEC-SE-DS **con el mismo contenido de 2015**. Por tanto, la norma vigente sigue siendo la de 2015.
- El anexo 10.1 confirma las **GMPE que usó el mapa de la NEC**:
  - subducción: Youngs et al. 1997; Atkinson y Boore 2003; Kanno et al. 2006; McVerry et al. 2006; Lin y Lee 2008; Zhao et al. 2006;
  - corticales: Boore y Atkinson 2008; Akkar y Bommer 2010; Kanno 2006; Bindi 2009.
- El mismo anexo reconoce que el peligro real de 475 años en la zona VI **es mayor que 0,50 g** y que se saturó a ese valor "por razones de tipo económico". El anexo 10.1.2 dice que η salió de normalizar los espectros de peligro uniforme en roca.
- **Borrador NEC-24:** no hay texto público. La tesis UPS-GT007485 reporta 1,050 g de techo para Guayaquil en suelo D. Con 2,4·Z·Fa y los Fa de 2015 saldría 1,152 g. Esto **implica que el borrador también cambia Z o Fa**. **Decisión:** el borrador queda fuera del análisis principal, porque no se puede reconstruir sin su texto.
- **Vs30:** el servidor del USGS niega la descarga del raster global (403). Los ShakeMap traen valores por defecto (760) para casi todas las estaciones EC. **Decisión:** calcular el Vs30 por pendiente con el método de Wald y Allen (2007), con los rangos de la Tabla 2 del USGS OFR 2007-1357 para regiones tectónicamente activas (DOI 10.3133/ofr20071357). La topografía viene de los mosaicos públicos Terrarium de AWS (zoom 7, ~1,2 km por píxel, cercano a los 30″ del método).

### 9.2 PRE-REGISTRO (congelado en el commit siguiente, antes de procesar ningún registro)

**Registros:**
- Canales HN?, HL? y EN? de IRIS.
- Sismos USGS M ≥ 5, 2012–2026, distancia epicentral ≤ 450 km.
- Se descarta un registro si:
  - le falta una componente horizontal;
  - está **recortado**: |cuentas| ≥ 0,95·2²³ en alguna componente;
  - o no tiene ruido previo suficiente: menos de 15 s antes de la P.

**Procesamiento:**
1. Quitar la sensibilidad (StationXML), restar la media y quitar la tendencia lineal.
2. Aplicar una ventana coseno del 5 %.
3. Filtrar con un Butterworth acausal de 4 polos:
   - pasa-alto: 0,10 Hz si M ≥ 6,5; 0,20 Hz si 5,5 ≤ M < 6,5; 0,30 Hz si M < 5,5;
   - pasa-bajo: 25 Hz.
4. Periodo útil: T ≤ 1/(1,25·f_pa).
5. Relación señal/ruido: espectros de Fourier suavizados (Konno–Ohmachi, b = 40) de la ventana de señal (desde la P) y de la de ruido (antes de la P, misma duración o la disponible). Se enmascaran los periodos donde la relación sea menor que 3 en f = 1/T en cualquiera de las dos componentes. La PGA se acepta si la relación es ≥ 3 en algún punto entre 1 y 20 Hz.

**Medidas de intensidad:**
- PGA en RotD50.
- PSA RotD50 al 5 % en T = {0,05; 0,1; 0,2; 0,3; 0,5; 0,75; 1; 1,5; 2; 3} s.

**Sitio:**
- Vs30 por pendiente (Wald y Allen 2007, regiones activas), con el centro de cada rango: 165, 210, 270, 330, 425, 555, 690 y 760 m/s (el último para > 760).
- Clase NEC por Tabla 2.
- **Sensibilidad obligatoria:** repetir S1 con suelo C y con suelo D en todas las estaciones.

**Z y η:** la población de la Tabla 19 de la NEC más cercana a cada estación, con la región según su provincia (ver `src/nec.py`). Las estaciones colombianas no se comparan con la NEC.

**Tipo de sismo [regla simple, fijada ahora]:**
- profundidad > 50 km → **intraplaca**;
- profundidad ≤ 50 km y longitud < −79,2 → **interfase**;
- en otro caso → **cortical**.

**Geometría y distancias:** plano finito centrado en el hipocentro, con dimensiones de las relaciones de escala de OpenQuake:
- interfase: Strasser 2010, buzamiento 20°;
- intraplaca: Strasser 2010, buzamiento 45°;
- cortical: Wells y Coppersmith 1994, buzamiento 60°.

El rumbo es 20° (paralelo a la fosa). Se usan Rrup, Rjb y Rx de ese plano.

**Trasarco:** la estación está al este del frente volcánico, definido aquí como longitud > −78,7 y latitud > −2,5. Con esta regla, OTAV es de trasarco y las demás estaciones EC son de antearco.

**GMPE (lista cerrada; clases de openquake.hazardlib 3.26):**
- *Las de la era NEC* (las que cita su anexo, si existen en OpenQuake): Youngs 1997, Atkinson y Boore 2003, Zhao 2006, Kanno 2006, McVerry 2006, Lin y Lee 2008; en corticales, Boore y Atkinson 2008, Akkar y Bommer 2010.
- *Las modernas:* BC Hydro (Abrahamson 2015/2016), Montalva 2017, Parker 2020 (región Sudamérica), Kuehn 2020 (SAM), Abrahamson y Gülerce 2020 (SAM), Arteta 2021 (interfase e intraplaca, con Vs30); en corticales, Boore 2014, Chiou y Youngs 2014, Abrahamson 2014 y Arteta 2023.
- Se usa cada GMPE solo con su tipo de sismo.

**Métricas:**

| Subproblema | Métrica |
|---|---|
| **S1** | R(T) = Sa_obs/Sa_NEC15; fracción de registros con R > 1 por periodo; máximo de R. Además ε_ens(T) = [ln obs − ⟨ln μ_g⟩] / ⟨σ_g⟩ sobre las GMPE modernas del tipo |
| **S2** | ρ = Sa(0,1 s)/PGA observado frente a η de la NEC (la NEC define η como Sa(T = 0,1 s)/PGA). Mediana por región de la estación, con intervalo de confianza del 95 % por bootstrap de eventos. Se compara además con el ρ que predicen las GMPE modernas para los mismos registros. **Advertencia fijada de antemano:** el η de la NEC sale del espectro de peligro uniforme, no de sismos individuales; un desacuerdo indica una pregunta, no un error demostrado |
| **S3** | Residuos totales; descomposición δB/δW por efectos aleatorios (máxima verosimilitud iterativa); sesgo = media de δB con intervalo por bootstrap de eventos; **LLH** de Scherbaum et al. 2009 sobre los periodos disponibles. Ranking por LLH medio. "Sin sesgo" si, tras la corrección de Holm sobre los 11 periodos, ningún sesgo es significativo (α = 0,05) |
| **S5** | Ta = Ct·hn^α para acero (hn = 3–30 m). En esa banda, demanda Sa_obs/(Sa_NEC/R) con R = 8 (pórticos especiales de acero) y R = 2,5 (acero conformado en frío): si es mayor que R, el registro superó el espectro elástico; si es mayor que 1, se requirió ductilidad |

**Qué NO se va a afirmar:**
- nada sobre el campo cercano de Pedernales, porque no hay registros públicos a menos de 150 km;
- nada sobre los Fa/Fd/Fs (S4), porque no hay Vs30 medidos públicos para estas estaciones.

### 9.3 Desviación del pre-registro (decidida antes de calcular S1/S3) y su motivo

Al procesar F1 apareció algo raro: en Pedernales, EC.ARNL (a 435 km) daba una PGA de 0,037 g, mayor que IU.OTAV (a 164 km). Revisé los metadatos y el factor de escala del acelerógrafo de ARNL resultó ser 213.909 cuentas/(m/s²), frente a 855.637 en las demás estaciones con el mismo sensor (Güralp CMG-5T).

Para comprobarlo, comparé cada acelerógrafo con el **sismómetro de banda ancha de la misma estación**, que es un sensor independiente. Ambos se pasan a aceleración, se filtran en la misma banda (0,5–5 Hz) y se escalan solo con su sensibilidad. Medianas por estación de la razón HN/HH:

| Estación | N | E |
|---|---|---|
| EC.ARNL | 2,07 | 1,99 |
| EC.BOSC | 0,33 | 0,48 |
| EC.COHC | 0,48 | 0,52 |
| EC.SALI | 0,50 | 0,22 |
| EC.ZUMB | 0,30 | 0,31 |
| IU.OTAV | 1,08 | 1,06 |
| CM.TUM | 1,01 | 0,98 |

**Conclusión:** en la red EC, al menos uno de los dos sensores tiene la ganancia mal declarada en IRIS, y no hay forma de saber cuál. En cambio, la estación IU (red global del USGS) y la colombiana CM son coherentes.

**Regla añadida (F1b, `scripts/f1b_control_sensores.py`):** un registro es "absoluto verificable" solo si la razón HN/HH está entre 0,8 y 1,25 en las dos componentes. Resultado: **48 registros verificables** (46 de IU.OTAV y 2 de CM.TUM), de 47 sismos, con Mw de 5,0 a 6,2 y distancias de 32 a 434 km.

El registro de Pedernales en OTAV **no pasa**: el acelerógrafo da 0,007 g y el sismómetro principal (BH 00) 0,017 g. Por tanto, **ningún registro público verificable tiene Mw > 6,2**.

Consecuencia para cada subproblema:
- **S1, S3 y S5** (amplitud absoluta) usan solo los registros verificables.
- **S2** (forma espectral) usa todas las estaciones, porque la razón Sa/PGA se calcula por componente y la ganancia del canal se cancela.

Una corrección menor de parámetros: Parker 2020 en OpenQuake exige `saturation_region`. Se usó "SA_N" (norte de Sudamérica), la que corresponde al Ecuador. Esto no cambia la lista cerrada de GMPE.

**Faltó del pre-registro:**
- Kanno 2006 no existe en OpenQuake 3.26 con ese nombre, así que no se evaluó.
- Bindi 2009 no se incluyó.

### 9.4 Resultados (cada número sale de `results/f3_resumen.json`, `f3_s3_ranking.csv` y `f3_s3_residuos.csv`)

**S1: registros frente a la NEC-15.**
- En los 382 pares registro–periodo verificables, la razón Sa_obs/Sa_NEC máxima es **0,0064**. Ningún registro supera el espectro de diseño, ni con suelo C, ni con D, ni con el de pendiente.
- Era esperable: son sismos moderados (M ≤ 6,2) y lejanos. **Estos datos no sirven para probar la NEC donde importa** (campo cercano de sismos grandes).
- Entre los registros **no verificables**, el máximo es EC.ARNL en Balao 2023 (Mw 6,8, 88 km): Sa(0,3 s) = 0,97 g frente a 0,864 g de diseño (R = 1,12). Pero el acelerógrafo de ARNL mide unas 2 veces más que su sismómetro. Si el correcto es el sismómetro, sería ~0,5 g (R ≈ 0,56). **Queda sin resolver.**

**S3: GMPE** (residuos ln(obs/pred), sesgo medio sobre las 11 medidas de intensidad; "Holm" es el número de periodos con sesgo significativo de 11):

| Tipo | Mejor por LLH | Sesgo | Holm | Las de la era NEC |
|---|---|---|---|---|
| Interfase (27 registros) | BC Hydro 2015/16 (LLH 1,83) | −0,39 | 3/11, solo en PGA–0,1 s | Youngs 1997 −1,77; Zhao 2006 −1,65; McVerry −1,66; Lin y Lee −1,49 (**sobreestiman 4–6 veces**); AB2003 +0,99 (subestima ~2,7 veces) |
| Intraplaca (16) | Montalva 2017 (2,73) | −0,50 | 3/11 | Youngs −2,61; Zhao −2,15; Lin y Lee −2,41; McVerry −2,87; AB2003 −0,46 |
| Cortical (5 registros, 4 sismos: muy pocos) | Chiou y Youngs 2014 (5,26) | −1,70 | 10/11 | Akkar y Bommer 2010 −2,25; Boore y Atkinson 2008 −2,59 |

- **Arteta 2021 (interfase)** tiene un sesgo medio pequeño (−0,27), pero por **compensación**: −1,7 a −2,0 en periodos cortos y +1,5 a +2,1 en T ≥ 1,5 s. Su sesgo es significativo en los 11 periodos.
- **La dirección general** (los modelos globales y de la era NEC sobreestiman) coincide con dos fuentes:
  - la observación de Arteta et al. 2021: movimientos de subducción del orden de la mitad en el norte de Sudamérica;
  - la tesis SISMA: los modelos globales sobreestiman en el norte de Nazca.
- **No se puede separar del efecto de sitio de OTAV** (estación de trasarco a 3.533 m). Con una sola estación, el término de sitio δS2S y el sesgo regional se confunden.

**S2: forma espectral.** ρ = Sa(0,1 s)/PGA observado (mediana, IC95 por bootstrap de eventos):

| Región | Estaciones | n registros | ρ mediana (IC95) | η de la NEC |
|---|---|---|---|---|
| Costa | ARNL, SALI | 31 | 1,33 (1,15–1,44) | 1,80 |
| Sierra | OTAV, COHC | 61 | 1,20 (1,14–1,28) | 2,48 |
| Oriente | BOSC, ZUMB | 6 | 1,96 (1,46–2,89) | 2,60 |

Las GMPE modernas predicen un ρ mediano de 1,55 para los registros verificables.

**Lectura** (según la advertencia pre-registrada): el η de la NEC sale de espectros de peligro uniforme. Los sismos moderados y lejanos tienen ρ menor. Los datos **no** muestran que la costa tenga una forma espectral más pronunciada que la sierra: costa 1,33 frente a sierra 1,20, con intervalos casi contiguos. Sin embargo, la NEC le asigna a la costa el η más bajo del país. **No es una prueba contra η**, pero tampoco hay en estos datos nada que justifique la diferencia de 1,80 frente a 2,48 entre costa y sierra.

**S5: acero.** En la banda de periodos de edificios de acero de 3–30 m (Ta = 0,17–1,09 s), la demanda máxima Sa_obs/(Sa_NEC/R) es 0,051 con R = 8 y 0,016 con R = 2,5. Ningún registro verificable exigió ductilidad. Igual que en S1, es esperable con estos datos.

### 9.5 Qué queda abierto y por qué

1. **El campo cercano de Pedernales** (APED, AMNT, ACHN y otras) sigue sin datos públicos. Sin esos registros no se puede responder si la NEC se quedó corta en la costa.
2. **Los metadatos de la red EC en IRIS tienen errores de ganancia** de factor 0,2–6. Es un hallazgo útil en sí mismo para quien use esos datos, pero un error de metadatos así lo debe corregir el operador.
3. Con datos públicos no hay Vs30 medidos de estas estaciones, así que S4 (Fa/Fd/Fs) no se puede hacer.

### 9.6 Verificación y cierre (21:12)

- `./reproducir.sh` desde cero: **TODO OK (9 de 9)**. Todos los archivos de resultados salen idénticos a la primera corrida, salvo diferencias de redondeo de 10⁻¹⁵.
- **Sabotajes que el sistema detecta:**
  - si se quita la interpolación de los espectros, falla v02b;
  - si se cambia Fa del suelo D en la zona V, falla v01.
- **Paper en español e inglés** (`paper/`, 7 páginas cada uno), fechado el 12 de diciembre de 2026. Autor único Luis; Claude y Gemini Hydrogen en la sección de Contribuciones.
- **Archivos para la auditoría:** `REVIEW.md` (revisión adversarial propia) y `GUIA-AUDITORIA.md`. El prompt para Gemini Hydrogen está en el Project (`claude/prompt-gemini-auditoria-sismica.md`).
- **Cómputo:** todo en la sesión, sin GitHub Actions ni Oracle. La descarga más todo el procesamiento tarda ~15 min.
- **Pendiente:**
  - la auditoría de Gemini Hydrogen;
  - después, la publicación, que hará otra sesión.

### 9.7 Revisión de la página de la NEC en el MIT (23:30), pedida por Luis

- **Página revisada:** <https://www.mit.gob.ec/norma-ecuatoriana-de-la-construccion/>.
- **Qué publica:** los 25 capítulos y guías vigentes, subidos en marzo de 2026. La NEC-SE-DS es la edición de 2015, que es la que ya usamos.
- **Sobre el borrador:** el único documento de consulta pública de la página (informe MIT-SHDU-DHEP-2026-051-INF, del 17-sep-2026) trata **solo de Eficiencia Energética (NEC-HS-EE)**. **No hay texto público del borrador NEC-SE-DS 2024.**
- **Capítulos relacionados que sí están y podrían servir en S5:**
  - NEC-SE-AC (Estructuras de Acero);
  - la Guía práctica para el diseño de estructuras de acero;
  - NEC-SE-GC (Geotecnia);
  - NEC-SE-RE (Riesgo sísmico).
- **Reconstrucción parcial del borrador** [PUBLICADO en tesis]: la tesis UPS TTS2229 (Quito, 2025, <https://dspace.ups.edu.ec/bitstream/123456789/30735/1/TTS2229.pdf>) trae los parámetros del borrador **para un sitio en Quito**:
  - Z = 0,47 (frente a 0,40 en la NEC-15);
  - η = 2,40 único;
  - suelo C: Fa 1,23, Fd 1,08, Fs 1,17;
  - suelo D: Fa 1,25, Fd 1,15, Fs 1,32;
  - suelo E: Fa 1,10, Fd 1,52, Fs 1,94.

  **Comprobación:** con Tc = 0,45·Fs·Fd/Fa y TL = 2,4·Fd se reproducen los números de la tesis. Para el suelo C: Tc = 0,462, TL = 2,592 y Sa(0,649 s) = 2,4·0,47·1,23·(0,462/0,649) = 0,988 g.

  Conclusión: el borrador usa un **Z propio de cada sitio** (no por zonas) y tablas Fa/Fd/Fs nuevas. **Sin el texto completo no se puede calcular para nuestras estaciones** (Otavalo, Arenillas, etc.).
- **Lo que de verdad falta** para cerrar la pregunta central no es la norma, sino los **registros de campo cercano** de la RENAC y **metadatos correctos** de la red EC.

### 9.8 Auditoría de Gemini Hydrogen, parte recibida (2026-12-13, 19:00)

- **Lo que llegó:** un archivo cortado en el punto 11 de la tabla de afirmaciones; falta el resto y el resumen.
- **Cómo auditó:** Gemini no pudo correr `reproducir.sh`, porque le faltaba disco para instalar ObsPy y OpenQuake. Sí corrió `v01_v02_pruebas.py` (TODO OK) y verificó los números contra los archivos de resultados.
- **Puntos 1–3 y 5–11:** correctos.
- **Punto 4, calificado "incorrecto":** el código omitía la rama ascendente T ≤ T0. **Respuesta:**
  - la NEC (sección 3.3.1) la limita "únicamente para evaluar la respuesta de los modos de vibración diferentes al modo fundamental", así que omitirla para comparar con registros es defendible;
  - pero tenía que decirse y medirse. Se añadió la opción `rama_t0` en `src/nec.py` y el script `scripts/f3b_sensibilidad_t0.py`;
  - **resultado:** el espectro de diseño baja hasta un 36 % en 0,05 y 0,1 s (76 de 382 pares verificables afectados), pero el máximo de R (0,0064 en verificables; 1,12 en no verificables) y la fracción de superaciones no cambian;
  - se añadió al paper (ES/EN), a `REVIEW.md` (fila 11) y como comprobación en `reproducir.sh`.
- **Pendiente:** el resto del informe.

### 9.9 Auditoría completa de Gemini Hydrogen (2026-12-13, 19:04) y respuesta

- **Informe completo:** `AUDITORIA-GEMINI.pdf`. De 20 afirmaciones, 17 son correctas, 2 dudosas y 1 incorrecta. Los 11 DOI están verificados. El sistema detectó los 3 sabotajes.
- **Respuesta punto por punto:** `RESPUESTA-AUDITORIA.md`. Cambios hechos:
  1. **Rama T0** (punto 4): opción `rama_t0`, prueba nueva en `v01` y sensibilidad `f3b` (sección 9.8). No cambia ninguna conclusión.
  2. **Ranking cortical** (punto 15): se marca como no concluyente en la tabla del paper, por tener 5 registros de 4 sismos.
  3. **"4 a 18 veces"** (punto 16): el paper aclara que describe la estación OTAV, no un ajuste regional; lo que se sostiene es la dirección.
  4. **F1b** pide la misma banda que F1 y reintenta ante errores 502/503/504. Al volver a correrlo, el resultado es idéntico.
- **Parámetros fijados al escribir el código, que no estaban en el pre-registro** (ninguno se eligió después de ver resultados):
  - mínimo de 3 registros por GMPE y periodo (`ok.sum() < 3` → se omite);
  - `ztor = max(0, prof − 30)` km en subducción y 0 en corticales;
  - `rvolc = 0`;
  - llegada P estimada como t0 + Rhypo/7 km/s;
  - `z1pt0 = z2pt5 = −999`, que en OpenQuake significa "estimar desde Vs30".
- **Tolerancia de F1b de 0,7–1,4** (calculada por el auditor): 51 registros verificables en lugar de 48, todos de OTAV; el M máximo sigue en 6,2; no cambia ninguna conclusión.
- **Estado:** auditoría cerrada. **Listo para publicar** (lo hace otra sesión).
