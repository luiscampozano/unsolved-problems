# Pandeo distorsional en perfiles de acero conformados en frío — sesión 1

**Fecha:** 2026-12-03, 23:26 (hora de Ecuador, UTC−5)
**Autor del proyecto:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090)
**Trabajo de esta sesión:** Claude (Anthropic). Todavía no se ha hecho ningún cálculo: solo disección, revisión de literatura y hoja de ruta, como se pidió.
**Carpeta de código:** `problems/cold-formed-distortional-buckling/`

> **Estado de la evidencia.** Las referencias marcadas ✅ se comprobaron una por una en Crossref (DOI, revista, volumen y páginas). Las marcadas 📖 además se leyeron (texto abierto). Los números que se citan de la literatura se atribuyen a su fuente. Todavía no hay ningún resultado propio: todo lo que dice "conjetura" o "hipótesis" está sin demostrar.

---

## 1. Disección del problema, en lenguaje simple

### 1.1 Qué es un perfil conformado en frío

Es una plancha de acero delgada (0,8 a 3 mm, por ejemplo) que se dobla en frío, en una perfiladora o una plegadora, hasta formar una sección **C**, **Z**, **G**, omega, etc. Son las **correas** (las vigas que sostienen el techo), los **montantes** (los parantes de las paredes de steel framing) y los perfiles de estanterías industriales.

En una sección C hay tres partes:

- el **alma**, que es la cara larga;
- las **alas**, que son las dos caras cortas;
- los **labios** (rigidizadores de borde), que son los pequeños dobleces al final de cada ala.

**Analogía de planta:** una lámina de cartón es floja, pero si la doblas en forma de canal aguanta mucho más. El labio es el "doblez extra" que endurece el borde libre del ala.

### 1.2 Los tres modos de pandeo

**Pandeo** es cuando una pieza comprimida no falla porque el material se aplasta, sino porque **se sale de su forma**: se dobla, se tuerce o se ondula. Un perfil delgado puede pandearse de tres maneras, y cada una ondula a lo largo de la pieza con un largo de onda distinto. Ese largo de onda se llama **media onda**: es la distancia entre dos "nodos" de la deformación.

![modos](../problems/cold-formed-distortional-buckling/figuras/modos_pandeo.svg)

*(Figura generada por `scripts/modos_diagrama.py`. Es esquemática: muestra la forma de cada modo, no su tamaño.)*

1. **Local.** Las placas (alma, alas) se ondulan como la tapa de una lata apretada. Las esquinas no se mueven. La media onda es corta, del orden del ancho de una placa.
2. **Distorsional.** **El conjunto ala + labio gira como una puerta alrededor de la esquina alma–ala**, y la sección cambia de forma. La media onda es intermedia: varias veces el ancho del ala.
3. **Global.** La pieza entera se dobla o se tuerce sin cambiar la forma de su sección, como una columna de Euler. La media onda es del largo de la pieza.

**Analogía de planta:** piensa en una puerta de bodega con una bisagra floja. Mientras la bisagra (aquí, la rigidez del alma en la esquina) sujete, la puerta (ala + labio) se queda en su sitio. Si se carga de más, la puerta gira. El labio es como el marco que impide que la puerta se doble sola, y el alma es el resorte de la bisagra.

### 1.3 Por qué importa: qué falla en una correa real

- **Menos resistencia de reserva.** El pandeo distorsional tiene menos reserva después de iniciarse que el local. El local se "auto-estabiliza" porque las esquinas siguen trabajando. En el distorsional, la esquina misma se mueve. Por eso la resistencia cae más de lo que sugiere el esfuerzo crítico. Además, el método AISI de 1996 predecía mal el esfuerzo distorsional: Schafer (2000, RP01-1 📖) mide una relación verdadero/predicho de 0,79 de media, con desviación de 0,33 y rango 0,18–1,45.
- **Correas de techo bajo succión de viento.** Con el viento levantando la cubierta, el ala inferior, que es la que no está atornillada a la plancha, queda comprimida y libre. Es el caso típico de falla distorsional en correas (Jiang & Davies 1997 ✅).
- **Sensibilidad a la geometría real.** El modo depende mucho del **largo del labio** y del **ancho del ala**. Según Schafer (2000) 📖, con labios cortos (d/b < 0,2) la resistencia cae bruscamente. Esto conecta directamente con la **auditoría**: un labio 2 mm más corto de lo nominal, o un ala abierta unos grados, puede mover la capacidad más de lo que uno creería.
- **Consecuencias:** cubiertas que se deforman o colapsan con viento o ceniza volcánica (relevante en Ecuador), estanterías que se caen y reclamos de garantía al fabricante.

### 1.4 Cómo se diseña hoy

- **AISI S100 (EE. UU.), AS/NZS 4600 (Australia) y su método DSM.** DSM es el **Método de Resistencia Directa** (Direct Strength Method, Schafer 2008 ✅).
  - Paso 1: se calcula el **esfuerzo crítico elástico** de cada modo (f_crL, f_crD, f_cre) con un programa de **franjas finitas**. FSM es un método numérico que corta la sección en tiras longitudinales; el programa libre de referencia es **CUFSM**.
  - Paso 2: con una **curva empírica**, ajustada a ensayos, se pasa del esfuerzo crítico a la resistencia. Para distorsional, con λ_d = √(F_y/F_crd), la resistencia es P_nd = P_y si λ_d ≤ 0,561. En otro caso, P_nd = [1 − 0,25 (P_crd/P_y)^0,6](P_crd/P_y)^0,6 · P_y.
- **EN 1993-1-3 (Eurocódigo).** Modela el conjunto ala + labio como una columna apoyada en un **resorte** (la rigidez que le da el alma) y aplica una reducción por espesor.
- **Fórmulas a mano.** Lau & Hancock 1987 ✅ y Schafer 1997 / Schafer & Peköz 1999 ✅ aproximan f_crD sin computadora. Las dos tratan el ala igual y se diferencian en cómo modelan el resorte del alma.
- **Herramientas modernas para separar los modos:**
  - **cFSM** (FSM restringido, Ádány & Schafer 2006 ✅) fuerza a que la deformación sea "solo distorsional".
  - **GBT** (Teoría Generalizada de Vigas, Silvestre & Camotim 2004 ✅; programa GBTul 2.0, Bebiano et al. 2018 ✅) descompone la deformación en modos con significado físico.
- **Ecuador.** La NEC-SE-AC (Norma Ecuatoriana de la Construcción, estructuras de acero) remite a AISC/AISI. En la práctica, las tesis locales (UTPL, ESPOL, UTA) diseñan los perfiles nacionales con AISI.

### 1.5 Dónde están los huecos abiertos

Según la literatura leída:

1. **El mínimo distorsional no siempre existe en la curva de FSM.** En el estudio de 170 secciones de Schafer (2000) 📖, hubo **89** en las que el mínimo distorsional se identificaba claramente. Por eso las fórmulas a mano solo se validaron en ellas. Para almas muy esbeltas (h/b > ~4), el método de Hancock a menudo da cero.
2. **Las fórmulas a mano no tienen garantías.** Comparadas con FSM, el error medio (verdadero/predicho) es 0,93 ± 0,05 para Schafer y 0,96 ± 0,06 para Hancock (RP01-1, Tabla 4 📖). Pero no hay una **cota demostrada** de cuándo y cuánto se equivocan.
3. **Interacciones entre modos** (local–distorsional, distorsional–global): es un área muy activa (grupo de Camotim, 2011–2024 ✅) que necesita análisis no lineal pesado.
4. **Geometría real versus nominal.** Las normas de entrega fijan tolerancias en ancho del ala, largo del labio, espesor, radio y ángulo del ala:
   - EN 10162;
   - AISI S240 / ASTM C955 para montantes;
   - EN 1090-2/-4 para ejecución.

   Lo publicado estudia sobre todo **imperfecciones de forma** (ondulaciones), con elementos finitos no lineales sobre una sola sección (Sadovský et al. 2012 ✅; Sadovský & Kriváček 2017 ✅), o trata la geometría como **un solo factor agregado** (Yao 2017 📖: un factor K_F con coeficiente de variación de 0,01–0,05, sin desglose por dimensión). Aktepe & Guldur Erkal (2023 ✅) recopilan las tablas de tolerancias de esas normas, pero no calculan su efecto sobre la capacidad distorsional.

---

## 2. Revisión de literatura (referencias verificadas)

### 2.1 Soluciones analíticas y métodos

| # | Referencia | DOI | Qué aporta |
|---|---|---|---|
| 1 | Hancock 1985, J. Struct. Eng. 111(12):2770–2783 ✅ | 10.1061/(ASCE)0733-9445(1985)111:12(2770) | Primer tratamiento del distorsional en columnas de estantería |
| 2 | Lau & Hancock 1987, J. Struct. Eng. 113(5):1063–1078 ✅ | 10.1061/(ASCE)0733-9445(1987)113:5(1063) | Fórmula a mano clásica (ala + labio sobre resorte) |
| 3 | Lau & Hancock 1990, Thin-Walled Struct. 10:59–84 ✅ | 10.1016/0263-8231(90)90005-J | Distorsional inelástico |
| 4 | Kwon & Hancock 1992, J. Struct. Eng. 118(7):1786–1803 ✅ | 10.1061/(ASCE)0733-9445(1992)118:7(1786) | **Ensayos** de canales con pandeo local y distorsional (base de validación) |
| 5 | Schafer & Peköz 1999, J. Struct. Eng. 125(2):118–127 ✅ | 10.1061/(ASCE)0733-9445(1999)125:2(118) | Fórmula a mano en flexión, con rigidez del alma explícita |
| 6 | Schafer 2000/2006, AISI RP01-1 📖 | (informe AISI, sin DOI) | Compara AISI 1996 vs Hancock vs Schafer en 170 secciones; recomienda DSM |
| 7 | Schafer 2002, J. Struct. Eng. 128(3):289–299 ✅ | 10.1061/(ASCE)0733-9445(2002)128:3(289) | Curvas DSM para columnas (local, distorsional, Euler) |
| 8 | Teng, Yao & Zhao 2003, Thin-Walled Struct. 41:595–617 ✅ | 10.1016/S0263-8231(03)00007-7 | Distorsional en viga-columna |
| 9 | Silvestre & Camotim 2004a/b, Thin-Walled Struct. 42(11):1567–1597 y 1599–1629 ✅ | 10.1016/j.tws.2004.05.001 / .002 | Fórmulas cerradas basadas en GBT para C y Z |
| 10 | Silvestre & Camotim 2004, Steel Compos. Struct. 4:49–75 ✅ | 10.12989/scs.2004.4.1.049 | Ídem para secciones de estantería |
| 11 | Ádány & Schafer 2006, Thin-Walled Struct. 44:563–584 y 585–600 ✅ | 10.1016/j.tws.2006.03.013 / .014 | cFSM: separar modos de forma rigurosa |
| 12 | Yu & Schafer 2006, J. Struct. Eng. 132(4):515–528 ✅ | 10.1061/(ASCE)0733-9445(2006)132:4(515) | **Ensayos** de distorsional en vigas |
| 13 | Schafer 2008, J. Constr. Steel Res. 64(7-8):766–778 ✅ | 10.1016/j.jcsr.2008.01.022 | Revisión del DSM |
| 14 | Li & Schafer 2013, J. Eng. Mech. 139:1566–1576 ✅ | 10.1061/(ASCE)EM.1943-7889.0000591 | cFSM con condiciones de borde generales |
| 15 | Bebiano, Camotim & Gonçalves 2018, Thin-Walled Struct. 124:235–257 ✅ | 10.1016/j.tws.2017.12.002 | Programa GBTul 2.0 |
| 16 | Zhou et al. 2017, Thin-Walled Struct. 117:282–293 ✅ | 10.1016/j.tws.2017.04.029 | Forma cerrada (Galerkin) con efecto de los apoyos |
| 17 | Huang et al. 2019, Thin-Walled Struct. 144:106322 ✅ | 10.1016/j.tws.2019.106322 | Forma cerrada para canal con alma rigidizada |

### 2.2 Interacción de modos y condiciones reales

| # | Referencia | DOI | Qué aporta |
|---|---|---|---|
| 18 | Jiang & Davies 1997, Thin-Walled Struct. 29:189–202 ✅ | 10.1016/S0263-8231(97)00022-0 | Correas y distorsional |
| 19 | Kwon, Kim & Hancock 2009, J. Constr. Steel Res. 65:278–289 ✅ | 10.1016/j.jcsr.2008.07.005 | Interacción local–distorsional |
| 20 | Camotim & Dinis 2011, Thin-Walled Struct. 49:562–575 ✅ | 10.1016/j.tws.2010.09.003 | Inestabilidades acopladas con distorsional |
| 21 | Dinis & Camotim 2011, Comput. Struct. 89:422–434 ✅ | 10.1016/j.compstruc.2010.11.015 | Ídem, numérico |
| 22 | Gao & Moen 2012, Thin-Walled Struct. 61:145–153 ✅ | 10.1016/j.tws.2012.06.005 | Restricción rotacional que dan los paneles atornillados |
| 23 | Young, Silvestre & Camotim 2013, J. Struct. Eng. 139:1059–1074 ✅ | 10.1061/(ASCE)ST.1943-541X.0000694 | Interacción L–D |
| 24 | Cava et al. 2016, Thin-Walled Struct. 105:231–247 ✅ | 10.1016/j.tws.2016.03.025 | Interacción |
| 25 | Martins, Camotim & Dinis 2017, Thin-Walled Struct. 119:879–901 ✅ | 10.1016/j.tws.2017.06.011 | L–D en vigas |
| 26 | Martins et al. 2017, J. Constr. Steel Res. 128:99–118 ✅ | 10.1016/j.jcsr.2016.07.030 | Canales con rigidizadores |
| 27 | Ferreira Filho, Landesmann & Camotim 2024, Thin-Walled Struct. 203:112217 ✅ | 10.1016/j.tws.2024.112217 | DSM para interacción distorsional–global |

### 2.3 Tolerancias, imperfecciones y confiabilidad (lo más cercano a nuestro candidato)

| # | Referencia | DOI | Qué aporta / qué NO hace |
|---|---|---|---|
| 28 | Sadovský et al. 2012, J. Constr. Steel Res. 78:1–7 ✅ | 10.1016/j.jcsr.2012.06.005 | Imperfecciones de forma ligadas a tolerancias EN 10162 / EN 1090-2 (concavidad, ángulo del ala), elementos finitos no lineales. **No** estudia dimensiones (labio, ala, espesor) ni un catálogo |
| 29 | Sadovský & Kriváček 2017, J. Constr. Steel Res. 128:762–771 ✅ | 10.1016/j.jcsr.2016.10.006 | Tolerancias de imperfección vs resistencia de una columna C con labios. Mismo enfoque (una sección, forma) |
| 30 | Aktepe & Guldur Erkal 2023, J. Constr. Steel Res. 207:107942 ✅ | 10.1016/j.jcsr.2023.107942 | Revisión: medición y modelado de imperfecciones; tabla de tolerancias de AISI S240, ASTM C955, AISI S220, EN 1090-4 y EN 10162 |
| 31 | Yao 2017, Open Civ. Eng. J. 11:906–918 📖 (acceso abierto) | 10.2174/1874149501711010906 | Confiabilidad de canales con distorsional; la geometría es un solo factor K_F; usa ancho efectivo (GB50018), no DSM |
| 32 | Guo et al. 2019, E3S Web Conf. 136:04047 ✅ | 10.1051/e3sconf/201913604047 | Dimensiones críticas para evitar distorsional (diseño, no tolerancias) |

*(Pendiente: no pude leer el resumen completo de #28 y #29 porque ScienceDirect bloqueó la descarga y Crossref no trae resumen. Lo que digo de ellos viene de títulos, metadatos y de cómo los describe #30. Antes de afirmar novedad en el paper, hay que leerlos completos; Luis podría conseguir el PDF.)*

---

## 3. Subproblemas candidatos

| ID | Subproblema | ¿Por qué está abierto? | Contribución nueva | ¿Sin laboratorio? | Probabilidad de éxito |
|---|---|---|---|---|---|
| **C6** | **Efecto de las tolerancias dimensionales de entrega** (labio, ala, espesor, radio, ángulo del ala) sobre f_crD y sobre la capacidad DSM distorsional, para un **catálogo real de perfiles ecuatorianos**, con **criterios de aceptación para auditoría** | Lo publicado cubre imperfecciones de forma en una sola sección (#28, #29) o un factor geométrico agregado (#31). No encontré sensibilidades por dimensión + catálogo + criterio de auditoría | Derivadas cerradas ∂f_crD/∂(b, d, t, r, θ) del modelo de Schafer, verificadas con pyCUFSM. Combinación más desfavorable dentro de la tolerancia. Tabla "desviación máxima admisible para perder ≤ X % de capacidad" | Sí (FSM + álgebra simbólica). La validación contra ensayos usa datos publicados | **Alta** (~70 %) para el resultado de ingeniería; media para que una revista lo considere novedoso |
| C2 | **Cotas de error demostradas** de las fórmulas a mano (Schafer / Hancock) frente a FSM, y condición exacta en la que el mínimo distorsional existe | RP01-1 solo da estadística (media 0,93 ± 0,05), no garantías | Teorema: en el dominio X, la fórmula está entre a·f_FSM y b·f_FSM, con una parte simbólica en SymPy y, quizás, un lema en Lean | Sí | Media-baja (~30 %): FSM es numérico y cuesta llevarlo a una demostración |
| C1 | Forma cerrada para secciones complejas (alma con rigidizadores, sigma) | Parcialmente resuelto (#9, #16, #17) | Extensión a geometrías locales concretas | Sí | Media, pero novedad baja |
| C3 | Restricción rotacional k_φ de las planchas de techo usadas en Ecuador | Gao & Moen 2012 (#22) ya da el método; faltan datos locales | Valores de k_φ para planchas y tornillos nacionales | **No**: requiere ensayos | Baja sin laboratorio |
| C5 | Interacción distorsional–global/local con DSM | Muy activo (#20–27) | — | Sí, pero con elementos finitos no lineales pesados | Baja (~10 %): competimos con grupos con años de ventaja |

**Comprobación de novedad hecha:** búsquedas en Crossref con combinaciones de "distortional buckling" + tolerance / dimensional deviation / sensitivity / catalogue / reliability / Direct Strength Method, y revisión de #28–#32. **No encontré** ningún trabajo con las tres piezas de C6 juntas. Esto **no es una prueba de que no exista**: Crossref no indexa todo (actas de congresos, tesis). En la Fase 0 la repetiré en Google Scholar, en las actas de la Wei-Wen Yu Conference y en las del CCFSS.

---

## 4. Recomendación: empezar por C6

**Por qué:**

1. **Verificable por cálculo reproducible.** Fórmula cerrada (SymPy) contra franjas finitas (pyCUFSM) contra ensayos publicados (#4, #12). Todo corre en GitHub Actions.
2. **Útil para el trabajo de Luis.** Responde una pregunta de auditoría: "este lote tiene el labio 1,5 mm corto y el ala abierta 3°; ¿lo acepto?". Hoy esa decisión se toma con la tolerancia de la norma de entrega, que **no fue calculada pensando en el pandeo distorsional**.
3. **Aplicable a la industria local.** Se usarían secciones de catálogos de fabricantes ecuatorianos y la NEC.
4. **Tiene un "lema" limpio que se puede demostrar.** Por ejemplo, la monotonía de f_crD respecto del largo del labio en un rango, o cuál esquina de la caja de tolerancias es la peor. Eso permite separar lo demostrado (simbólico) de lo calculado (numérico).

**Hipótesis de trabajo (conjetura, sin demostrar):** dentro de las tolerancias de entrega típicas, la combinación "labio corto + espesor mínimo + ala abierta" puede reducir la capacidad distorsional DSM en un porcentaje que **en algunas secciones del catálogo supera el margen** que cubre el factor de resistencia φ_c. Si resulta falso (pérdidas siempre pequeñas), también es un resultado publicable, porque respalda las tolerancias actuales.

---

## 5. Hoja de ruta

Tiempos estimados. Las "horas Claude" son de sesión activa. El cómputo va en GitHub Actions con **≤ 16 máquinas en total** entre todas las corridas. Las horas son de reloj, en hora de Ecuador al lanzar.

| Fase | Qué se hace | Criterio de "terminado" | Horas Claude | Horas de cómputo |
|---|---|---|---|---|
| **F0 – Base** | Instalar pyCUFSM; reproducir un ejemplo publicado de f_crD. Implementar en SymPy las fórmulas de Schafer & Peköz y de Lau & Hancock (ecuaciones tomadas de la fuente, no de memoria). Repetir la búsqueda de novedad en Scholar y en actas | pyCUFSM reproduce un f_crD publicado con error ≤ 2 %. Las fórmulas a mano reproducen un ejemplo resuelto del libro o la norma. Informe de novedad en el diario | 3–4 | < 0,5 (1 máquina) |
| **F1 – Catálogo y tolerancias** | Armar el catálogo (dimensiones nominales de correas y montantes nacionales) y la tabla de tolerancias (INEN si existe, EN 10162, ASTM C955) | `data/catalogo.csv` y `data/tolerancias.csv` con fuente por fila | 1–2 (+ datos de Luis) | 0 |
| **F2 – Sensibilidades** | **Lema 1:** derivadas cerradas ∂f_crD/∂p para p ∈ {b, d, t, h, r, θ}. **Lema 2:** comparación con diferencias finitas en pyCUFSM sobre todo el catálogo | Error entre derivada cerrada y FSM ≤ 10 % en ≥ 90 % de las secciones, o bien se documenta dónde falla | 3–4 | 1–2 (≤ 8 máquinas, 1 corrida) |
| **F3 – Peor caso** | **Lema 3:** en qué esquina de la caja de tolerancias cae el mínimo de P_nd (demostrar monotonía o encontrar contraejemplos). Monte Carlo de tolerancias, comprobado con FSM | Para cada sección: pérdida máxima de capacidad (%) con script reproducible; proposición demostrada o refutada | 3–4 | 2–4 (≤ 8 máquinas) |
| **F4 – Criterio de auditoría** | Invertir el problema: desviación admisible de cada dimensión para perder ≤ 5 % (u otro umbral que fije Luis) | Tabla de aceptación por sección, más un script que la evalúa con medidas reales de un lote | 2 | < 0,5 |
| **F5 – Validación** | Comparar contra ensayos publicados (#4, #12, base de datos de Schafer) con geometría medida. Opcional: 3–5 casos con elementos finitos no lineales en CalculiX | Error de predicción documentado (media, desviación) en ≥ 20 ensayos | 4–6 | 3–6 (≤ 8 máquinas) |
| **F6 – Paper** | Redacción en español e inglés y entrega a Gemini Hydrogen para la auditoría independiente; luego Zenodo | Auditoría de Gemini resuelta; los dos idiomas listos | 4–6 | 0 |
| **Total** | | | **20–28 h** | **~7–13 h** |

En calendario, a un ritmo de 2–3 h por sesión, son unas **8–12 sesiones**. F1 depende de los datos de Luis y puede ir en paralelo con F0.

---

## 6. Recursos

- **Software (libre):**
  - pyCUFSM o CUFSM: franjas finitas y cFSM;
  - GBTul 2.0 (solo Windows; opcional, para contrastar);
  - SymPy: derivadas cerradas;
  - CalculiX o Code_Aster: elementos finitos no lineales, opcional en F5;
  - Lean/Mathlib: solo si algún lema de monotonía es puramente algebraico.
- **Datos de validación:**
  - Kwon & Hancock 1992 (#4);
  - Yu & Schafer 2006 (#12);
  - las bases de ensayos que resume Schafer 2008 (#13);
  - RP01-1 (170 secciones, que incluye C y Z del Manual AISI).
- **Cómputo:** GitHub Actions del repo, con matrices de ≤ 8 máquinas por corrida para dejar margen bajo el tope de 16. La máquina de Oracle se usaría solo con recursos Always Free.
- **Lo que necesito de Luis:**
  1. Dimensiones nominales (h, b, d, t, r) de las correas y montantes que audita, con marca o fabricante si se puede.
  2. La norma de entrega o la tolerancia que se aplica en sus auditorías (¿INEN? ¿ASTM A1008/A653 + C955? ¿EN 10162?).
  3. Si tiene, **medidas reales de lotes** (aunque sean pocas), para el caso de uso de F4.
  4. El grado del acero (fy) que declaran los fabricantes.
  5. Si puede conseguirlos, los PDF de Sadovský 2012 y 2017 (#28, #29).

---

## 7. Riesgos y plan B

| Riesgo | Plan B |
|---|---|
| C6 ya está publicado (en un congreso o una tesis que Crossref no ve) | Pivotar a la parte local (catálogo ecuatoriano + criterio de auditoría NEC/INEN): sigue siendo útil aunque el método no sea nuevo. O pasar a C2 |
| pyCUFSM no instala o no coincide con CUFSM | Programar un FSM mínimo propio (es bien conocido) y validarlo contra los ejemplos de RP01-1 |
| No hay mínimo distorsional en FSM para algunas secciones | Usar cFSM (modo distorsional puro) como hace el DSM actual, y declararlo |
| Las sensibilidades cerradas fallan (error > 10 %) | Reportar las sensibilidades numéricas de FSM como resultado principal; la fórmula cerrada pasa a ser "aproximación con su rango de validez" |
| No llegan los datos del catálogo local | Usar las secciones del Manual AISI / RP01-1 y dejar el catálogo ecuatoriano para una segunda versión |
| La validación contra ensayos da errores grandes | Es una limitación del DSM, no de nuestro trabajo; se reporta separando la parte elástica (verificable) de la de resistencia (empírica) |

---

## Separación: demostrado / conjeturado / pendiente

- **Verificado:** las 32 referencias (metadatos en Crossref). Lectura completa de RP01-1 y Yao 2017.
- **Citado, no reproducido aún:** los números de RP01-1 (89 secciones; 0,93 ± 0,05 y 0,96 ± 0,06). Se reproducirán en F0/F2 solo si conseguimos la geometría de esas secciones.
- **Conjetura:** la hipótesis de la §4 y la novedad de C6.
- **Script reproducible de esta sesión:** solo `scripts/modos_diagrama.py`, que es una figura esquemática, no un cálculo.

---

## Actualización 2026-12-08, 13:30 (hora de Ecuador): novedad de C6 revisada

Luis no pudo conseguir los PDF de Sadovský (son de pago). Busqué versiones abiertas y encontré dos documentos que cambian la evaluación de novedad:

1. **Kriváček & Sadovský 2017**, Engineering Mechanics 2017, Svratka, pp. 526–… 📖 (abierto: https://engmechx.it.cas.cz/improc/2017/0526.pdf). Explica el método de Sadovský et al. 2012 y de Sadovský & Kriváček 2017: imperfecciones con la **forma de los modos propios**, normalizadas por una medida de energía, y análisis no lineal con elementos finitos (MSC.Nastran) sobre **una sola** columna C (espécimen ST15A90 de Young & Hancock 2003). Confirma que **estudian imperfecciones de forma, no tolerancias dimensionales**. Por tanto ya no necesitamos los PDF de pago para posicionarnos frente a ellos.
2. **Fischer & Schafer 2016**, "Impact of fabrication tolerances on cold-formed steel section properties, stability and strength", SSRC Annual Stability Conference 📖 (abierto en aisc.org). **Es el antecedente más cercano a C6 y lo cubre en parte:**
   - **Qué hacen:** Monte Carlo (2000 piezas por caso) con las tolerancias de EE. UU. (AISI S220/S240), en alma, ala, labio y espesor, sobre **3 secciones C** de catálogo estadounidense. Calculan con CUFSM/cFSM y con DSM.
   - **Resultados:** el esfuerzo distorsional elástico tiene media ≈ 1,01–1,02 y coeficiente de variación de 0,05–0,06 si se cumplen las tolerancias. Con espesor medio al 95 % del nominal, baja a ≈ 0,89, con coeficiente de variación de hasta 0,11. El espesor es la variable dominante.
   - **Lo que NO hacen** (lo declaran como trabajo futuro o limitación):
     - no usan medidas reales de perfiles formados, solo tolerancias;
     - no varían el radio ni el ángulo del ala;
     - solo estudian 3 secciones;
     - **no proponen criterios de aceptación para inspección**.

**Nueva definición de C6, reducida y honesta:** el método (Monte Carlo + FSM + DSM) **ya existe** (Fischer & Schafer 2016), así que la contribución no puede ser el método. Lo que queda abierto:

- **C6a:** criterios de aceptación de lote para auditoría (desviación admisible por dimensión, plan de muestreo), que el antecedente no propone;
- **C6b:** tolerancias de la norma INEN y catálogo ecuatoriano (otras secciones, otro acero);
- **C6c:** incluir el ángulo del ala y el radio, que ellos no variaron;
- **C6d, el aporte más valioso si Luis tiene datos:** **medidas reales** de perfiles auditados, que es justo la "encuesta dimensional" que Fischer & Schafer piden como trabajo futuro.

**Probabilidad de éxito:** se mantiene alta para el resultado de ingeniería. La novedad académica baja a media y depende sobre todo de C6a y C6d.

**Datos que Luis confirma que tiene:** la norma INEN y documentos (fichas o catálogos) de perfiles. Con eso se pueden hacer C6a, C6b y C6c. C6d necesita medidas de lotes.
