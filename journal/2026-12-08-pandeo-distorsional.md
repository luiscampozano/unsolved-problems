# Pandeo distorsional — 2026-12-08 (tarde, hora de Ecuador)

## Tolerancias de la NTE INEN 1623:2015 (norma pública, 4.ª revisión, voluntaria)

| Dimensión | INEN 1623 (§) | Referencia EE. UU. (Fischer & Schafer 2016, AISI S220/S240) |
|---|---|---|
| Espesor e | ±5 % (6.1.3) | mínimo 95 % del de diseño |
| Altura h | ±1,5 mm si h ≤ 125; ±2 mm si mayor (6.1.5) | +/−0,79 mm |
| Ala b | ±1,5 mm para 1,2 ≤ e ≤ 5 mm (6.1.6) | +3,18 / −1,59 mm |
| **Pestaña (labio) c** | **±1,5 mm** (6.1.6) | +3,18 / **−0,79 mm** |
| Radio interior R | 1e ≤ R ≤ 3e (6.1.7) | no variado |
| Perpendicularidad entre caras | ±2° (6.1.10) | no variado |
| Paralelismo entre alas | ±2° (6.1.9) | no variado |

Muestreo (7.2): por atributos, ISO 2859-1, nivel S-2, AQL 2,5 % y 4 %. Muestra de 2 a 13 perfiles según el tamaño del lote, normalmente con Ac = 0.

**Observación clave (hecho, no conjetura):**
- La tolerancia de la pestaña es **absoluta** (±1,5 mm), no proporcional al tamaño del labio.
- En una G 60×30×10, el labio puede bajar a 8,5 mm, es decir **−15 %**, y el perfil se acepta. En una G 150×75×25 eso sería solo −6 %.
- Hacia el lado corto, la tolerancia de EE. UU. es de −0,79 mm, la mitad.
- El labio es el parámetro al que el pandeo distorsional es más sensible (RP01-1).

**Pregunta concreta y nueva (C6, versión INEN):** ¿la caja de tolerancias de la INEN 1623, sobre todo pestaña −1,5 mm, espesor −5 % y ángulo ±2°, garantiza que la capacidad distorsional DSM de los perfiles G de su Anexo A (tablas A.5 y A.6) no caiga más de lo que cubre el factor de fabricación? ¿Qué perfiles del anexo quedan en riesgo?
- **Fuente de datos para el paper:** solo la norma pública (dimensiones nominales del Anexo A y tolerancias).
- **Uso de los informes de auditoría de Luis:** son confidenciales. Se usan **solo de forma interna** para comprobar que las distribuciones supuestas son realistas. No se suben al repo y no aparecen en el paper.

---

## Fase F0 — base de cálculo (Luis aprobó: tope de 3 h, 8 máquinas en Actions)

### Montaje
- **pyCUFSM 0.2.0** (franjas finitas) **no funciona con NumPy 2**: falla al convertir arreglos a escalares, también dentro de su código compilado. Se fija `numpy<2` y Python 3.12 en `requirements.txt` y en el workflow.
- **Su cFSM (modos puros) falla o da cero** con varias combinaciones de opciones. En la base "natural" y desacoplada da Pcrd/Py = 0,62 para la sección de la guía, que publica 0,27. **No se usa.**
- **Lo que se usa en su lugar:** una clasificación geométrica propia de cada modo (`src/fsm_core.py::tipo_modo`). Mira los desplazamientos de los nodos principales:
  - **L (local)** si casi no se mueven;
  - **G (global)** si se mueven como cuerpo rígido;
  - **D (distorsional)** si se mueven y la sección cambia de forma.
- **Propiedades de sección y Euler global:** con código propio (método sectorial, Timoshenko & Gere), independiente de pyCUFSM.

### Validación (`validacion/v01_dsm_guide.py` → `v01_resultados.json`)
Referencia: AISI DSM Design Guide CF06-1 (2006), ejemplo 8.1-4, sección 9CS2.5x059 (abierta en core.ac.uk).

| Prueba | Publicado | Nuestro | ¿Cumple? |
|---|---|---|---|
| (a) DSM: Pnd con Pcrd = 13,1 kip y Py = 48,42 kip | 19,6 kip | 19,58 kip | ✅ |
| (a) DSM: Pnl con Pcrl = 5,8 kip | 19,4 kip | 19,39 kip | ✅ |
| (b) FSM, mínimo local Pcrl/Py | 0,12 (2 cifras) | 0,1215 | ✅ |
| (c) FSM vs Euler analítico (flexo-torsión), L = 400 y 800 in | — | error +0,04 % y +0,13 % | ✅ |
| (c) ídem, L = 200 in | — | −0,8 % (FSM menor: hay algo de distorsión, como se espera) | ✅ |
| (d) Pcrd/Py del ejemplo | 0,27 | **no reproducido** | ❌ |

Sobre (d): la guía dice que en esta sección el modo distorsional "no es evidente" en la curva firma y que lo identificaron por la forma del modo. Nuestra clasificación geométrica da 0,22 a L ≈ 16 in, es decir −18 %: etiqueta como D modos mixtos L–D.

**Conclusión:** el resolvedor FSM y las curvas DSM están validados. **La identificación de Pcrd cuando no hay mínimo distorsional nítido NO está validada.** Queda como tarea de F2: implementar un cFSM propio o contrastar con GBTul o CUFSM en MATLAB/Octave.

### Catálogo (`data/catalogo_inen1623_G.csv`)
- 88 perfiles G de las tablas A.5 (e < 2 mm, con R) y A.6 (e ≥ 2 mm, R = 1,5e o 2e según la nota de la tabla).
- Dos erratas de la norma quedan anotadas: "G125x50x50x4" y "G300xz100x30x4".

### Resultados nominales (`scripts/f0_nominal.py` → `results/f0/`)
**Supuestos:** E = 200 000 MPa, ν = 0,3, fy = 250 MPa, compresión pura, apoyos simples, radios redondeados, 70 medias ondas.

**Control de consistencia:** G150x75x25x5 es exactamente 2,5 veces G60x30x10x2. Da el mismo Pcr/Py (3,8018) y una media onda 2,5 veces mayor, como debe ser por semejanza.

**Resultados:**
- **65/88** perfiles tienen un mínimo clasificado como distorsional.
- **23/88 no tienen un mínimo distorsional nítido.** Son sobre todo almas esbeltas, con h/e ≥ 75, como las 203–305 de 2–3 mm, y G150/G175/G200x50x15x2. Es el mismo hueco que señalaba Schafer en RP01-1. No se les asigna un valor.
- **Los más sensibles al distorsional** (menor Pnd/Py nominal):

  | Perfil | Pnd/Py | Pcrd/Py | Labio/ala (c/b) |
  |---|---|---|---|
  | G203x89x20x2 | 0,64 | 0,69 | 0,22 |
  | G203x89x20x2.5 | 0,71 | — | 0,22 |
  | G150x50x15x1.8 | 0,72 | — | — |
  | G152x89x20x2 | 0,73 | — | 0,22 |
  | G200x50x15x3 | 0,72 | — | — |

  Las series x89x20 tienen c/b = 0,22, cerca del 0,2 por debajo del cual Schafer (RP01-1) observa una caída brusca. **Con la tolerancia INEN de −1,5 mm en la pestaña, c/b baja a 0,21.**

### Adelanto (no es F2; `scripts/f0_adelanto_tolerancia.py`)
**Una sola esquina** de la caja de tolerancias: pestaña −1,5 mm y espesor −5 %. Ángulo, radio y ala no se variaron.

| Perfil | Pnd (N) respecto del nominal |
|---|---|
| G203x89x20x2 | **0,893** |
| G125x50x15x2 | **0,899** |
| G100x50x15x1.8 | **0,904** |
| G150x50x15x1.8 | sin mínimo D al reducirse; no se puede evaluar |

- Esto incluye ≈ 5 % de pérdida de área por el espesor. El resto, ≈ 5 %, es efecto del pandeo.
- Es **más** que la media de 0,92 que da Fischer & Schafer 2016 con espesor al 95 % para tolerancias de EE. UU. Pero aquí es **una esquina extrema, no una media**: no son comparables directamente.
- **Conjetura (sin demostrar):** la tolerancia absoluta de ±1,5 mm en la pestaña de la INEN pesa más en los perfiles de labio corto. F2 lo medirá separando el efecto de cada dimensión.

### Reproducibilidad
- Corrida local con 8 procesos.
- Actions: run 48155946609, versión previa a la clasificación de mínimos, con resultados en `results/f0/actions/`. Run 48157283843, versión actual.
- Comparación local vs Actions: ver abajo.
- **Comparación (run 48157283843 vs corrida local, 88 perfiles):**
  - diferencia relativa máxima: 4×10⁻⁴ en Pcrd/Py y 0 en Pnd/Py; es redondeo del CSV a 6 cifras;
  - el estado de los 88 perfiles coincide. **Reproducible.**
- **Fallo en el paso "reunir" de ese run:** cada máquina subía la carpeta entera. Ya está corregido en el workflow. Los CSV de `results/f0/actions/` se copiaron a mano de los artefactos de ese run (la máquina i aporta `nominal_shard{i}.csv`).

### Estado de F0 frente a su criterio de "terminado"
- ✅ pyCUFSM instalado y reproducible en Actions.
- ✅ Validación del FSM (local y global) y de las curvas DSM.
- ❌ **Pcrd publicado ±2 %: no se cumplió** (ver la prueba d).
- ✅ Catálogo INEN en CSV, con fuente.
- **Pendiente principal para F2:** un método validado de Pcrd para los 23 perfiles sin mínimo D nítido (cFSM propio, GBTul o CUFSM en Octave).

**Uso de cómputo en esta sesión:** 2 runs de 8 máquinas, unos 3 minutos cada uno.

---

## Fases F2 y F3, y parte de F4 (sesión de las 15:50; tope de 3 h y 8 máquinas)

### F2a — Pcrd cuando no hay un mínimo distorsional nítido (cierra el hueco de F0)
- **Solución a mano de Schafer** (forma de la AISI DSM Design Guide CF06-1, cap. 9) en `src/mano_distorsional.py`.
- **Verificación** (`validacion/v02_mano.py`): los **14 valores** del ejemplo publicado de la 9CS2.5x059 coinciden al redondear a las cifras publicadas.
  - Valores comparados: Af, Jf, Ixf, Iyf, Ixyf, xof, hxf, Lcr = 28,52 in, las cuatro rigideces k_φ, fcrd = 17,83 ksi y Pcrd = 16,1 kip.
  - Con esto las ecuaciones quedan confirmadas contra la fuente, no tomadas de memoria.
- **Método de la guía (sec. 3.3.2) para modo no nítido:** el primer modo FSM evaluado en la media onda Lcr de la solución a mano. Da **Pcrd/Py = 0,2745**, que redondea al **0,27 publicado** ✅.
- **Controles** (`validacion/v03_controles_f2.py`):
  - En L = Lcr_mano, el modo FSM se clasifica como **D en los 88/88 perfiles**.
  - **Malla:** con el doble de nodos, Pcrd cambia **≤ 0,1 %** en 6 perfiles de prueba.
  - En los 65 perfiles con mínimo nítido, Pcrd(Lcr_mano) / Pcrd(mínimo) = **1,0015** de media, en un rango de 0,998 a 1,012. Los dos métodos coinciden.
  - **Fórmula a mano / FSM = 1,079 de media**, con rango 0,975 a 1,271, en los 88 perfiles. Es consistente con la relación verdadero/predicho de 0,93 que da RP01-1 (1/0,93 = 1,075).
- **Corrección importante:** `pyCUFSM.c_section` (v0.2.0) deja el **labio superior más corto que el inferior en t**. Desde ahora se usa una geometría propia y simétrica, `fsm_core.nodos_g`, que además admite desvíos angulares. **F0 se recalculó:** la G203x89x20x2 pasa de Pnd/Py 0,64 a 0,65. Los CSV de `results/f0/actions/` de las corridas 48155946609 y 48157283843 **son de la geometría vieja (obsoletos)**.

### F2b — sensibilidad, una tolerancia a la vez (run 48159084997, 8 máquinas; `results/f2/actions/`)
- 88 perfiles × 15 variantes. **En 68 perfiles el distorsional controla** (Pnd < Py nominal).
- Cambio de Pnd en esos 68, con cada tolerancia en su límite INEN (mínimo / mediana / máximo):

| Variable | Peor lado | Pnd relativo (mín / mediana / máx) |
|---|---|---|
| Espesor −5 % | — | 0,920 / 0,931 / 0,949 (incluye ≈ 5 % de área) |
| Pestaña −1,5 mm | — | 0,951 / 0,971 / 0,989 |
| R = 3e | — | 0,965 / 0,984 / 1,000 |
| Ala −1,5 mm | — | 0,977 / 0,988 / 0,999 |
| Ángulo labio-ala +2° (abre) | — | 0,992 / 0,995 / 0,999 |
| Altura ±tol. | — | entre 0,989 y 1,011 |
| Ángulo ala-alma ±2° | — | entre 0,998 y 1,002 (despreciable) |

- **Sensibilidad cerrada** (lema 1 del plan): derivada simbólica en SymPy de ln fcrd de la fórmula a mano respecto del labio, comparada con la pendiente FSM.
  - **Sobrestima la sensibilidad en 1,53× de media** (rango 1,13 a 4,3, n = 68).
  - **No cumple** el criterio de F2 (error ≤ 10 % en ≥ 90 % de los perfiles).
  - Según el plan B, **el resultado principal son las sensibilidades FSM**. La fórmula a mano sirve para el orden de magnitud, no para auditar.
  - La SymPy coincide con la implementación numérica: 120,881 frente a 17,83 × 200 000 / 29 500 = 120,881.

### F3 — peor esquina de la caja de tolerancias (run 48163104970; `results/f3/actions/`)
**Qué se hizo:** para cada perfil, todas las variables en el lado que reduce Pnd (signos tomados de F2) y cálculo directo con el mismo modelo.

**En los 68 perfiles donde controla el distorsional:**
- **Pnd(esquina) / Pnd(nominal):**
  - media **0,873**; rango **0,841 a 0,920**;
  - **66 de 68** pierden más del 10 %; **45** pierden más del 12 %.
- **Separación de efectos:**
  - área (Py): 0,916 de media, mínimo 0,880;
  - pandeo (Pnd/Py relativo): 0,954 de media, mínimo **0,903**.
- **Los peores:**

  | Perfil | Pnd(esquina) / Pnd(nominal) |
  |---|---|
  | G200x50x15x2 | 0,841 |
  | G175x50x15x2 | 0,845 |
  | G152x38x12.5x1.6 | 0,846 |
  | G203x51x12.5x1.9 | 0,848 |
  | G200x50x15x1.8 | 0,849 |

- **La esquina típica:** pestaña −, ala −, espesor −5 %, R = 3e, labio abierto +2°. La altura y el ángulo del ala cambian de signo según el perfil.
- **Superposición lineal comprobada:** el producto de los efectos individuales predice la esquina con error de **−1,5 % a +0,5 %** (media +0,1 %). Esto **justifica la tabla lineal de F4** dentro de la caja de tolerancias INEN.

**Interpretación (cuidado):**
- Es un **extremo determinista** que la norma acepta, no un valor esperado.
- La AISI S100 cubre la variabilidad de fabricación con un factor de fabricación de media 1,00 y coeficiente de variación 0,05, en la calibración de φ. Una pérdida de 13–16 % equivale a unas 2,5–3 desviaciones típicas de ese supuesto.
- **Conjetura (por probar en F5 con distribuciones):** la caja INEN 1623 admite lotes cuya capacidad distorsional queda fuera de lo que cubre ese factor, sobre todo en perfiles de alma esbelta con labio de 12,5–15 mm.
- En la práctica, la fluencia real del acero suele superar el mínimo y compensa una parte. **Ese efecto no se incluye.**

### F4 (parte 1) — herramientas para auditoría
- `results/f4/sensibilidades_auditoria.csv`: por perfil, la pendiente de Pnd en %/mm (pestaña, ala, altura), %/1 % (espesor) y %/grado (ángulos), más el efecto del radio. Datos: **pestaña 0,6–3,2 %/mm** (mediana 1,9 %/mm) y **espesor 1,0–1,6 % por cada 1 %**.
- Columnas "admisibles" para ≤ 5 % de pérdida con una sola variable:
  - la pestaña sola nunca supera 5 % dentro de ±1,5 mm (admisible mínimo 1,55 mm);
  - el espesor solo supera 5 % a partir de −3,1 % a −5,0 %, según el perfil.
- `scripts/f4_evaluar_lote.py`: el auditor ingresa las medidas promedio de un lote (§6.1.14) y obtiene Pnd medido / Pnd nominal. **No guarda las medidas**, porque pueden ser privadas.

### F5 — validación externa con ensayos (`validacion/v04`, `v05`; `data/ensayos_santos2017.csv`)
**Fuente abierta:** W. S. Santos (2017), tesis doctoral COPPE/UFRJ. Son 23 columnas C con labios, **todas con falla distorsional**, con extremos empernados. La tesis publica las medidas, Pu, Pcr.D de ANSYS (cáscaras) y Pn.D por DSM.
- **Elástico — "encuadre":**
  - nuestro FSM con apoyos simples (método de F2): **0,763 × ANSYS** (desviación 0,053; rango 0,66 a 0,84);
  - con extremos empotrados (C-C, L0, m = 1..12): **1,43 × ANSYS** (rango 1,23 a 1,78).
  - Los extremos empernados reales quedan, como deben, **entre las dos idealizaciones**. No es una validación punto a punto, porque la condición de borde de los ensayos no es ninguna de las dos.
  - Para C-C hubo que corregir otro error de pyCUFSM con varios términos m (`fsm_core.parche_modos_multiples_m`).
- **Resistencia:**
  - Pu / Pnd(DSM, apoyos simples) = **0,79** de media; 0,88 en los ensayos por fricción y 0,64 en los de aplastamiento;
  - con el Pn.D de la propia tesis: 0,69.
  - **El DSM sobrestima** estas columnas, como concluye la tesis. Son geometrías de labio muy corto (c/b de 0,06 a 0,16), más extremas que las G de la INEN (c/b de 0,22 a 0,6).
- **Consecuencia para este trabajo:** los resultados de F2 y F3 se presentan como **cambios relativos** de la capacidad DSM. No se afirma que el valor absoluto del DSM sea seguro para todos los perfiles G: eso necesitaría ensayos de perfiles nacionales.

### F5 — Monte Carlo sobre el modelo lineal (`scripts/f5_montecarlo_lineal.py`; exploratorio)
**Supuesto no medido:** cada dimensión sigue una normal centrada en el nominal, truncada a la tolerancia, con σ = tol/k. Variables independientes.

**Resultados en los 68 perfiles donde controla el distorsional:**

| k | CV de Pnd (mín–máx; mediana) | Percentil 5 % (mediana; mínimo) |
|---|---|---|
| 2 | 0,024–0,042; 0,034 | 0,940; **0,927** |
| 3 | 0,019–0,032; 0,026 | 0,952; 0,943 |

- **Esto NO apoya la conjetura de F3.** Si la producción está **centrada** en el nominal, la variabilidad por tolerancias (CV ≤ 0,042) queda **dentro** del CV 0,05 que supone la AISI.
- La pérdida grande de F3 (8–16 %) solo aparece si el lote está **sesgado hacia el lado malo en todas las dimensiones a la vez**. El caso más plausible es el espesor sistemáticamente bajo, como el escenario "95 % del espesor" de Fischer & Schafer.
- **Conclusión de trabajo:** el riesgo no es la amplitud de la caja INEN, sino el **sesgo sistemático** (sobre todo del espesor). Eso es justo lo que una auditoría por promedios (§6.1.14) puede detectar con la tabla de F4.

### Estado al cierre de esta sesión (tope de 3 h)
- **Demostrado o verificado con script:**
  - solución a mano verificada (14/14 valores publicados);
  - FSM validado contra la guía DSM y contra Euler;
  - sensibilidades, peor esquina y superposición lineal;
  - encuadre contra ensayos.
- **Conjetura:** que el sesgo de espesor sea el riesgo dominante en la práctica. Hacen falta datos de lotes, que por ahora son privados.
- **Pendiente:**
  - redacción (F6) y auditoría de Gemini;
  - decidir con Luis si algún dato de auditoría puede publicarse de forma agregada y anónima;
  - flexión (correas de techo), que **no** se ha estudiado: todo esto es compresión pura.
- **Cómputo usado hoy:** 4 runs de Actions con 8 máquinas cada uno, de unos 3 a 12 minutos.

---

## Flexión, eje fuerte (correas), en la misma sesión

### Validación (`validacion/v06_viga.py`), contra la AISI DSM Design Guide CF06-1
- **Curva DSM distorsional de vigas:** reproduce Mnd = 93 kip-in (ej. 8.1-1, Mcrd = 0,85 My) y 103 kip-in (ej. 8.2-1, Mcrd = 0,98 My) ✅.
- **Solución a mano de vigas:** Lcr = 25,783 in, las 4 rigideces k_φ y fcrd = 41,41 ksi coinciden al redondear ✅. Mcrd = 94,788 frente a 94,784 publicado; la diferencia sale de que Sg = 2,289 se publica redondeado ✅.
- **FSM en flexión:**
  - con esquinas redondeadas (radio interior 0,1875 in, A = 0,8808 in² frente a 0,880 de la guía): **Mcrd/My = 0,851** (publicado 0,85) y **Mcrl/My = 0,668** (publicado 0,67) ✅;
  - en Lcr_mano: 0,8507;
  - con esquinas rectas daba 0,833: **el radio importa en el cálculo de My**.
- **Aviso:** en flexión, la clasificación geométrica marca como "D" el mínimo local (el ala comprimida se mueve en ambos modos). Por eso en flexión **solo se usa la definición Lcr_mano**, que es la validada.

### F2m — sensibilidad en flexión (run 48168718725; `results/f2m/actions/`)
- Con flexión pura y sin arriostramiento del ala comprimida, el distorsional controla (Mnd < My) **solo en 17/88** perfiles: sobre todo las series ×89×20 (c/b = 0,22) y las de 254–305 mm de alma.
  - Los más críticos: G305x89x20x2 (Mnd/My = 0,77), G254x89x20x2 (0,81) y G203x89x20x2 (0,85).
- Cambio de Mnd en esos 17 (mínimo / mediana / máximo):

| Variable | Mnd relativo |
|---|---|
| Espesor −5 % | 0,931 / 0,935 / 0,938 |
| Pestaña −1,5 mm | 0,963 / 0,972 / 0,978 |
| R = 3e | 0,972 / 0,981 / 1,000 |
| Ángulo ala-alma −2° (cierra) | 0,974 / 0,986 / 0,990 |
| Altura −tol. | 0,985 / 0,989 / 0,993 |
| Ala −1,5 mm | 0,989 / 0,996 / 0,997 |
| Ángulo labio +2° | 0,996 / 0,997 / 0,997 |

### F3m — peor esquina en flexión (run 48173151231; `results/f3m/actions/`)
- **En los 17 perfiles con control distorsional:** Mnd(esquina) / Mnd(nominal) = **0,863** de media, rango 0,850 a 0,870. La superposición lineal tiene un error de −0,25 % a +0,07 %.
  - Peores: G152x89x20x2.5 (0,850), G200x50x15x2 (0,852) y G152x89x20x2 (0,852).
- **Hallazgo lateral (no distorsional):** en perfiles pequeños y gruesos, la misma esquina reduce **My** hasta un 23 %: G100x50x25x5 0,773, G60x30x10x2 0,781 y G80x40x15x3 0,791. La causa son las tolerancias absolutas de altura y ala (±1,5 mm) y R = 3e. Es efecto de las propiedades de sección, calculadas con el código propio de pared delgada (validado indirectamente en v01 y v06). **No se verificó de forma independiente.**
- `results/f4m/sensibilidades_auditoria.csv` es la tabla de auditoría en flexión: Mnd en kN·m y pendientes iguales a las de F4.

### Pendientes nuevos
- **Restricción del panel de techo** (k_φ, Gao & Moen 2012): las correas reales tienen un ala atornillada a la plancha. Esto es la flexión **sin** esa ayuda, que es el caso de succión del viento sobre el ala libre, aunque sin el efecto de la plancha sobre el resto de la sección.
- Verificar el hallazgo de My con un programa independiente (por ejemplo, propiedades de sección en CUFSM/Octave).

### Controles adicionales de geometría
- **`validacion/v07_My_poligono.py`:** el hallazgo lateral de My se confirma con un método **independiente**, el polígono real de la sección con fórmulas de Green. Cociente de Sx entre la esquina y el nominal:

  | Perfil | Polígono | Pared delgada |
  |---|---|---|
  | G60x30x10x2 | 0,7812 | 0,7813 |
  | G100x50x25x5 | 0,7731 | 0,7731 |
  | G80x40x15x3 | 0,7912 | 0,7913 |
  | G125x50x15x2 | 0,8525 | 0,8525 |

  El hallazgo queda **confirmado** en cuanto a las propiedades de sección.
- **Comparación con las propiedades "referenciales" de las tablas A.5 y A.6 de la INEN 1623** (12 perfiles):
  - área: −3,3 % a +0,6 %;
  - Ix: −8,5 % a +0,8 %, con las mayores diferencias en la tabla A.5 (≈ −6 % sistemático).
  - La norma no dice con qué modelo calcula esas propiedades: radio, línea media o esquinas. **Nuestros resultados son relativos y no dependen de esos valores tabulados.**

### Robustez frente al grado del acero (run 48174225111; `results/f2_fy340/actions`)
- Con **Grado 340** (fy = 340 MPa) el distorsional controla en **79/88** perfiles, frente a 68 con Grado 250. Es lo esperado: más fluencia vuelve más esbelta la relación con el pandeo.
- Una tolerancia a la vez:
  - espesor −5 %: 0,919 a 0,950;
  - pestaña −1,5 mm: 0,949 a 0,989;
  - R = 3e: hasta 0,956.
- **Peor esquina por superposición lineal** (`scripts/f3_lineal_fy340.py`): 0,839 a 0,907, media 0,869.
- **Las conclusiones de F2 y F3 no dependen del grado del acero.**

### Exploratorio: plancha de techo en el ala no comprimida (`scripts/f6x_restriccion_panel.py`)
- **Caso:** succión del viento. El ala inferior está libre y comprimida; el ala superior está unida a la plancha, que impide su desplazamiento lateral, y se prueba con y sin giro impedido.
- **Otro defecto de pyCUFSM 0.2.0:** sus resortes fallan, por un error de formato y otro en el código compilado. Por eso se usan solo las dos cotas: k_φ = 0 y k_φ = ∞.
- **Resultados en 4 perfiles:**
  - la plancha en el ala **traccionada** sube Mcrd apenas un 1 a 5 %;
  - la pérdida relativa en la peor esquina de tolerancias no cambia: 0,842 a 0,860 en los tres casos.
- **Lectura:** para el ala libre comprimida, lo que cuenta es su propia rigidez (labio, espesor). Por eso las conclusiones de flexión de C1–C3 aplican también a correas con plancha bajo succión. **Exploratorio**: no se modeló el panel con sus rigideces reales.

### F6 iniciado: borrador
- `problems/cold-formed-distortional-buckling/paper/borrador-es.md`: borrador en español, **no publicado**. Le falta la auditoría de Gemini, la versión en inglés y el umbral de auditoría que decidan Luis y el comité.
- Figura: `paper/fig_esquina.py` → `fig_esquina_{es,en}.png`.
- Prompt de auditoría para Gemini guardado en el proyecto de Claude: `claude/prompt-gemini-auditoria-pandeo.md`.

**Cierre de la sesión de 3 h (15:50 a 17:40, hora de Ecuador).** Cómputo de esta sesión: 5 runs de Actions con 8 máquinas cada uno (f2, f3, f2m, f3m y f2_fy340), nunca simultáneos.

### Decisión de Luis (17:48)
- **No se usarán datos de auditoría**, ni siquiera agregados o anónimos. El paper se basa solo en la norma pública y en cálculo. La conclusión B7 (el riesgo es el sesgo sistemático) queda como **conjetura**, con la herramienta lista para que otros la comprueben.
- **Límite de aceptación:** Luis observa que un límite así debe sustentarse con ensayos mecánicos de perfiles con esas variaciones. El paper presentará el cálculo como evidencia para revisar las tolerancias, al estilo de las "tolerancias esenciales" de EN 1090-2, y **propondrá ensayos** de columna corta (stub column) como confirmación. No fijará un límite propio.

### Mediciones publicadas de perfiles reales (evidencia pública del "sesgo"; 17:55)
- **Zhao & Schafer** (CCFSS 2016, core.ac.uk/download/229107251.pdf; y SSRC 2017, aisc.org) escanearon con láser C de EE. UU. (362S162-68 y 600S137-54; 14 de cada uno en SSRC 2017). Las medias **se apartan del nominal de forma sistemática**:
  - radios de esquina **+29 % a +95 %**;
  - ángulos ala-labio **≈ 10–16° por debajo de 90°**, mucho más que los ±2° de la INEN;
  - en el 600S, alas **−4 % a −7 %** y labios **+3 % a +7 %**;
  - en el 362S, alma **+2,5 %**.
  - El espesor no se midió.
- **Zeinoddini & Schafer** (revista; ficha en structurae.net) midieron variaciones dimensionales e imperfecciones globales, y sus datos se usaron para endurecer tolerancias en EE. UU. (pendiente leer el texto completo).
- **Lectura:** el sesgo sistemático existe en la producción real, al menos en EE. UU., aunque no siempre en la dirección desfavorable (labios largos ayudan; radios grandes perjudican).
- **Colega de Luis:** en las plantas, los rodillos se ajustan por prueba y error, y su desgaste hace derivar las medidas hasta el mantenimiento. Es un **mecanismo concreto de sesgo** que avanza en una sola dirección, coherente con la hipótesis B7.
- **Siguiente paso posible:** un escenario con los sesgos publicados (radio +60 %, labio cerrado 10°, ala −6 %, labio +5 %) aplicado al catálogo INEN con el modelo de F2.

### F7 — sesgos medidos y publicados aplicados al catálogo INEN (run 48182153919; `results/f7/actions`)
**Escenarios** (`scripts/f7_sesgo_publicado.py`; valores de Zhao & Schafer 2016/2017; espesor nominal porque no se midió):
- **A, tipo 600S:** alas −5,8 %, labios +4 %, radios +14 %, ala-alma −2,1°, ala-labio −11°.
- **B, tipo 362S:** alma +2,5 %, alas +1,2 %, labios +1 %, radios +78 %, ala-alma +2,4°, ala-labio −8,5°.

**Resultados** (perfiles donde controla el distorsional; Pnd relativo, mínimo / mediana / máximo):

| Carga | Escenario A | Escenario B |
|---|---|---|
| Compresión (68) | 0,993 / 1,009 / 1,036 | 1,005 / 1,015 / 1,061 |
| Flexión (17) | 0,974 / 0,997 / 1,004 | 1,017 / 1,026 / 1,053 |

**Por qué los sesgos medidos casi no dañan:**
- El **labio cerrado hacia adentro** (unos 10°) **sube** Pcrd (mediana de 3 a 9 %, hasta 21 %) y compensa los radios grandes y las alas cortas.
- En flexión con el escenario A, la pérdida viene de My (alas cortas: My −3 a −6 %), no del pandeo.

**Conclusión revisada (B7):**
- Los sesgos geométricos que se han medido en producción real (EE. UU.) **no** van en la dirección dañina para el distorsional.
- La variable que más daña, el **espesor**, **no** aparece en esas mediciones públicas. Por eso el riesgo práctico se concentra en un posible **sesgo del espesor**, que se controla midiendo el espesor del metal base (BMT) por lote.
- Esto sigue siendo conjetura (sin datos de espesor), pero ahora es más precisa.
- El mecanismo que describe la colega de Luis (desgaste de rodillos) afecta sobre todo a radios, ángulos y anchos. Según F7, sus efectos son moderados y a veces favorables.

### Auditoría de Gemini (18:35) y respuesta
- **Veredicto:** 14 correctas, 7 dudosas y 1 incorrecta, de 22 afirmaciones.
  - **Incorrecta (B1):** el conteo era 69/88, no 68. Un filtro Pnd/Py < 0,999 excluía G150x50x20x4.
  - **Confirmado por Gemini:** novedad (no existe un estudio equivalente) y privacidad (ningún dato de empresa en el repo). Reprodujo las validaciones y una corrida de F2 dígito a dígito.
- **Respuesta:**
  - todo aceptado (`RESPUESTA-AUDITORIA.md`);
  - las cifras resumen se recalculan con un solo criterio en `scripts/resumen_estadisticas.py` → `results/resumen.json`;
  - `REVIEW.md`, el borrador y la figura quedaron corregidos.
- **Cambios de números:** 68 → 69 perfiles; R = 3e hasta 0,960; 67/69 pierden más del 10 %. La esquina (0,841–0,920; media 0,873) y el Monte Carlo no cambian.

### Paper en español e inglés (20:10–20:30)
- `papers/pandeo-distorsional-inen1623/paper.es.tex` y `paper.tex`, con sus PDF de 8 páginas y fecha 8 de diciembre de 2026.
- Incorporan las correcciones de la auditoría, las conclusiones, la sección de uso de IA y las referencias. Los títulos, autores y DOI se verificaron en Crossref; las fuentes sin DOI, en la página original.
- Falta subirlo a Zenodo (lo hace Luis) y agregar el DOI.
