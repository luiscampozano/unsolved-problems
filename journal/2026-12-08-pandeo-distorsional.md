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
