# Diario — Complementariedad hidrológica entre vertientes (Ecuador)

**Autor del proyecto:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090)
**Asistente:** Claude (Anthropic)
**Carpeta de código:** `problems/hydro-complementarity-ecuador/`
**Horas:** hora de Ecuador (UTC−5)

---

## Sesión 1 — 2026-12-10 (≈ 13:00–15:30): disección, literatura y hoja de ruta

**En esta sesión no se calculó nada.** Solo se leyó, se ordenó el problema y se planificó.
Las cifras que aparecen abajo **no son nuestras**: cada una dice de qué fuente viene.

### Regla de privacidad (recordatorio)
- El modelo, la calibración y los "cerebros" de DataLab Ec y de los simuladores (embalse Mazar y sistema eléctrico) **no se leyeron, copiaron ni usaron**.
- Este trabajo se arma de cero, con datos públicos y métodos documentados aquí.
- Los informes de auditoría de Luis a empresas tampoco se usan.

---

## 1. Disección del problema en lenguaje sencillo

### 1.1 Cómo está armado el parque de generación

Piensa en el sistema eléctrico como una **planta con varias líneas de producción** que tienen que entregar, minuto a minuto, exactamente lo que piden los clientes (la *demanda*).

**Central de pasada** (*run-of-river*)
- Una hidroeléctrica casi sin embalse: turbina el agua que llega en el momento.
- Es como una línea que trabaja "a pedido del proveedor": si el río trae poco, produce poco, y no tiene bodega.
- Ejemplos: Coca Codo Sinclair (1.500 MW, la más grande), Agoyán, San Francisco, Sopladora, Minas San Francisco, Delsitanisagua, Toachi-Pilatón.

**Central de embalse**
- Tiene un lago detrás de la presa que funciona como **bodega de materia prima**: guarda agua de los meses lluviosos para los secos.
- **Mazar** es el embalse grande del complejo Paute. Aguas abajo, Paute-Molino tiene el embalse Amaluza, que es pequeño.
- En la vertiente del Pacífico, **Daule-Peripa** (central Marcel Laniado, 213 MW) tiene unos 6.000 millones de m³ (dato de Sterl et al. 2026). Es el embalse más grande del país, pero su central es pequeña.

**Complejo Paute**
- Es una **cascada** (*cascade*): una central aguas abajo de la otra, que reusa la misma agua.
- Orden: Mazar → Paute-Molino → Sopladora.

**Térmicas**
- Queman diésel, búnker o gas.
- Son la "línea de respaldo" cara y contaminante. Muchas son viejas y no siempre están disponibles.

**Interconexiones**
- Hay líneas con Colombia y con Perú, que funcionan como **comprar a otra planta** cuando a ti te falta.
- Colombia también depende del agua, y en sequía regional deja de vender. Eso pasó el 30 de septiembre de 2024.
- El enlace grande de 1.000 MW con Perú está planificado, no terminado (Sterl et al. 2026, ref. 54).

**Las dos vertientes**
- Los Andes parten el país en dos. Los ríos del lado oriental van al Amazonas; los del lado occidental van al Pacífico.
- **Estiaje** (*dry season*, la temporada de poco caudal) en la vertiente amazónica: aproximadamente de **octubre a marzo**. Carvajal et al. (2017) la definen como oct–feb.
- En la vertiente del Pacífico, la lluvia fuerte cae de enero a mayo.

### 1.2 Qué es la complementariedad hidrológica y cómo se mide

**Complementariedad**
- Es que cuando un río baja, el otro suba.
- Analogía: dos proveedores de la misma materia prima con temporadas de cosecha distintas. Si uno cosecha en marzo y el otro en septiembre, tu bodega nunca se vacía.

Formas de medirla (todas con datos mensuales de caudal o de energía):

| Medida | Qué es | Cómo se lee |
|---|---|---|
| **Correlación de Pearson** | Qué tanto se mueven juntas dos series (de −1 a +1). | −1: perfectamente opuestas (complementarias). +1: suben y bajan juntas. |
| **Correlación de Spearman** | Lo mismo, pero con rangos (ordena de menor a mayor). | Menos sensible a meses extremos. |
| **Correlación de anomalías** | Correlación después de quitar el ciclo estacional promedio. | Distingue dos cosas: "son opuestas por temporada" (lo esperado) y "en un año malo, ¿ambas fallan juntas?" (lo que importa para la seguridad). |
| **Índice de Beluco** | Combina tres cosas: desfase entre los picos, diferencia entre máximos y mínimos, y diferencia de amplitudes. | Va de 0 (nada complementarias) a 1 (perfectas). |
| **Complementariedad temporal total κt** (Canales et al., 2020) | Versión del índice de Beluco para series largas, año por año. | Revisado en Jurasz et al. (2020). |
| **Coeficiente de estabilidad Cstab** (Sterl et al., 2018) | Cuánto se reduce la variabilidad cuando sumas las fuentes. | Si la mezcla es más pareja que cada fuente por separado, hay complementariedad útil. |
| **Energía firme** (*firm energy*) | La energía que el sistema puede garantizar incluso en el peor período seco registrado. | Es la "capacidad garantizada" de la planta, no la promedio. |
| **Potencia garantizada P90/P95** | La potencia que se supera el 90 % o el 95 % del tiempo. | Igual idea, en MW. |
| **LOLE** (*loss of load expectation*) | Número esperado de horas o días al año en que no alcanza la generación para la demanda. | Es la "tasa de pedidos no despachados". |

**Clave:** una correlación estacional negativa **no garantiza** nada en un año seco. Lo que importa es si las **sequías** de ambas vertientes ocurren a la vez. Esa es la pregunta 2 de Luis.

### 1.3 Qué pasó en 2024 y por qué importa

- **2023:** el río Paute trajo poco caudal y el embalse del complejo bajó (Sterl et al. 2026).
- **2024:** fue todavía más seco. Según Sterl et al. (2026, Fig. 2), **la complementariedad estacional Amazonía–Pacífico desapareció en el sur del país**: el Jubones (Pacífico) también se secó.
- **Julio de 2024:** CENACE reportó caudales mínimos históricos en Mazar y Minas San Francisco (El Mercurio, 15-08-2024).
- **Sept–dic 2024:** hubo apagones de hasta 12–14 horas diarias.
- **Déficit:** Sterl et al. (2026) estiman un déficit de capacidad de **1.210 MW** a fines de 2024. La cifra oficial que citan es 1.298 MW.
- **Confiabilidad:** Energies (2025) reporta una LOLE de más de 90 días en 2024.
- **Por qué importa:** el argumento "el Pacífico compensa al Amazonas" sirvió de tranquilizante y **falló justo cuando más se necesitaba**. Además, hoy (oct–dic 2026) el país vuelve a tener estiaje en Paute y un El Niño en curso (Primicias, oct–dic 2026). La pregunta es actual.

### 1.4 Diagrama del flujo

```mermaid
flowchart LR
    A[Lluvia<br/>ERA5-Land · CHIRPS · INAMHI] --> B[Caudal por cuenca<br/>CENACE afluentes · GloFAS]
    E[ENSO<br/>ONI · Niño 1+2 · Modoki] -.influye.-> A
    B --> C[Energía por central<br/>curva caudal→MWh · embalse]
    C --> D[Déficit del sistema<br/>demanda − hidro − térmica − importación]
    D --> F[Capacidad complementaria<br/>solar · eólica · firme<br/>para una LOLE meta]
    G[Perfiles solar/eólico<br/>NASA POWER · GSA · GWA · ERA5] --> F
    C -.validar contra.-> H[(Energía mensual<br/>publicada por CENACE)]
```

---

## 2. Revisión de literatura (fuentes verificadas)

**Leído completo** = abrí y leí el texto entero. **Resumen/página** = solo resumen, página del editor o metadatos (Crossref).

### 2.1 Ecuador: hidroeléctricas, estiaje y 2024

1. **Sterl, Pineda, Mast, Rodríguez, Muñoz, Thiery (2026)**. *Variable renewables fortify Ecuador's power system against recurrences of drought-driven energy crises.* Nature Water 4(5). doi:10.1038/s44221-026-00617-w. Acceso abierto: PMC13197224. **Leído completo** (XML de Europe PMC).
   - **Qué hace:** usa el modelo abierto REVUB para hibridar el complejo Paute con solar y eólica.
   - **Datos:** caudales de CELEC para Paute y Jubones; para las otras centrales, informes anuales de CENACE 2012–2024. Perfiles solares y eólicos del dataset MSR (Global Solar Atlas + Global Wind Atlas + ERA5). Período de referencia 2011–2024.
   - **Resultados:**
     - escenarios de 367 MW solo solar (S2), 270 MW solar + 270 MW eólica (S3) y 613 + 613 MW (S4);
     - los meses críticos de 2024 bajan de ocho a menos;
     - el déficit de capacidad baja de 1.210 a 580 MW (−52 %) y el de energía de 200 a 20 GWh (−90 %) con hibridación y operación prudente;
     - acuñan el término "**extreme-year synergy**".
   - **Lo que dice de nuestra pregunta:**
     - la complementariedad Amazonía–Pacífico existe en años normales (picos desfasados varios meses);
     - en 2024 desapareció en el sur, pero solo lo **muestra con una figura** (Paute vs Jubones);
     - no calcula índices multi-cuenca ni probabilidad de co-ocurrencia de sequías;
     - modela todo con la flota de 2024 y solo hibrida Paute;
     - Marcel Laniado se modela con S1; las centrales de pasada turbinan todo lo que llega; Toachi-Pilatón no se modela.
   - **Insumos públicos:** Zenodo doi:10.5281/zenodo.18268875 (CC-BY 4.0), con caudales de Paute, Minas SF, Coca Codo, Delsitanisagua, Daule-Peripa y Agoyán; batimetría; carga; factores de planta solar y eólico.
   - **Consecuencia para nosotros:** la pregunta 3 (cuánta solar/eólica para 2024) **ya está bastante respondida para Paute**. No debemos repetirla. Nuestra novedad debe estar en otro lado (ver sección 3).
2. **Carvajal, Anandarajah, Mulugetta, Dessens (2017)**. Climatic Change 144:611–624. doi:10.1007/s10584-017-2055-4. **Leído completo** (PDF de UCL).
   - **Qué hace:** 10 estaciones en 6 ríos de ambas vertientes; caudales mensuales de CENACE 1971–2000; clima CRU TS; escenarios de cambio climático.
   - **Resultado:** Paute y Agoyán mantienen producción en un escenario seco de −1 desviación estándar gracias al almacenamiento.
   - **Lo que no hace:** no calcula complementariedad entre vertientes.
3. **Carvajal & Li (2019)**. *Challenges for hydropower-based nationally determined contributions: a case study for Ecuador.* Climate Policy. **Leído completo** (PDF de UCL).
   - La participación hidro en 2050 varía entre 53 % y 81 % según el clima.
   - *Pendiente:* confirmar el DOI en Crossref.
4. **Quishpe-Vásquez et al. (2019)**. Int. J. Climatol. 39:3895–3914. doi:10.1002/joc.6047. **Resumen/página.**
   - 45 estaciones hidrológicas, 1979–2015.
   - La temperatura del mar del Pacífico y ENSO modulan los caudales estacionales.
   - El Niño Modoki pesa en feb–abr; el El Niño canónico pesa en jun–ago.
   - Es la base para la pregunta 2, pero **no** está planteada para energía ni para co-ocurrencia de sequías.
5. **Guamán, Benalcázar, Córdova-García, Torres (2025)** (ESPOL). Energy Conversion and Management: X 28:101297. doi:10.1016/j.ecmx.2025.101297. **Resumen/página.**
   - Factores de disponibilidad hidro con Monte Carlo y expansión 2025–2040 con un modelo de 24 barras.
   - La ruta 100 % renovable sale de menor costo y con menos energía no servida.
6. **Energies (2025)**. *Reliability assessment of Ecuador's power system.* doi:10.3390/en18123059. **Resumen/página.**
   - Hidro fue 67,4 % de la mezcla en 2024; LOLE de más de 90 días en 2024; la interconexión con Colombia fue clave.
7. **Sustainability (2026)**. Modelo LEAP de la crisis 2023–2024. doi:10.3390/su18042112. **Resumen/página.** Déficit de unos 1.200 MW.
8. **Tapia, Heinemann, Ballari, Zondervan (2022)**. Renewable Energy 189:1176–1193 (versión abierta en ris.utwente.nl). **Resumen/página.**
   - Sinergias solar/eólica–hidro en Ecuador: 22 subregiones solares y 10 eólicas; datos 1998–2018.
   - Reportan "fuerte complementariedad espacio-temporal" con el recurso hídrico.
   - La tesis doctoral (Bremen) existe, pero su PDF está bloqueado desde mi entorno.
9. **Campo-Carrera, Cedeño-Villarroel et al.** Sistema de apoyo a decisiones del río Guayas / Daule-Peripa, revista Tecnología y Ciencias del Agua (revistatyca.org.mx). **Resumen/página.** Modelo hidrológico horario calibrado 2019–2021; Nash-Sutcliffe de 0,62 (diario) en Daule-Peripa.
10. **Plan Maestro de Electricidad 2023–2032** (MEM, publicado en agosto de 2024).
    - Capacidad de 8.247 a 15.651 MW al 2032; 37 centrales.
    - **No leído aún** en la parte de supuestos sobre la vertiente del Pacífico. Solo vi un resumen y la ubicación del capítulo 1.
    - **Pendiente para la sesión 2.**
11. **Prensa, como contexto y no como dato:**
    - Primicias (2026): los El Niño de 1991-92, 2009-10, 2015-16 y 2023-24 trajeron estiaje al Austro.
    - El Mercurio (15-08-2024): mínimos históricos en Mazar y Minas SF.
    - Wikipedia "2024 Ecuador electricity crisis".

### 2.2 Brasil, Colombia y Latinoamérica

12. **Jurasz, Canales, Kies, Guezgouz, Beluco (2020)**. *A review on the complementarity of renewable energy sources.* Solar Energy 195:703–724. doi:10.1016/j.solener.2019.11.087. **Resumen/página.** Es el mapa de métricas (Pearson, Spearman, Beluco, κt, Cstab, etc.).
13. **Cantão et al. (2017)**. Renewable Energy 101:1215–1225. Mapas de correlación hidro–eólica en Brasil. **Resumen/página.** *Pendiente:* confirmar DOI.
14. **Complementariedad entre regiones hidro de Brasil** (SciELO, Braz. Arch. Biol. Technol.). Correlaciones de hasta −0,97 entre regiones. **Resumen/página.**
15. **Borba et al. (2023)**, TU Delft. Hidro + eólica marina para resiliencia a sequías en Brasil. **Resumen/página.**
16. **Paredes & Ramírez (2017)**, BID. Complementariedad hidro/renovables variables en Colombia. doi:10.18235/0012823. **Resumen/página.**
17. **Viviescas et al. (2019)**. Renewable and Sustainable Energy Reviews 113. Complementariedad en Latinoamérica. Monografía BID doi:10.18235/0012825. **Resumen/página.**

### 2.3 Datos globales: qué tan buenos son en los Andes

18. **GloFAS-ERA5** (Harrigan et al. 2020; verificación v5 de ECMWF): caudales diarios a 0,05° desde 1979.
    - Su desempeño **varía mucho entre cuencas** y depende sobre todo de la calidad de la lluvia del reanálisis (Li et al. 2026, HESS 30:6115).
    - No encontré todavía una evaluación específica en cuencas ecuatorianas.
    - **Tendremos que validarlo nosotros** contra los caudales de CENACE.
19. **ERA5 en la sierra.** En el proyecto de corrosividad vimos que ERA5 es más húmedo en la sierra. Es un sesgo esperado también para la lluvia. *Pendiente:* conseguir una referencia publicada para los Andes ecuatorianos.

### 2.4 Qué está hecho y qué no (estado del arte)

| Pregunta | ¿Hecho por otros? | Hueco que queda |
|---|---|---|
| ¿Son opuestas en temporada las dos vertientes? | **Sí, cualitativamente** (Sterl 2026; Quishpe-Vásquez 2019). | No hay **índices numéricos multi-cuenca** publicados (correlación de anomalías, κt, Cstab) para las cuencas con centrales. |
| ¿Se secan a la vez en años malos? | **Parcial:** una figura de 2024 para Paute vs Jubones (Sterl 2026); vínculos ENSO–caudal (Quishpe-Vásquez 2019). | **Probabilidad de co-ocurrencia** de sequías entre cuencas con energía, condicionada a ENSO (ONI, Niño 1+2, Modoki), con series de unos 40 años. |
| ¿Cuánta solar/eólica para un año como 2024? | **Sí, para Paute** (Sterl 2026, unos 500 MW de cada una); Tapia 2022 mapea zonas complementarias. | **Sistema completo**, con una **meta de confiabilidad** (LOLE) y **muchos años secos** (no solo 2024), además de las zonas que mejor complementan a toda la hidro amazónica (incluido Coca Codo). |
| ¿Reproduce alguien la energía publicada por CENACE con datos abiertos? | REVUB reproduce Paute contra CELEC. | Ninguna **reconstrucción abierta por central** validada contra la energía mensual publicada por CENACE. |
| ¿Qué supone el Plan Maestro de la vertiente del Pacífico? | — | **Por leer** (sesión 2). |

---

## 3. Subproblemas candidatos

| # | Subproblema | Qué sería nuevo | Datos | ¿Bastan los públicos? | Prob. de éxito |
|---|---|---|---|---|---|
| **SP1** | **"Gemelo público" de la energía mensual por central**: reconstruir la energía mensual de cada hidroeléctrica grande a partir del caudal publicado, y validarla contra la energía publicada por CENACE. | Primera reconstrucción abierta, reproducible y validada por central. Es la base de todo lo demás. | Informes anuales CENACE 2012–2024 (caudal medio mensual y producción por central); insumos REVUB en Zenodo. | Sí, si los informes traen tablas mensuales. Hay que extraerlas de PDF. | **Alta (≈ 80 %)** |
| **SP2** | **Complementariedad Amazonía–Pacífico medida con datos**: índices por pares de cuencas (Paute, Coca, Pastaza, Zamora vs Daule, Jubones, Toachi), por mes y en años secos, en caudal y en energía. | Primeros índices numéricos multi-cuenca con intervalo de confianza; separa "opuestas por temporada" de "fallan juntas". | SP1 + GloFAS (vía API Open-Meteo Flood, sin clave) 1984–2025 corregido contra CENACE; ERA5-Land y CHIRPS como control. | Sí; el riesgo es la calidad de GloFAS en cuencas andinas pequeñas. | **Media-alta (≈ 70 %)** |
| **SP3** | **¿Se secan juntas? Sequías y ENSO**: índice de sequía de caudal por cuenca, probabilidad conjunta, y su dependencia de ONI, Niño 1+2 y Modoki. | Probabilidad cuantificada de "año seco simultáneo" y cuánto la sube cada tipo de El Niño. Responde directo a la pregunta 2. | SP2 + índices NOAA. | Sí. | **Media (≈ 65 %)** |
| **SP4** | **Capacidad complementaria a escala de sistema**: cuánta solar, eólica u otra firme para una LOLE meta en años secos tipo 2024 (y peores), y en qué zonas. | A diferencia de Sterl 2026: todo el sistema (no solo Paute), muchos años secos y meta de confiabilidad explícita. | SP1–SP3 + demanda horaria CENACE + NASA POWER, GSA, GWA, ERA5 o el dataset MSR de Zenodo. | Mayormente; la demanda horaria pública puede ser limitada. | **Media (≈ 50 %)** |
| SP5 | **Daule-Peripa como bodega estacional**: cuánta energía firme podría mover Marcel Laniado hacia el estiaje amazónico. | Cuantificaría la "compensación" real que sí puede dar el Pacífico. | Niveles y caudales de Daule-Peripa; reglas de operación (riego y agua potable). | Dudoso: la operación multipropósito no es pública. | Baja (≈ 40 %) |

---

## 4. Recomendación: qué atacar primero

**Primero SP1**, como "puerta de calidad". Es justo lo que pidió Luis: *reproducir la energía mensual publicada por CENACE antes de extrapolar.*

- Si no podemos reproducir lo que ya pasó, ningún "año seco hipotético" merece confianza.
- Es como **calibrar el instrumento antes de medir**.

**Luego SP2 + SP3 juntos.** Son el corazón del paper y responden las preguntas 1 y 2. Esa es la parte donde la literatura deja el hueco más claro.

**SP4 queda como segunda etapa**, y solo si SP1–SP3 salen bien. Debe diferenciarse explícitamente de Sterl 2026 y usar sus insumos abiertos como punto de comparación.

---

## 5. Hoja de ruta (fases, criterio de "hecho" y tiempos)

Tiempos estimados: **horas de sesión de Claude** y **horas-máquina de GitHub Actions**. Tope de 8 máquinas a la vez para este problema.

| Fase | Qué se hace | Criterio de "hecho" | Claude | Actions |
|---|---|---|---|---|
| **F0** Inventario y descarga | Bajar al repo: informes anuales CENACE 2012–2024 (PDF), insumos REVUB (Zenodo), ONI y Niño 1+2 (NOAA), GloFAS por toma de central (Open-Meteo Flood). El sitio de CENACE no responde desde mi entorno, así que la descarga corre en Actions. | Cada archivo con URL, fecha de descarga y hash en `data/FUENTES.md`. | 2–3 h | ≈ 1 h (1–2 máquinas) |
| **F1** Digitalizar tablas | Extraer de los PDF el caudal medio mensual y la producción mensual por central (pdfplumber o camelot). | Las sumas por central cuadran con los totales del propio informe (error < 0,5 %); cada número de tabla tiene su página de origen. | 4–6 h | < 1 h |
| **F2** Gemelo público (SP1) | Curva caudal→energía por central (física simple ρ·g·Q·H·η con tope de turbinado, más el embalse en Paute y Daule). Se calibra con 2012–2019 y se valida con 2020–2024 **sin tocar**. | Error mensual mediano < 10 % y anual < 5 % en los años de validación, en las centrales que suman ≥ 80 % de la energía hidro. Los meses con salidas forzadas (p. ej. erosión en Coca Codo) se marcan, no se esconden. | 4–6 h | 1–2 h |
| **F3** Series largas | GloFAS 1984–2025 en cada toma, con corrección de sesgo por cuantiles contra los caudales de CENACE; contraste con ERA5-Land y CHIRPS. | KGE mensual ≥ 0,5 en validación en la mayoría de las tomas; donde no se cumpla, esa cuenca se excluye de las estadísticas largas. | 5–7 h | 8 máquinas × ≈ 0,5 h |
| **F4** Complementariedad, sequías y ENSO (SP2 + SP3) | Índices (Pearson y Spearman de anomalías, κt, Cstab), índice de sequía por cuenca, probabilidad conjunta, condicionamiento a ENSO. | Cada número con intervalo de confianza por bootstrap y su script; los resultados con datos observados (2012–2024) y con series largas se reportan por separado. | 4–6 h | 1–2 h |
| **F5** Capacidad complementaria (SP4, opcional) | Balance horario con perfiles solar y eólico por zona; Monte Carlo sobre unos 40 años hidrológicos; LOLE meta. | Reproduce el orden de magnitud del déficit de 2024 (≈ 1.200 MW) antes de dimensionar; se compara con los escenarios de Sterl 2026. | 6–8 h | 8 máquinas × 1–2 h |
| **F6** Guía de auditoría, revisión y paper | REVIEW.md, guía para Gemini Hydrogen, respuesta a la auditoría, paper ES/EN en LaTeX. | Gemini audita y todo hallazgo queda respondido; los PDF compilan sin advertencias. | 6–8 h | < 1 h |

**Total estimado:** unas **31–44 h de Claude** y unas **15–30 horas-máquina** de Actions, sin pasar nunca de 8 máquinas simultáneas. Sin F5 baja a unas 25–36 h de Claude.

Oracle no hace falta por ahora: todo cabe en Actions.

---

## 6. Recursos

**Datos y fuentes**

| Dato | Fuente | Formato | ¿Digitalizar PDF? |
|---|---|---|---|
| Caudal y producción mensual por central 2012–2024 | CENACE, informes anuales (cenace.gob.ec/biblioteca) | PDF | **Sí** |
| Caudales de 6 centrales 2011–2024 (Paute, Minas SF, Coca Codo, Delsitanisagua, Daule-Peripa, Agoyán), batimetría, carga, factores de planta solar/eólica | Zenodo 10.5281/zenodo.18268875 (Sterl, CC-BY 4.0) | XLSX | No |
| Caudal diario 1984–2025 | GloFAS v4 vía API Open-Meteo Flood (sin clave) o EWDS de Copernicus | JSON / NetCDF | No |
| Lluvia | ERA5-Land (Open-Meteo), CHIRPS (UCSB), anuarios INAMHI | NetCDF / JSON / PDF | INAMHI: sí, si hace falta |
| ENSO | NOAA ONI, Niño 1+2 (ERSSTv5), índice Modoki (JAMSTEC) | TXT | No |
| Solar y eólica | NASA POWER, Global Solar Atlas, Global Wind Atlas, ERA5; dataset MSR (Zenodo 10.5281/zenodo.10650822) | CSV / GeoTIFF / RAR | No |
| Supuestos de planificación | Plan Maestro de Electricidad 2023–2032 | PDF | Solo leer |

**Herramientas:** Python (numpy, pandas, scipy, xarray, pdfplumber o camelot, matplotlib) y GitHub Actions con el mismo patrón de 8 shards que en corrosividad.

**Lo que Claude necesita de Luis:** nada obligatorio por ahora. Si el sitio de CENACE también bloquea a GitHub Actions, Claude pediría que Luis baje a mano los informes anuales (son públicos) y los suba.

---

## 7. Riesgos y plan B

| Riesgo | Efecto | Plan B |
|---|---|---|
| Series de caudal cortas (CENACE en línea solo desde unos 2012) | Pocos años secos para estadística | Extender con GloFAS corregido (F3), reportado aparte. Carvajal 2017 cita caudales CENACE desde 1971: buscar si hay informes viejos públicos. |
| Informes solo en PDF, con formato que cambia de un año a otro | Digitalización lenta | Extracción semiautomática más un control de sumas; insumos REVUB como respaldo para 6 centrales. |
| Algunos años solo traen el caudal medio anual (lo advierte Sterl 2026) | Huecos mensuales | Marcar los años; no rellenarlos para los índices observados; usar GloFAS solo como serie larga separada. |
| Cambios en el parque (Sopladora 2016, Coca Codo 2016, Minas SF y Delsitanisagua 2019, Toachi 2025) | Comparaciones injustas entre años | Trabajar en **caudal** (no cambia con el parque) y en energía con "parque fijo 2024". |
| Salidas forzadas (erosión del Coca, sedimentos) | Energía baja que no es sequía | Excluir esos meses del ajuste caudal→energía y documentarlos. |
| Sesgo húmedo de ERA5 y GloFAS en la sierra | Caudales simulados inflados | Corregir contra caudal observado; nunca usar GloFAS sin corregir para conclusiones. |
| cenace.gob.ec inaccesible por TLS desde el sandbox | No se puede descargar aquí | Descargar desde Actions; si falla, pedirle los PDF a Luis. |
| Que SP2–SP3 confirmen lo que ya mostró Sterl | Novedad menor | Novedad en la **cuantificación** (probabilidades, intervalos, multi-cuenca, ENSO por tipo), que nadie publicó. |

---

## 8. Calculado / supuesto / hipotético (al cierre de la sesión 1)

- **Calculado por nosotros:** nada todavía.
- **Supuesto:**
  - que los informes anuales de CENACE traen caudal y producción mensual por central (Sterl 2026 dice que sí, con huecos);
  - que GloFAS corregido sirve para extender las series.
- **Hipotético:**
  - que la complementariedad estacional se rompe en años El Niño de tipo "Pacífico central";
  - que Daule-Peripa podría aportar energía firme en el estiaje amazónico.

## 9. Próximos pasos (sesión 2, cuando Luis apruebe)

1. Leer los supuestos del Plan Maestro sobre la vertiente del Pacífico.
2. F0: workflow de descarga (CENACE, Zenodo, NOAA, Open-Meteo Flood).
3. F1: digitalizar el informe CENACE 2024 como piloto.

---

## Sesión 2 — 2026-12-10 (15:34–19:35): datos públicos, digitalización, gemelo, series largas e índices

Luis aprobó la hoja de ruta y dio 4 horas. Se hizo F0, F1 y un piloto de F2.

### Plan Maestro (pendiente de la sesión 1)
- **PME 2023–2032, capítulo 1** (leído completo; PDF alojado por Teleamazonas):
  - **no** afirma de forma explícita que la vertiente del Pacífico compense a la amazónica;
  - menciona un estudio de CELEC (2017) de "potencial eólico **complementario**" al estiaje hidroeléctrico: unos 500 MW en la Costa y algunos sitios de la Sierra;
  - pide 400 MW de "generación firme" térmica desde octubre de 2024 y otros 300 MW desde octubre de 2025.
- **PME anterior, capítulo 4** (recursosyenergia.gob.ec; leído por WebFetch, solo la primera mitad):
  - modela la hidrología con SDDP/OPTGEN y unos 100 escenarios hidrológicos equiprobables;
  - exige un 10 % de reserva de energía en hidrología seca (90 % de probabilidad de excedencia).
- **Los capítulos 2–4 del PME 2023–2032** no están disponibles para descarga (HTTP 403). Queda pendiente.
- **CENACE sí lo afirma**, en el Informe Anual 2024 (pp. 72–73, junto a la Figura 1.31): "*se puede apreciar la cuasi complementariedad existente entre las vertientes oriental y occidental*". **Esa es la afirmación oficial que vamos a poner a prueba.**

### F0 — Descarga (hecho)
- `scripts/f0_descargar.py` y el workflow `.github/workflows/complementariedad-hidrologica.yml` (1 máquina).
- **Zenodo** 10.5281/zenodo.18268875 (insumos REVUB de Sterl 2026, CC-BY 4.0): 6 archivos en `data/raw/zenodo_revub/`.
- **NOAA:** ONI y Niño 1+2 en `data/raw/noaa/`.
- **CENACE:**
  - la biblioteca lista 2.506 documentos; se bajaron los **52** con título "Informe Anual" o "Informe Operativo Anual" (2012–2025);
  - 4 de ellos resultaron páginas HTML con extensión .pdf y no PDF; no se usan;
  - los PDF están en el **Release `datos-cenace`** del repo (fuera de git, por tamaño) y su texto (pdftotext) en `data/raw/cenace/txt/`;
  - URL, fecha y SHA-256 de cada archivo: `data/raw/registro.csv`;
  - desde mi entorno cenace.gob.ec no responde, pero desde GitHub Actions sí.

### F1 — Digitalización (hecho en parte)

| Script | Qué saca | Cobertura lograda |
|---|---|---|
| `f1a_revub_mensual.py` | Caudal mensual de 6 centrales, desde los insumos de Sterl | 2011–2024 |
| `f1b_cenace_caudales.py` | Caudal medio mensual afluente, desde los informes CENACE | 2012–2025 (ver huecos abajo) |
| `f1c_serie_maestra.py` | Serie única: CENACE primero; Sterl solo donde CENACE no publica y el año no es sintético | 13 series |
| `f1d_cenace_energia.py` | Energía neta anual por central (anexos) | 2018–2025, con huecos |
| `f1e_cenace_cotas.py` | Cota de fin de mes de 5 embalses | 2020, 2022–2024 |

**Validación v01** (`validacion/v01_revub_vs_cenace.py`): los caudales de Sterl coinciden con los que extrajimos de CENACE en **533 de 660 meses** (diferencia ≤ 0,5 %). Esto confirma que la extracción del PDF lee bien.
- Las diferencias pequeñas en Paute y Minas SF se explican porque Sterl usó datos de CELEC para esas dos centrales, no de CENACE.
- **Hallazgo verificable:** varios años de los insumos de Sterl son **sintéticos**, es decir, el patrón mensual medio reescalado. Sterl lo advierte en sus Métodos.
  - Años: Agoyán 2018; Coca Codo 2018, 2022, 2023 y 2024; Delsitanisagua 2019–2021. Detalle en `results/revub_anios_sinteticos.csv`.
  - Para 2018, 2022 y 2023, nuestra extracción del Informe Operativo Anual de CENACE trae los **meses reales**.
- **Huecos que quedan:**
  - caudal de Coca Codo en 2024 y 2025: CENACE solo lo muestra en un gráfico sin números, y en Sterl ese año es sintético;
  - Sopladora y Amaluza en algunos años;
  - energía por central incompleta antes de 2021;
  - cotas solo para 2020 y 2022–2024.

### Figura 01 (descriptiva, no es un resultado)
- **Qué muestra** (`results/fig01_caudales_2023_2025.png`): caudal mensual de 2023–2025 frente al "normal" del mismo mes (promedio 2012–2022).
- **Lo que se ve en los datos publicados:**
  - en 2024, las centrales amazónicas bajaron a entre el 58 % y el 76 % de lo normal (media anual);
  - **Daule-Peripa, en el Pacífico, sí tuvo agua (108 % de lo normal)**, pero **Minas San Francisco, en el Pacífico sur, cayó al 61 %**, igual que Paute (58 %). CENACE reporta lo mismo: Daule 1,00 y Mazar 0,52 frente a su histórico 2011–2024.
- **Hipótesis para F4 (no calculada):**
  - la "compensación" falló por dos razones distintas: el Pacífico sur se secó junto con el Amazonas, y el Pacífico norte sí tuvo agua pero tiene poca capacidad instalada (Marcel Laniado tiene 213 MW);
  - hay que separar "falta de agua" de "falta de turbinas".

### F2 piloto — gemelo anual (hecho; **NO pasa la puerta**)
- **Modelo** (`scripts/f2_gemelo_anual.py`): E = c · Σ min(Q, Q_turbinas) · horas. Hay un solo parámetro c por central, calibrado hasta 2022 y validado en 2023–2025 sin tocarlo.
- **Resultado en validación:** n = 16; error anual mediano de **13,7 %**; máximo de 33,7 %. **El criterio de "hecho" es < 5 %: no se cumple.**

| Central | Errores de validación | Comentario |
|---|---|---|
| Agoyán | −8 %, −4 %, −8 % | El mejor caso |
| Marcel Laniado | 2023: +34 % | Probablemente vertimiento con caudales de 5× lo normal |
| Complejo Paute | 2024: −25 % | — |
| Coca Codo Sinclair | 2023: −17 % | 2021–2022 tuvieron salidas forzadas por erosión y sedimentos, que contaminan la calibración |

- **Diagnóstico v02** (`validacion/v02_diagnostico_almacenamiento.py`): el cambio de volumen del embalse Mazar entre diciembres explica solo unos ±200 GWh. **El almacenamiento anual no explica el error de Paute.**
  - Usa supuestos marcados como tales: las curvas volumen–nivel de Sterl y las cotas máximas de 2.153 msnm (Mazar) y 85 msnm (Daule), ambas por verificar.
- **Causas probables, por probar en la sesión 3:**
  1. mezcla de energía neta y bruta entre tablas de distintos años;
  2. pocos años de calibración (2 a 5 por central);
  3. indisponibilidades (mantenimiento, erosión) que no son sequía;
  4. tope de turbinas y vertimiento en las centrales con embalse.
- **Disciplina:** no se ajustó el modelo después de ver la validación. Cualquier cambio (p. ej. ponerle tope de turbinas a Marcel) se declara aquí **antes** de correrlo y se valida con años que no se hayan usado.

### Calculado / supuesto / hipotético (al cierre de la sesión 2)
- **Calculado (con script):**
  - extracción de caudales, energía y cotas;
  - v01 (533/660 meses coinciden);
  - años sintéticos de REVUB;
  - figura 01;
  - error del gemelo F2 (13,7 % de mediana);
  - diagnóstico de almacenamiento v02.
- **Supuesto:** las curvas volumen–nivel y las cotas máximas de v02; que la última columna de los anexos es la energía anual neta.
- **Hipotético:** que la compensación falló por "Pacífico sur seco + Pacífico norte con poca capacidad".

### Próximos pasos (sesión 3)
1. Unificar energía **bruta** por central (tabla de factor de planta, años 2023–2025) y buscar las estadísticas de ARCERNNR/ARCONEL, que podrían traer energía mensual por central en tablas.
2. Conseguir el caudal de Coca Codo 2024–2025 (CELEC, reportes diarios de CENACE o, en último caso, GloFAS corregido).
3. Gemelo F2 v2, con los cambios declarados antes de correr: tope de turbinas en todas las centrales, exclusión de meses con indisponibilidad publicada y calibración solo con energía bruta.
4. Si F2 v2 pasa la puerta, F3 (series largas con GloFAS) y F4 (índices).

### Pre-registro del gemelo F2 v2 (escrito ANTES de correrlo; la hora exacta queda en el commit)
Cambios respecto de v1, decididos por razones físicas o de consistencia, no por el resultado:
1. **Una sola definición de energía:** solo la energía **neta** de los anexos de Producción (Parte 2/3). Se descartan los valores que venían de la tabla de factor de planta en MWh (bruta), como el de Delsitanisagua 2023.
2. **Tope de turbinas en todas las centrales,** incluidas las de embalse: Marcel Laniado 408 m³/s; Complejo Paute 200 m³/s (caudal de diseño de Paute-Molino, por donde pasa toda el agua del complejo). Los valores salen de los insumos públicos de Sterl 2026.
3. **Calibración y validación sin cambios:** calibración ≤ 2022; validación 2023, 2024 y 2025.
4. **No** se excluyen años por indisponibilidad: no hay una fuente anual homogénea de indisponibilidad por central. Queda como limitación.
Criterio de "hecho": igual que antes, error anual < 5 % en validación.

### F3 — cambio de regla de selección de celda GloFAS (declarado aquí; hora en el commit)
- **Qué pasó:** con la regla v1 (máximo KGE sin corregir), en **Paute natural** se eligió una celda en la **esquina** de la ventana (−2,825; −78,825), a unos 35 km de la presa. Es muy probable que esté en otra cuenca: el KGE sin corregir fue de 0,12 y la correlación de anomalías en calibración, 0,47.
- **Por qué falla:** el KGE sin corregir premia que la celda tenga una media parecida, no que siga el mismo ritmo que el río.
- **Regla v2 (física, no ajustada al resultado):**
  - entre las celdas con media entre 0,5× y 2× la observada, elegir la de **mayor correlación de Pearson mensual** en calibración;
  - se excluyen las celdas del borde de la ventana.
- **Aviso honesto:** ya había visto la validación de Paute con la regla v1 (KGE corregido 0,78; error en 2024 de +32 %). Para las otras seis centrales, la regla v2 se aplica sin haber visto su validación.

### Pre-registro F2 v3 (antes de correr; hora en el commit)
- **Igual que v2;** el único cambio es que se **agregan años de calibración** 2016–2017.
- Esos años salen de la tabla mensual "Producción hidroeléctrica neta por Unidad de Negocio" (`f1f_cenace_energia_un.py`):
  - Hidropaute → Complejo Paute;
  - Hidronación → Marcel Laniado;
  - Coca Codo → Coca Codo Sinclair.
- Hidroagoyán (Agoyán + San Francisco + Pucará) no entra, porque no separa centrales.
- Validación sin cambios: 2023–2025.

### Resultados F2 v2 y v3 (gemelo anual): siguen SIN pasar la puerta
| Versión | Cambio | Validación (n) | Error mediano | Máximo |
|---|---|---|---|---|
| Piloto | — | 16 | 13,7 % | 33,7 % |
| v2 | energía neta homogénea + tope de turbinas | 15 | 12,9 % | 33,2 % |
| v3 | v2 + calibración 2016–2017 (unidades de negocio) | 15 | 14,0 % | 39,3 % |

**Patrón encontrado:** cociente entre la energía publicada y la energía del modelo en el Complejo Paute.

| Año | 2016 | 2017 | 2018 | 2019 | 2021 | 2022 | 2023 | 2024 | 2025 |
|---|---|---|---|---|---|---|---|---|---|
| Cociente | 0,89 | 0,93 | 1,01 | 0,97 | 1,02 | 1,19 | 1,16 | 1,32 | 1,04 |

- El cociente **sube en los años secos (2022–2024)**. La central produce más energía por cada m³/s de afluente justo cuando hay poca agua.
- En San Francisco hay un salto de +15 % a +19 % desde 2023, que se mantiene en el año húmedo de 2025. Agoyán sube entre 4 % y 9 %.

**Hipótesis por probar** (próxima versión del gemelo, que se declarará antes de correrla):
1. **Embalse Mazar:** en 2022 la cota de diciembre cayó de 2.152 a 2.120 msnm; se turbinó agua guardada de años anteriores.
2. **Pérdidas en años húmedos:** con un modelo anual, el vertimiento de los meses de crecida queda escondido.
3. **Cambio de método** en el caudal publicado o rehabilitación de unidades (Agoyán y San Francisco desde 2023).

**Plan:** gemelo **mensual** con término de embalse (cotas 2017 y 2019–2025, ya extraídas) y validación mensual con la energía mensual por unidad de negocio 2016–2017 y por unidad generadora 2018–2020.

### F1 (continuación)
- **Cotas de fin de mes:** el extractor v2 reconoce 3 formatos de número (2 148,96; 2.148,96; 2,149.94) y tablas partidas entre páginas. Ya cubre 2017 y 2019–2025 para Mazar, Amaluza, Pisayambo, Daule-Peripa y Coca Codo.
- **Energía mensual por unidad de negocio** (Hidropaute, Hidroagoyán, Hidronación, Coca Codo), 2016–2017. Control: la suma de los meses cuadra con el anual en todas las filas. En 2013 la tabla aparece varias veces y es ambigua, así que se descartó.
- **Coca Codo 2024:** sin dato mensual oficial. Se guardaron cuatro cifras de prensa que citan a CENACE (junio 516; agosto 191; 1–24 oct 137; 1–10 nov 89 m³/s) en `data/prensa/`, **solo para verificar** GloFAS, nunca para la serie.

### F4a — Complementariedad con caudal OBSERVADO (2012–2025)
Script: `scripts/f4a_indices_observado.py`; figura: `results/fig02_indices_observado.png`. Los intervalos son del 90 % por bootstrap de años.

**1. Por temporada, las vertientes NO son opuestas.**
- Los picos son distintos: la Amazonía en junio–julio y el Pacífico en marzo.
- Pero la correlación mensual de caudales es ≈ 0 con Daule-Peripa (entre −0,16 y +0,11) y **positiva** con Minas San Francisco (+0,24 a +0,39).
- No hay ningún par con correlación negativa clara. La "cuasi complementariedad" que menciona CENACE es, en el mejor caso, un desfase parcial y no una oposición.

**2. Los meses malos coinciden con el Pacífico SUR.**
- La correlación de anomalías entre las centrales amazónicas y Minas San Francisco es de +0,42 a +0,72, con todos los intervalos por encima de 0.
- Con Daule-Peripa es ≈ 0, con intervalos que incluyen el 0.

**3. Sequías:** la probabilidad de que Minas San Francisco esté seca cuando la Amazonía lo está es de 0,16 a 0,50 (0,20 sería independencia), con intervalos muy anchos (pocos años). Para Daule es de 0 a 0,14, es decir, Daule casi nunca está seca a la vez.

**4. ENSO** (2012–2025, mensual): Daule-Peripa sigue fuerte a la temperatura del mar frente a la costa: correlación de +0,62 con Niño 1+2, con un mes de desfase. **Las centrales amazónicas casi no responden** a ENSO a escala mensual (|r| ≤ 0,22).

**Lectura (por confirmar con las series largas de F4b):**
- El Pacífico **norte** (Daule) sí es independiente de la Amazonía y gana agua con El Niño costero. Es un respaldo real, pero de poca potencia instalada.
- El Pacífico **sur** (Jubones/Minas San Francisco) se seca **junto** con la Amazonía. No sirve de respaldo.

### F5 parcial — ¿dónde complementan el sol y el viento? (sin MW todavía)
Script: `scripts/f5b_mapa_complementariedad.py`; datos: NASA POWER 2012–2024; figura: `results/fig03_mapa_complementariedad.png`.
- **Índice hidro amazónico:** Paute + Coca Codo + Agoyán, ponderado por MW instalados. La ponderación es un **supuesto** declarado.
- **Solar:**
  - complementa por temporada en casi todo el país continental: correlación estacional mediana de −0,56, mínima de −0,81 (celda −2,5; −79,5);
  - en anomalías mensuales la complementariedad es débil (mediana −0,19);
  - de septiembre a diciembre de 2024 hubo entre 0 % y 4 % más irradiación de lo normal.
- **Eólico** (indicador: velocidad a 50 m, al cubo):
  - complementa por temporada en una franja al occidente de la cordillera, con mínimo de −0,84;
  - en la columna andina (lon −78,75) va al revés;
  - de septiembre a diciembre de 2024 la mediana fue +9 % y hubo celdas con +30 %. Esto es coherente con la "sinergia en años extremos" de Sterl 2026.
  - **Advertencia:** el viento de NASA POWER (MERRA-2, ~50 km) resuelve mal los Andes. Para elegir zonas habrá que usar el Global Wind Atlas.

### Pre-registro F2 v4 (gemelo MENSUAL, antes de correr; hora en el commit)
- **Centrales y fuentes:**
  - Agoyán: energía mensual por unidad, 2018–2020;
  - Complejo Paute: energía mensual por unidad de negocio 2016–2017 y suma Mazar + Paute + Sopladora 2018–2019.
- **Modelo:** E_mes = c · min(Q_mes, Q_turb) · horas. En Paute, Q_mes incluye además el agua que sale del embalse Mazar: −ΔV_mes/segundos del mes, usando las cotas de fin de mes y la curva volumen–nivel (supuestos S1–S2 de v02). Solo entran los meses con cota del mes y del mes anterior.
- **Calibración:** el primer año disponible de cada central. **Validación:** los demás.
- **Criterio:** error mensual mediano < 10 % y error anual < 5 %.

**Resultado F2 v4 (mensual):**
- **Agoyán (central de pasada): PASA en 2019–2020.**
  - Validación con 24 meses: error mensual mediano de 6,9 % (meta < 10 %).
  - Error anual de −0,9 % en 2019 y −2,4 % en 2020 (meta < 5 %).
  - Sin embargo, el gemelo anual de v1–v3, calibrado hasta 2022, **no** pasa en 2023 y 2025 (−8 %). Algo cambió en Agoyán desde 2023.
- **Complejo Paute: NO pasa a escala mensual.**
  - Error mensual mediano de 26 % en calibración (11 meses de 2017) y también en validación (11 meses de 2019). Aun con el término del embalse Mazar, el despacho mes a mes no se explica solo con el caudal.
  - El error anual de 2019 (−4,4 %) sí queda dentro de la meta.
  - Para Paute haría falta un modelo de **operación del embalse** (como REVUB), no un modelo de pasada.
- **Conclusión de la puerta F2:** a escala de **agua** (caudal) los datos son confiables (v01). A escala de **energía**, solo las centrales de pasada se reproducen bien, y solo hasta 2022. Por eso, por ahora, **las conclusiones del proyecto se expresan en caudal y no en GWh**. El dimensionamiento en MW de F5 queda bloqueado hasta resolver esto.

### F3 — criterio adicional para F4b (declarado ANTES de correr F4b)
- **El problema:** el KGE ≥ 0,5 se puede alcanzar solo con reproducir el ciclo estacional. En Coca Codo, la correlación de anomalías de GloFAS en calibración es **0,04**: GloFAS no capta los años buenos y malos, aunque el KGE dé 0,65.
- Para estudiar sequías importan las anomalías. Por eso, F4b solo usará centrales que cumplan **las dos condiciones**:
  - KGE corregido ≥ 0,5 en validación;
  - correlación de anomalías ≥ 0,5 en calibración.
- **Verificación con prensa, Coca Codo 2024** (GloFAS corregido frente a las cifras citadas por la prensa):

| Período | GloFAS corregido | Prensa |
|---|---|---|
| Junio | 440 | 516 |
| Agosto | 229 | 191 |
| 1–24 de octubre | 144 | 137 |
| 1–10 de noviembre | 133 | 89 |

- **Lectura:** GloFAS **subestima la profundidad de la sequía** en su peor momento. Lo mismo pasa en Paute: la media de 2024 sale +33 % por encima de lo observado, y la de Mazar, +46 %.

### F3 — Series largas: resultado honesto
**GloFAS v4 (API de Open-Meteo Flood).** Script `f3a_glofas_descarga.py`.
- La API entrega datos **solo desde 1997**, no desde 1984.
- La descarga en GitHub Actions (5 máquinas) **falló** por límite de peticiones de la API (HTTP 429), igual que en mi entorno. Se bajó desde aquí, de a una central y con ventanas más pequeñas (7 × 7 celdas).
- **Validación** (`f3b_glofas_seleccion.py`; calibración 2012–2022 y validación 2023–2025):

| Central | KGE corregido (validación) | r de anomalías (calibración) | Error de la media 2024 | ¿Pasa el criterio doble? |
|---|---|---|---|---|
| Paute natural | 0,78 | 0,49 | +33 % | No (por poco) |
| Mazar | 0,66 | 0,48 | +46 % | No |
| Coca Codo Sinclair | 0,61 | **0,04** | sin dato | No |
| Agoyán | — | — | — | Ninguna celda con caudal plausible en la ventana |
| Delsitanisagua | 0,83 | 0,58 | −5 % | **Sí** |
| Daule-Peripa | 0,89 | 0,31 | +26 % | No |
| Minas San Francisco | 0,83 | 0,72 | +4 % | **Sí** |

- **Hallazgo 1:** GloFAS reproduce bien el ciclo estacional, pero **no** los años malos en Paute y Coca Codo, y **subestima la sequía de 2024**: en Paute la media de 2024 sale +33 % sobre lo observado.
- **Hallazgo 2:** GloFAS tiene una **tendencia al alza** fuerte. Paute pasa de ~103 m³/s (2010) a ~163 (2025) y Coca Codo de ~213 a ~335. El cociente GloFAS/observado de Paute sube de ~0,8–1,0 (2015–2016) a 1,26–1,40 (2022–2024). Con una tendencia así, los "años secos" de la serie larga se amontonan al principio: los secos detectados son 2002–2010 y **2024 ni siquiera sale seco** (z = −0,74).
- **Conclusión F3:** GloFAS **no sirve** para estadística de sequías en la Amazonía ecuatoriana sin una corrección de tendencia, que no está validada. Solo Delsitanisagua y Minas San Francisco (el sur) pasan.

**F4b** (`f4b_indices_glofas.py`, solo con el par que pasa: Delsitanisagua × Minas San Francisco, 1997–2025):
- correlación de anomalías de 0,70 (IC 90 % entre 0,63 y 0,76);
- probabilidad de que Minas esté en sequía dado que Delsitanisagua lo está: 0,51 (entre 0,34 y 0,67), frente a 0,20 si fueran independientes.
- Esto **confirma con 29 años** lo que el caudal observado sugería (r de anomalías 0,72): el Pacífico sur y la Amazonía sur se secan juntos.
- **Compuestos ENSO de septiembre a diciembre:** con La Niña, Minas sube (+0,36 σ, IC entre 0,08 y 0,66); con El Niño o Niño costero, ambos tienden a quedar bajo lo normal, pero los intervalos tocan el 0 (pocos años).

**CHIRPS por cuencas** (`f3c_chirps_cuencas.py`; lluvia de la IRI Data Library, 1981–2025):
- con cajas rectangulares de cuenca (un **supuesto**), la lluvia explica bien el caudal de **Daule-Peripa** (r = 0,88; r de anomalías = 0,56);
- pero **no** el de las centrales amazónicas (r de anomalías entre −0,07 y 0,17). La lluvia que alimenta Paute y Coca cae sobre todo en la vertiente oriental húmeda, que las cajas no representan bien, y CHIRPS es débil en los Andes.
- **Conclusión:** no se usa CHIRPS como serie larga amazónica sin polígonos reales de cuenca (por ejemplo, HydroBASINS); queda para la sesión 3.

### Hipótesis fuerte, aún NO conclusión: ¿el caudal publicado del Paute quedó bajo en 2022–2024?
Figura `results/fig04_paute_dos_testigos.png`. Dos testigos independientes del caudal que publica CENACE suben a la vez en 2022–2024:

| Año | 2022 | 2023 | 2024 | 2025 |
|---|---|---|---|---|
| Energía publicada / gemelo (tras la fe de erratas) | 1,17 | 1,14 | 1,30 | 1,02 |
| Caudal GloFAS / publicado | 1,26 | 1,40 | 1,33 | 1,00 |

- La correlación entre los dos cocientes es r = 0,74, con 8 años (2017–2025, sin 2020; recalculada tras la fe de erratas).
- **Por qué NO es conclusión todavía:**
  1. Los dos cocientes tienen el **mismo denominador** (el caudal publicado), así que se mueven juntos de forma mecánica.
  2. Ambos testigos tienen sesgos conocidos **en años secos**: el embalse Mazar aporta agua guardada y GloFAS subestima las sequías.
- **A favor:** en 2023 Mazar **subió** (de 2.120 a 2.142 msnm), es decir, guardó agua, y aun así la energía superó en 16 % lo que el caudal permitía. Eso no se explica por el embalse.
- **Prueba que falta:** balance de agua mensual de Mazar (afluente = turbinado + vertido + ΔV) con los caudales turbinados, si CELEC Sur los publica, y la curva volumen–nivel actualizada (la sedimentación cambia el volumen).
- **Por qué importa:** si se confirma, la sequía de 2024 en el Paute habría sido algo **menos profunda** que el 52–58 % que indican las cifras publicadas.

### F3d — Cuencas reales (HydroBASINS nivel 10) + CHIRPS
- **Script:** `f3d_cuencas_hydrobasins.py`.
- **Datos:** HydroBASINS v1c (Lehner & Grill 2013, HydroSHEDS; uso libre con atribución). El shapefile de Sudamérica (~100 MB) no entra al repo; solo los polígonos usados, en `data/cuencas_hydrobasins.geojson`.
- **Áreas obtenidas (km²):**

| Central | Área (km²) | Comentario |
|---|---|---|
| Paute (Amaluza) | 5.647 | — |
| Coca Codo | 3.881 | — |
| Agoyán | 8.357 | — |
| Delsitanisagua | 2.269 | — |
| Daule-Peripa | 4.462 | — |
| Minas San Francisco | 3.435 | — |
| Mazar | 5.647 | Error: la regla de "mayor área a ≤ 5 km" tomó la de Amaluza. Mazar queda fuera de las conclusiones de lluvia. |

- **Coeficientes de escorrentía:** entre 0,47 y 0,85, físicamente plausibles. Coca Codo da 1,12: CHIRPS subestima la lluvia de la vertiente oriental, algo conocido.
- **Resultado:** incluso con las cuencas reales y lluvia acumulada de 1, 3 y 6 meses, la lluvia CHIRPS **no explica** las anomalías del caudal publicado en ninguna central amazónica.
  - r de anomalías entre −0,08 y 0,17;
  - r anual de −0,26 a 0,10.
  - Solo explica Daule-Peripa (r de anomalías 0,56; r anual 0,69).

### Pista principal de la sesión: el Paute en 2023–2024 según CUATRO fuentes
Figura `results/fig05_paute_cuatro_fuentes.png`. Cada fuente como fracción de su propio promedio 2012–2022:

| Año | Caudal CENACE | Lluvia CHIRPS | Caudal GloFAS | Energía publicada* |
|---|---|---|---|---|
| 2022 | 0,90 | 1,06 | 1,14 | 1,02 |
| 2023 | **0,75** | 1,21 | 1,05 | 0,87 |
| 2024 | **0,58** | 0,93 | 0,77 | 0,76 |
| 2025 | 1,27 | 0,98 | 1,27 | 1,17 |

\*La energía se normaliza con 2017–2022, los años con el complejo completo (fe de erratas, más abajo).

- Las tres fuentes independientes coinciden en que **2024 fue seco**, pero **menos** de lo que dice el caudal publicado: cerca de 0,76–0,93 del normal, frente a 0,58.
- En **2023**, el caudal publicado dice "seco" (0,75) y las otras tres dicen normal o húmedo.
- **El argumento físico más fuerte es la energía.** La energía no puede salir de agua que no entró. Además, en 2024 la energía estuvo *limitada*: Mazar estuvo fuera de servicio en abril y el embalse bajo reduce la caída de agua. Por eso la energía es una cota **inferior** del agua disponible: ≥ 0,76 del normal. Lo que se sacó del embalse Mazar en 2024 equivale a unos 180 GWh (~2 % del anual, ver v02) y no cierra la brecha.
- **Explicaciones alternativas, aún no descartadas:**
  1. mejoras de eficiencia o rehabilitación de unidades después de 2021;
  2. cambio en cómo CENACE calcula el afluente de Mazar y el lateral de Amaluza;
  3. sesgos de CHIRPS y GloFAS en años secos. Pero la energía no comparte esos sesgos.
- **Estado: HIPÓTESIS con evidencia de tres fuentes independientes.** No se afirmará en el paper sin la prueba del balance de agua mensual de Mazar.
- **Para esa prueba:** CELEC Sur publica gráficas de producción (la ref. 52 de Sterl 2026) desde una aplicación web. Su servicio de datos usa el puerto 8443, que mi entorno no puede abrir; desde GitHub Actions quizá sí. **Pendiente de la autorización de Luis**: es una fuente pública, pero conviene confirmar que no se cruza con lo que usan los simuladores de DataLab Ec.

### Fe de erratas: F2 v3 y figura 05
- **El error:** en v3 se calibró el Complejo Paute con 2016, pero Sopladora entró en operación a mitad de 2016. Antes de esa fecha el complejo era solo Mazar + Molino, así que 2016 no es comparable. Esto se sabía antes de ver los datos; se corrige como **error**, no como ajuste al resultado.
- **Rerun:** el error mediano de validación pasa de 14,0 % a 13,9 %. Sigue sin pasar la puerta. Paute: −12 % en 2023, −23 % en 2024, −2 % en 2025.
- **Figura 05:** la energía se normaliza ahora con 2017–2022 y solo se grafica desde 2017.

### Matiz importante a la "pista principal"
- **Hay años en que el caudal publicado va en sentido contrario.** En 2015–2016 queda **por encima** de CHIRPS y de GloFAS (1,15 y 1,05 frente a ~0,85). El desacuerdo no siempre apunta hacia "sequía exagerada"; puede ser ruido de ambos lados.
- **Para 2015 no hay energía publicada por unidad** que sirva de árbitro.
- **En 2012–2013 sí la hay** (Hidropaute = Mazar + Molino, 7.100 y 5.831 GWh), y ahí energía y caudal **coinciden**: el cociente 2013/2012 es 0,82 en energía y 0,84 en caudal.
- **Lectura actualizada:** el árbitro físico (la energía) coincide con el caudal publicado en 2012–2013 y 2017–2021, y se separa solo en 2022–2024. La pista sigue en pie, pero no es concluyente.

### F4c — ¿Cuánto compensa DE VERDAD el Pacífico? (pregunta 1, en agua ponderada por MW)
- **Script:** `f4c_compensacion.py`.
- **Índices:** A (Amazonía) y P (Pacífico) son el caudal relativo de cada central, ponderado por su potencia instalada. Pesos (supuesto declarado): Amazonía 3.823 MW; Pacífico 488 MW (Marcel Laniado + Minas San Francisco; Toachi no tiene serie de caudal).
- **Fracción de compensación (FC):** qué parte del faltante amazónico cubre el sobrante del Pacífico.

| Conjunto de meses (2012–2025) | n | FC mediana | FC media |
|---|---|---|---|
| Cualquier déficit amazónico (A < 1) | 97 | 0,00 | 0,43 |
| Déficit fuerte (A < 0,7) | 46 | 0,00 | **0,06** |
| Estiaje oct–mar con déficit | 72 | 0,00 | 0,41 |
| 2024, meses con déficit | 10 | 0,00 | 0,09 |
| Techo teórico (Pacífico al 200 %, Amazonía al 50 %) | — | 0,26 | 0,26 |

- **2024 mes a mes:** de enero a abril el Pacífico tuvo agua de sobra (P = 1,3–1,75) y cubrió entre el 10 % y el 40 % del faltante. **De agosto a diciembre el Pacífico estuvo MÁS seco que la Amazonía** (P = 0,12–0,35 frente a A = 0,25–0,49): la compensación fue 0.
- **Juntar las dos vertientes casi no estabiliza el sistema:** el coeficiente de variación mensual pasa de 0,457 a 0,435, y el peor año móvil de 0,64 a 0,65.
- **Lectura:**
  1. Incluso con el Pacífico al doble de lo normal, su poca potencia instalada (488 MW frente a 3.823) limita la compensación a ~1/4 del faltante.
  2. En los meses de déficit fuerte, la compensación real fue de ~6 % en promedio.
  3. Ni siquiera el embalse de Daule-Peripa cambia mucho esto: Marcel Laniado a plena potencia (213 MW) taparía como máximo ~11 % de un faltante amazónico del 50 %.
- **Advertencias:** es un **indicador en agua ponderada por MW**, no energía. Supone que la producción es proporcional al caudal relativo, lo cual solo se validó para centrales de pasada (F2 v4).

### Verificación final de la sesión 2
- Se borraron todos los resultados y se corrieron de nuevo los 22 scripts y las 2 validaciones desde cero.
- Todos los CSV salen **idénticos**, menos `fig04_paute_testigos.csv`, que cambia por la fe de erratas de Paute 2016 (esperado). Sus cifras ya están corregidas arriba.
- Resumen de lo hecho y lo pendiente: `problems/hydro-complementarity-ecuador/REVIEW.md`.

### F4d — Sensibilidad (robustez de F4a)
- **Script:** `f4d_sensibilidad.py`.
- **Qué se probó:** cambiar el umbral de sequía (percentil 10, 20 y 30) y usar solo datos de CENACE, sin el relleno con los insumos de Sterl.
- **La conclusión se mantiene:**
  - Amazonía × Minas San Francisco: r de anomalías de +0,23 a +0,71 solo con CENACE (+0,42 a +0,72 con todas las fuentes);
  - Amazonía × Daule: entre −0,04 y +0,09;
  - con el percentil 20 y solo CENACE, la probabilidad de que Minas esté seca cuando la Amazonía lo está es de 0,44 a 0,75 (0,20 sería independencia).
- **Límite:** con el percentil 10 hay muy pocos meses secos y las probabilidades saltan entre 0 y 1. No se interpretan.

### Búsquedas sin resultado (para no repetirlas)
- En el texto de los informes CENACE 2022–2025 **no** aparecen menciones de rehabilitación o repotenciación de Agoyán, San Francisco o Paute, ni de cambios de metodología del caudal afluente.
- Los anuarios hidrológicos del INAMHI no son descargables desde aquí: www.serviciometeorologico.gob.ec no responde. El INAMHI entrega datos gratis por solicitud (trámite en gob.ec, correo servicio@inamhi.gob.ec).

### Decisiones que necesito de Luis (sesión 3)
1. **CELEC Sur:** ¿autoriza usar los datos públicos de su página de gráficas de producción (afluentes, turbinados, niveles diarios de Mazar, Molino y Sopladora; es la ref. 52 de Sterl 2026) para el balance de agua de Mazar? Es una fuente pública, pero puede ser la misma que usan los simuladores de DataLab Ec; por la regla de privacidad prefiero preguntar.
2. **INAMHI:** ¿quiere pedir por el trámite gratuito los caudales mensuales históricos de, por ejemplo, Coca en San Rafael (H0714), Jubones DJ Minas (H0528) y las estaciones del Paute y el Daule? Con eso habría series observadas largas, desde los años 60–70.

---

## Sesión 2b — 2026-12-10 (17:18–19:35): datos de CELEC Sur y anuarios del INAMHI (autorizado por Luis)

### F6 — CELEC Sur (datos públicos de su página de gráficas de producción)
- **Script:** `f6a_celec_sur.py`. Corre en GitHub Actions, porque el servicio usa el puerto 8443, que no se abre desde mi entorno.
- **Qué hay:**
  - energía **diaria** de Mazar, Paute-Molino, Sopladora y Minas San Francisco, y el total de CELEC Sur, de 2010 a 2026;
  - caudales y cotas **diarios** de 9 puntos de medición (se bajan mes a mes; segunda corrida en curso).
- **Validación v03** (`f6b_celec_energia.py`): la energía anual de CELEC coincide con la de CENACE con **0,1–1,1 %** de diferencia (bruta frente a neta) en 21 de 24 comparaciones.
- **Las 3 que no coinciden** son **errores de mi extracción de CENACE** (F1d), no de CELEC:
  - Mazar 2025: 718 frente a 554 GWh;
  - Sopladora 2020: 1.978 frente a 2.455;
  - Sopladora 2025: 3.371 frente a 2.899.
- **Consecuencia:** la validación de F2 para el Complejo Paute en 2025 usó una energía mal leída (9.627 GWh; el valor correcto según CELEC es 8.995).
- **Decisión:** desde aquí, la energía del Complejo Paute y de Minas San Francisco se toma de **CELEC Sur**. Es una sola fuente, diaria y homogénea.

### Pre-registro F2 v5 (antes de correr; hora en el commit)
- **Centrales y energía:**
  - Complejo Paute (Mazar + Molino + Sopladora, completo desde 2017) y Minas San Francisco (desde 2019);
  - energía **mensual** de CELEC Sur (F6b), solo meses con ≥ 28 días de dato.
- **Caudal:** serie maestra (F1c).
- **Modelo:** el mismo de v4 (tope de turbinas; en Paute, término de embalse Mazar donde haya cota del mes y del mes anterior).
- **Calibración:** 2017–2021. **Validación:** 2022–2025.
- **Criterio:** error mensual mediano < 10 % y error anual < 5 %.

**Resultado F2 v5** (energía CELEC; calibración 2017–2021; validación 2022–2025):

| Central | Error mensual mediano en validación | Error anual |
|---|---|---|
| Complejo Paute | 20 % | 2022: −11,5 % · 2023: −17,1 % · 2024: −21,4 % · 2025: +2,0 % |
| Minas San Francisco | 13 % | 2022: −2,6 % · 2023: −8,1 % · 2024: +1,2 % |

- **No pasa la puerta.**
- **Clave:** con la energía **correcta** (CELEC) el déficit del modelo en Paute 2022–2024 **se mantiene**. El problema no era la energía mal leída: el caudal publicado de Paute explica menos energía de la que se produjo en esos años.

**Identificación de los puntos de CELEC Sur** (deducida de los valores del 1–2 de noviembre de 2024; queda en `data/raw/celec_sur/LEEME.md`):

| mrid | Qué parece ser |
|---|---|
| 30538 | caudal afluente a Mazar (~20 m³/s) |
| 30031 | cota de Mazar (2.115 msnm) |
| 24811 | caudal variable de 6 a 67 m³/s (¿turbinado en Molino?) |
| 24812 | caudal de 23 a 45 m³/s (¿ingreso a Amaluza?) |
| 24019 | cota de Amaluza (1.982 msnm) |
| 90537 | caudal de Sopladora (0–71 m³/s) |
| 90919 | nivel de Sopladora (1.315 msnm) |
| 650538 | caudal de Minas San Francisco (~10 m³/s) |
| 650919 | nivel de la toma de Minas San Francisco (787 msnm) |
| 30503, 44822, 90503, 650503 | número de unidades en operación |

### F7 — Anuarios Hidrológicos oficiales del INAMHI
- **Dónde están:** la biblioteca de www.inamhi.gob.ec enlaza los anuarios **1963–2013** y el de estaciones automáticas **2014–2016**. Son archivos públicos de Google Drive del INAMHI.
- **Script:** `f7a_inamhi_anuarios.py`. Se bajaron los 52. El catálogo (id de Drive, sha256, páginas) está en `data/raw/inamhi/catalogo.csv`. Los PDF (~700 MB) no van a git: se vuelven a bajar con el script.
- **Con texto: 1993–2013 (21 años).** Los de 1963–1992 están **escaneados**, impresos en matriz de puntos. Una prueba de OCR con Tesseract dio números ilegibles; hace falta procesar la imagen antes de reconocerla. Queda pendiente y **no** se usa nada de OCR.
- **Extracción** (`f7b_inamhi_caudal_mensual.py`): fila "Caudal Medio" de cada estación, ubicada por la posición de las columnas de meses. Resultado: 183 estaciones, 19.548 meses (1994–2013). Control: Paute en Paute 2012 coincide con el valor impreso (75,086 m³/s en enero).

### F7c — Segunda muestra observada, INDEPENDIENTE de CENACE (INAMHI 1994–2013)
- **Script:** `f7c_indices_inamhi.py`. Las estaciones se eligieron antes de calcular: régimen natural, cerca de las centrales.
- Se excluyó Daule en La Capilla porque está regulado por la presa Daule-Peripa.

| Amazonía × Pacífico | Años | r caudales | r anomalías (IC 90 %) | P(Pacífico seco \| Amazonía seca) |
|---|---|---|---|---|
| Paute en Paute × Jubones en Ushcurrumi (sur) | 12 | +0,69 | **+0,70 (0,60–0,79)** | **0,57** (0,35–0,79) |
| Paute en Paute × Toachi (norte) | 12 | +0,39 | +0,40 (0,25–0,54) | 0,29 |
| Paute en Paute × Quevedo (norte) | 10 | +0,34 | +0,28 (0,13–0,44) | 0,16 |
| Zamora × Jubones (sur) | 16 | +0,27 | +0,31 (0,18–0,44) | 0,36 |
| Zamora × Toachi / Quevedo (norte) | 15 | ≈ 0 | ≈ 0,06–0,11 | 0,14–0,23 |

- **ENSO:**
  - Quevedo (Pacífico norte) sube con Niño 1+2: r = +0,63, el mismo patrón que Daule-Peripa en CENACE.
  - Paute en Paute **baja** con El Niño: r = −0,25 con el ONI, con 1 mes de desfase.
- **Conclusión reforzada:** con dos muestras independientes (CENACE 2012–2025 e INAMHI 1994–2013, ~32 años distintos):
  1. La Amazonía y el Pacífico **no** son opuestas mes a mes. Su correlación es positiva o nula.
  2. El Pacífico **sur** se seca junto con la cuenca del Paute: P ≈ 0,5–0,6, frente a 0,2 si fueran independientes.
  3. El Pacífico **norte** es casi independiente y gana agua con El Niño costero. En Paute, El Niño tiende a **restar** agua.

### F6c — Balance de agua del Paute con datos diarios de CELEC Sur (resultado)
- **v04:** el afluente a Mazar de CELEC (punto 30538) y el "Mazar" de CENACE coinciden en un 0,07 % (mediana de 168 meses). Es **la misma medición** publicada por dos entidades, así que no son testigos independientes.
- **El balance anual cierra exacto:** el caudal del punto 24811 es igual a "Paute natural" de CENACE menos el cambio de volumen de los embalses, con cociente 0,99–1,00 los 15 años. Esto indica que el afluente "natural" publicado **se calcula por balance** a partir de lo que pasa por Molino y del nivel de los embalses. El balance no puede servir para detectar si ese afluente está mal.
- **Energía de Molino por unidad de caudal en 24811, mediana mensual:** estable entre 5,2 y 5,8 MWh por (m³/s·h) de 2010 a 2024, **también en 2022–2024**.
- **En cambio, el cociente ANUAL** energía/caudal sube en años secos y baja en años húmedos: por ejemplo, 2025 queda en 4,6 de mediana. Interpretación física: 24811 es el caudal que **llega** a Molino (incluye el agua vertida). En años húmedos se vierte agua en los días de crecida, aunque el promedio del mes esté por debajo de la capacidad de las turbinas. Mi modelo mensual no ve esos días.
- **Conclusión que cambia la "pista principal":** el exceso de energía en los años secos 2022–2024 se explica **sin** que el caudal publicado esté mal. En años secos no se vierte nada y cada m³ se turbina; en años húmedos se vierte. Mi gemelo, con tope **mensual**, subestima los años secos porque calibró con años húmedos que tuvieron vertimiento diario.
- **La hipótesis "caudal publicado subestimado" pierde su principal apoyo** (la energía). Quedan GloFAS y CHIRPS, que ya sabemos que subestiman las sequías.
- **Siguiente versión, declarada antes de correrla (F2 v6):** el mismo modelo, pero con tope de turbinas **diario**, usando el caudal diario de CELEC en 24811 para Paute-Molino.
  - Calibración 2011–2019; validación 2020–2025.
  - Caudal máximo de Molino: 200 m³/s (Sterl 2026).

**Resultado F2 v6** (Paute-Molino, tope de turbinas diario, caudal diario de CELEC):

| Versión | Error mensual mediano (calibración / validación) | Error anual en validación |
|---|---|---|
| Tope **diario** | 8,1 % / **7,4 %** | 2020: +2,8 · 2021: +4,5 · 2022: −2,1 · 2023: −2,4 · 2024: −6,4 · 2025: +11,4 |
| Sin tope (referencia) | 15,9 % / 15,3 % | — |

- **A escala mensual PASA** la puerta (< 10 %).
- **A escala anual, pasan 4 de 6 años** (< 5 %). Fallan 2024 (−6,4 %) y 2025 (+11,4 %).
- El año húmedo 2025 sale sobreestimado: es probable que haya vertimiento sub-diario o paradas de unidades, que este modelo no conoce.
- **Lectura:** la mayor parte del "exceso de energía en años secos" desaparece al tratar bien el vertimiento a escala diaria. En 2022–2023 el caudal publicado reproduce la energía de Molino con error de ±2,4 %. La hipótesis de un caudal publicado subestimado queda **casi descartada**; solo queda un residuo en 2024 (−6 %).
- **Lección de método:** un modelo mensual con tope de turbinas falla en centrales de pasada o con poco embalse, porque las crecidas cortas se vierten. Hace falta resolución diaria.

### F6d — Escala DIARIA (CELEC Sur): Mazar frente a Minas San Francisco
- **Script:** `f6d_diario_mazar_minas.py`. Anomalía de cada día frente a la mediana de los días cercanos del calendario.
- **Resultado** (2.982 días, 2018–2026):
  - r de anomalías diarias = **0,83** (IC 90 %: 0,79–0,86);
  - probabilidad de que Minas San Francisco esté en su 20 % más seco cuando Mazar lo está = **0,66** (0,61–0,73); 0,20 sería independencia.
- **Conclusión:** a escala diaria, la Amazonía sur y el Pacífico sur se mueven casi juntos. Para las centrales del sur no hay compensación ni día a día.

### Cierre de la sesión 2b (18:20)
- **Datos nuevos:**
  - CELEC Sur: energía, caudales y cotas diarios de 2010–2026;
  - INAMHI: 52 anuarios oficiales; caudal mensual de 1994–2013 extraído.
- **Resultados que se mantienen con tres muestras** (CENACE 2012–2025, INAMHI 1994–2013, CELEC diario 2018–2026):
  - no hay oposición estacional útil entre las vertientes;
  - el Pacífico sur se seca junto con la Amazonía sur;
  - el Pacífico norte es independiente y gana agua con El Niño costero;
  - por la poca potencia instalada en el Pacífico, la compensación es de ~6 % del faltante en los meses de déficit fuerte.
- **Gemelo:** con resolución diaria ya funciona para Paute-Molino (7,4 % mensual en validación). Falta llevarlo al sistema completo.
- **Hipótesis del caudal subestimado:** casi descartada. Era un artefacto de usar tope de turbinas mensual.

---

## Sesión 2c — 2026-12-10 (18:21–21:15): gemelo diario del sistema sur y dimensionamiento (pregunta 3)

### Pre-registro F8a (antes de correr; hora en el commit)
- **Objetivo:** gemelo **diario** del Complejo Paute con la **flota actual**.
- **Modelo:** E_mes = a · Σ_días min(Q, 200)·24 + b · Σ_días min(Q, 150)·24.
  - Q = caudal diario que llega a Molino (punto CELEC 24811).
  - El término b (Sopladora, que turbina el agua que sale de Molino) solo existe desde septiembre de 2016.
  - La energía de Mazar no se modela aparte: queda absorbida en a y b. Es un supuesto declarado; Mazar aporta ~7 % del complejo.
- **Datos de energía:** suma mensual de Mazar + Molino + Sopladora de CELEC (F6b). Solo meses con ≥ 28 días.
- **Ajuste:** mínimos cuadrados sin constante. Calibración 2017–2021; validación 2022–2025.
- **Criterio:** error mensual mediano < 10 % y error anual < 5 %.
- **Simulación:** 2011–2025 con la flota actual (ambos términos), usando los caudales observados. Supuesto: la operación del embalse Mazar de esos años vale como "operación típica".

**F8a, primera corrida:**
- El ajuste dio **a = −11,5** (negativo) y b = +21,1. Un coeficiente negativo es físicamente imposible: los dos términos están casi perfectamente correlacionados.
- Validación numérica: 4,4 % mensual; anual de −2,8, −2,0, −1,4 y −6,7 %.
- **Corrección declarada:** se fuerza a, b ≥ 0 con mínimos cuadrados no negativos (NNLS). Es una restricción física, no un ajuste al resultado. Se reportan las dos versiones.
- **Resultado NNLS:** a = 0 y b = 8,5. Empeora: 10,5 % mensual en validación y −9 a −11 % en los años secos.
- **Lectura:** el ajuste sin restricción "quería" que la energía dejara de crecer con el caudal desde unos 150 m³/s diarios. El tope **efectivo** del complejo es menor que el nominal (unidades en mantenimiento, restricciones de operación).
- **Versión F8a-2** (física; declarada antes de correrla): E_mes = k · Σ_días min(Q, Qc)·24, con dos parámetros.
  - Qc (tope efectivo) se busca en una grilla de 80 a 220 m³/s; k sale por mínimos cuadrados.
  - Ambos solo con 2017–2021. La validación 2022–2025 no se toca.
- **Resultado F8a-2:** k = 10,21 GWh por (1.000 m³/s·h); **Qc = 105 m³/s** de tope efectivo diario.

| | Error mensual mediano | Error anual |
|---|---|---|
| Calibración 2017–2021 | 4,7 % | dentro de ±3,7 % |
| Validación 2022–2025 | **6,8 %** | 2022: −3,4 · 2023: −3,5 · 2024: −0,8 · 2025: −6,5 |

- **Pasa a escala mensual. A escala anual pasan 3 de 4 años;** falla 2025, el año húmedo.
- **Lectura del tope de 105 m³/s:** el complejo produce como máximo ~1.070 MW promedio diario aunque llegue más agua. Ese límite lo pone el despacho (Paute se usa en las horas pico) y no la potencia instalada (1.757 MW).
- **Simulación con la flota actual 2011–2025** (energía anual del complejo): 2024 = **6.244 GWh**, 2023 = 6.902, y la mediana de 2011–2025 es de ~8.100.

### Pre-registro F8b — dimensionamiento con meta de confiabilidad (antes de correr)
- **"Normal":** la mediana de cada mes calendario de la energía simulada 2011–2025, con la flota actual.
- **Déficit del mes:** lo que falta para llegar al normal (0 si sobra).
- **Recursos** (factor de planta mensual, SUPUESTOS declarados):
  - **solar:** irradiación de NASA POWER × 0,80 (rendimiento global) / 24 h;
  - **eólico:** velocidad de NASA POWER a 50 m, llevada a 100 m con la ley 1/7; distribución de Rayleigh; curva genérica (arranque 3 m/s, nominal 12, corte 25); −15 % de pérdidas;
  - **firme:** factor 0,90.
  - Se usa el mismo mes y año del recurso que del agua (2011–2024). Para 2025, el promedio del recurso.
- **Meta:** capacidad mínima C (MW) para que el déficit quede **totalmente cubierto en ≥ 90 % de los meses** (y en ≥ 95 %, como sensibilidad).
- **"Dónde":** se calcula C para cada celda del país continental. Se reportan la celda mejor y la mediana, más tres zonas de referencia: Loja/Villonaco (−4,0; −79,25), Manabí costa (−1,0; −80,6) y Azuay–Cañar (−2,5; −79,0).
- **Comparación:** qué parte del déficit de 2024 cubrirían 500 MW de solar + 500 MW de eólica en la mejor zona (escenario de magnitud similar al de Sterl 2026).
- **Alcance:** solo el Complejo Paute. Coca Codo queda fuera porque no tenemos su caudal diario.

**Resultado F8b (NASA POWER) y un problema detectado:**
- El factor de planta eólico que da NASA POWER en Loja/Villonaco es **0,05**. El real de la central Villonaco es ~0,51 (73,3 GWh en 2023 con 16,5 MW, según CENACE). **NASA POWER (MERRA-2, ~50 km) no sirve para el viento de los Andes.** Los resultados eólicos de la Sierra con NASA POWER se descartan; solo la franja costera es creíble.
- **Sensibilidad declarada después de ver el problema** (se reporta aparte y como tal): perfiles horarios de factor de planta del "mejor sitio" eólico y solar de Ecuador, de los insumos públicos de Sterl 2026.
  - Origen: dataset MSR, que usa el Global Wind/Solar Atlas más ERA5.
  - Factores medios: eólico 0,536 y solar 0,189.
  - Cada año tiene la misma media, es decir, sin variación entre años: es una limitación.

### Resultado F8b — ¿Cuántos MW para el Complejo Paute? (pregunta 3)
- **Déficit anual del complejo** frente a su normal, con la flota actual (GWh): 2013 = 751, 2014 = 683, 2017 = 548, 2018 = 525, **2023 = 1.335, 2024 = 2.025**; los años buenos, < 100.
- **Capacidad para cubrir el déficit mensual en ≥ 90 % de los meses (y en ≥ 95 %)**, años 2011–2025:

| Recurso | Factor de planta medio | MW (90 %) | MW (95 %) | Parte del déficit de 2024 que cubrirían |
|---|---|---|---|---|
| Firme (CF 0,90) | 0,90 | **240** | **418** | — |
| Solar, mejor celda NASA POWER (−2,5; −80,5, costa del Guayas) | 0,16 | 1.208 | 2.218 | — |
| Solar, mediana del país | 0,13 | 1.582 | 2.640 | — |
| Eólico, mejor celda NASA POWER (−1,0; −80,6, Manabí) | 0,14 | 1.758 | 2.778 | — |
| Solar, perfil MSR "mejor sitio" (sensibilidad) | 0,19 | 1.128 | 1.969 | 34 % con 500 MW |
| Eólico, perfil MSR "mejor sitio" (sensibilidad) | 0,54 | **420** | **744** | 75 % con 500 MW |
| Mezcla 50/50 solar + eólico MSR (sensibilidad) | 0,36 | **612** (~306 + 306) | 1.083 | **91 % con 500 + 500 MW** |

- Con 500 MW solar + 500 MW eólico en las mejores celdas de **NASA POWER**, se cubriría el 55 % del déficit de 2024.
- **Comparación con Sterl 2026:** ellos estiman que ~500 MW de solar y ~500 MW de eólica habrían evitado gran parte de la crisis en Paute. Nuestro cálculo, independiente y basado en energía y no en operación del embalse, da **91 % del déficit de 2024 con 500 + 500 MW** usando su mismo perfil de recursos. **Coinciden en el orden de magnitud.**
- **Lo nuevo de este cálculo:**
  1. meta de confiabilidad explícita (90 % y 95 % de los meses);
  2. 15 años hidrológicos con la flota actual, no solo 2024;
  3. mapa de "dónde" (`results/fig06_mw_por_zona.png`);
  4. el equivalente en generación firme: **240–420 MW**.
- **Límites (declarados):**
  - solo el Complejo Paute; no incluye Coca Codo (sin caudal diario) ni la demanda;
  - el déficit se mide frente a la mediana de cada mes;
  - factores de planta de NASA POWER con supuestos simples; el viento andino de NASA POWER no es válido;
  - los perfiles MSR no tienen variación entre años;
  - no se modela cambio en la operación de Mazar ni almacenamiento.

### F7d — OCR de los anuarios escaneados (1963–1992): intento con tiempo acotado, NO se usa
- **Página de prueba:** 1985, p. 140, estaciones Chimbo DJ Pangor y Chimbo en Bucay. La imagen original es JPEG de 150 ppp, impresa en matriz de puntos.
- **Preprocesamiento probado:** ampliar ×3–×4, desenfoque gaussiano y umbral de Otsu, luego Tesseract.
- **Resultado:** la fila de caudal medio mensual sale **parcialmente**.
  - Valor real (leído a ojo en la imagen): 11.444 · 11.235 · (marzo vacío) · 13.036 · 17.933 · 12.008 · 6.676 · 3.289 · 8.262 · 13.111 · 9.054 · 10.454.
  - Lo que leyó el OCR: se pierde el primer valor y "13.111 9.054" sale como "19,9054".
- **Decisión:** la tasa de error es incompatible con la regla "ningún número sin verificación". No se usa OCR. Para 1963–1992 habría que transcribir a mano solo las filas de caudal medio de 5–6 estaciones clave (~180 filas), o pedir los datos digitales al INAMHI.

### F8c — Minas San Francisco (Pacífico sur) y compensación medida en ENERGÍA
- **Gemelo diario de Minas** (mismo método que F8a-2): Qc = 44 m³/s.

| | Error mensual mediano | Error anual |
|---|---|---|
| Calibración | 8,7 % | — |
| Validación | 15,5 % (**no pasa**) | 2022: +0,8 · 2023: −6,1 · 2024: +7,7 · 2025: −14,4 |

  Es una central de pasada con su propio patrón de paradas; el caudal diario por sí solo explica peor su energía.
- **¿Compensa Minas al Complejo Paute?** Con los dos gemelos, flota actual, 97 meses de 2018–2026:
  - correlación de las anomalías mensuales de energía Paute × Minas = **+0,43**: se mueven juntas;
  - en los meses de déficit de Paute, el excedente de Minas cubre el **3 %** del déficit;
  - **2024:** déficit de Paute de 2.031 GWh frente a un excedente de Minas de 5 GWh.
- **Conclusión, ahora en energía y no solo en agua:** la central del Pacífico sur no compensa a Paute. Coincide con el ~6 % estimado en agua ponderada por MW (F4c).

### Cierre de la sesión 2c (18:30)
- Hechos: F8a-2 (gemelo diario de Paute), F8b (MW con meta de confiabilidad, mapa por zona), F8c (Minas San Francisco y compensación en energía) y F7d (OCR probado y descartado).
- Coca Codo con caudal diario: hay datos de CELEC en la prensa (gráficas de Primicias con fuente CELEC), pero no encontré un servicio público de CELEC Coca Codo como el de CELEC Sur. Queda pendiente.
- Borrador de la guía para la auditoría de Gemini Hydrogen: `GUIA-AUDITORIA.md`. Solo se usará cuando Luis decida cerrar.
- Verificación: todos los scripts nuevos se corrieron desde cero y los resultados quedan en `results/`.

## Sesión 2d — caudal del río Coca (pedido de Luis: "seguir buscando si hay datos del río Coca")
- Hallazgo: la página pública "Gráficas de Producción CELEC" (generacioncsr.celec.gob.ec/graficasproduccionCELEC, la que cita Ecuador Chequea) publica caudal, cota, unidades y energía diaria de Coca Codo Sinclair, Agoyán y Manduriacu. Los identificadores salen del código público de la página (no deducidos): Coca Codo caudal 100037 / cota 100540; Agoyán 140537 / 140031; Manduriacu 110537 / 110031. Esa misma página confirma que 24811 es "Caudal Amaluza".
- Otros datos encontrados: informe anual CENACE 2024 da Coca Codo 2024 = 274,88 m³/s vs 294,28 histórico 2011–2024 (0,93); anuarios INAMHI traen niveles diarios (no caudales) de "Coca en San Rafael" (H714) — se podrían convertir con aforos, queda como opción.
- Descartado por método: no se usan trazas de error de servidores ni código de repositorios ajenos; solo páginas y servicios publicados.
- Reglas pre-registradas para F6f (antes de ver datos): ver docstring de scripts/f6f_coca_agoyan_manduriacu.py (validación < 10 % contra CENACE; pares diarios como F6d; déficit 2024 en energía).
- Resultados F6f (run de Actions 48672297739; 1.522 archivos):
  - Cobertura diaria: Coca Codo 2016-06 → 2026-12; Agoyán 2016-02 →; Manduriacu 2017-08 →.
  - Regla 1 PASA: Coca CELEC vs CENACE, 84 meses, mediana |dif| 0,2 %, r = 1,00. Media 2024 = 275,1 vs 274,88 de CENACE.
  - Regla 2: Coca–Mazar r 0,57 (0,51–0,62), P 0,53 (0,46–0,59); Coca–Agoyán r 0,69, P 0,57; Mazar–Manduriacu r 0,37, P 0,39; Coca–Manduriacu r 0,19 (0,11–0,26), P 0,32 (0,26–0,35).
  - Regla 3 (energía 2024, déficit frente a mediana mensual): Paute-Molino 1.405 GWh, Coca Codo 602, Agoyán 156; excedente de Manduriacu 22 GWh. Ojo: parte del déficit de Coca en abr–may no es hidrológico (caudal normal esos meses: posibles paradas por sedimentos o mantenimiento).
  - Coca 2024 mes a mes: ene–jun normal o alto; jul 0,82, ago 0,58, sep 0,57, oct 0,76, nov 0,61, dic 0,82 de la mediana 2017–2025; mínimo 84,5 m³/s el 2024-11-13.

## Sesión 3 (19:06–23:06, tope 4 h autorizado por Luis) — sistema amazónico completo
Reglas pre-registradas ANTES de correr (no se cambian sin declararlo aquí):
- F9a gemelo diario de Coca Codo (caudal 100037, energía ccsEnerMes) y Agoyán (140537, agoEnerMes), misma forma que F8a-2: E_mes = k·Σ min(Q, Qc)·24, Qc por grilla (Coca 100–400 m³/s, Agoyán 40–250 m³/s, paso 5), k por mínimos cuadrados, calibración 2017–2021, validación 2022–2025. Puerta: error mensual mediano de validación < 10 %. Resultado principal sin excluir meses; como sensibilidad aparte se reporta el error excluyendo meses con paradas no hidrológicas (energía < 50 % del modelo con caudal ≥ mediana del mes).
- F9b MW: déficit mensual del sistema amazónico = Paute (F8a-2) + Coca + Agoyán (gemelos, no energía observada: así se separa lo hidrológico de las paradas), frente a la mediana de cada mes calendario, años completos comunes (esperado 2017–2025). Mismos supuestos de capacidad que F8b (firme CF 0,9; solar y eólico MSR mejor sitio; NASA POWER solo solar). Metas 90 % y 95 % de los meses. Se reporta también la cobertura de 2024 con 500+500 MW y con 1000+1000 MW.
- F9c compensación: excedente mensual (energía observada) de Minas San Francisco + Manduriacu frente al déficit amazónico del mismo mes; fracción cubierta, global y en 2024.
- F9a resultado (regla original): Agoyán PASA (val 6,2 %; Qc 90 m³/s). Coca Codo NO PASA (val 18,6 %; Qc 115 m³/s; 2021 +54,7 %).
  Diagnóstico: may–oct 2021 Coca produjo 56–289 MW con caudales de 270–550 m³/s (paradas por erosión/sedimentos, no falta de agua); igual mar, jul y ago 2025. La regla de exclusión pre-registrada (energía < 50 % del modelo) no las capta porque el propio modelo queda sesgado al calibrar con 2021.
  REVISIÓN DECLARADA F9a-2 (después de ver los datos, por eso se reporta junto a F9a-1): antes de ajustar se excluyen los meses con potencia media < 400 MW y caudal medio ≥ 200 m³/s (agua de sobra, planta casi parada). Mismo resto del método y misma puerta.
- F9a-2 (Coca solamente; para Agoyán vale F9a-1, que pasó): excluye 2016-08/10, 2021-05/09, 2025-03, 2025-07/08. Qc 145, k 4,58. Validación 14,6 % → NO PASA. Causa: cambio de régimen de la planta; desde 2022 produce más con el mismo caudal (2023: 940–970 MW con 350–440 m³/s; 2017–2020: 710–800 MW con más agua). Un gemelo estacionario no sirve para Coca.
- DECISIÓN DECLARADA para F9b (Coca): en vez de un gemelo calibrado se usa el POTENCIAL HIDROLÓGICO E = p·min(Q, Qcap)·horas, con dos juegos de supuestos que acotan el resultado: (i) "observado": p y Qcap de F9a-2 (4,58 MW por m³/s, 145 m³/s); (ii) "diseño": 1.500 MW con 222 m³/s de captación de diseño (6,76 MW por m³/s). Para sequías (Q < Qcap) el déficit es proporcional a la caída de caudal; la diferencia entre (i) y (ii) es la incertidumbre que se reporta. Agoyán: gemelo F9a-1. Paute: F8a-2.
- F9b resultados (2017–2025, 108 meses; 2018-11 sin dato de Coca, rellenado con la mediana del mes). Déficit del sistema amazónico (Paute + Coca + Agoyán) en 2024: 2.304 GWh (Coca "observado") a 2.975 GWh (Coca "diseño"); 2023: 1.287–1.302. El déficit real observado de Coca en 2024 (602 GWh, F6f) cae entre ambos supuestos (244 y 1.158 GWh).
  MW para cubrir el déficit en ≥ 90 % / 95 % de los meses: firme 297–331 / 430–499; eólico MSR mejor sitio 512–635 / 804–911; mezcla 50/50 MSR 729–892 / 1.161–1.288; solar MSR 1.283–1.598 / 2.045–2.221; solar NASA POWER mejor celda 1.751–1.992 / 2.305–3.102.
  Cobertura de 2024: 500 + 500 MW (mezcla MSR) cubren 72–82 %; 1.000 + 1.000 MW cubren 91–100 %.
  Límite: solo 9 años; la meta 95 % depende de ~5 meses extremos.
- F9c: excedente de Minas San Francisco + Manduriacu cubre 4–5 % del déficit amazónico 2017–2025 (45–46 meses con datos de ambas) y 1 % en 2024 (20 GWh). Daule-Peripa sin energía diaria pública en estas fuentes.
- F9d (historia larga del Coca con INAMHI San Rafael): DESCARTADA. Los niveles diarios de H714 solo están en los anuarios 2008–2010, sin caudales ni solape con CELEC (desde 2016); REVUB trae Coca desde 2011; CENACE desde 2017. Una serie larga del Coca requiere pedir datos al INAMHI.
- F9e (pre-registrado antes de correr): (a) afluentes altos del Coca en INAMHI 1994–2013 — H0731 Cosanga AJ Quijos y H0719 Quijos DJ Oyacachi — frente a H0894 Paute en Paute, mismos índices que F7c (r crudo, r anomalías, P(sequía B | sequía A) con z < −0,84, bootstrap 2000 por años, semilla 20261210); se agrega H0721 Jatunyacu DJ Iloculín (alto Napo) como tercera amazónica norte. (b) Anomalías mensuales estandarizadas de Coca, Agoyán y Mazar (CELEC 2016–2026) frente a ONI y Niño 1+2, desfase 0–6 meses.
- F9e resultados:
  (a) Paute en Paute frente a afluentes altos del Coca/Napo (INAMHI 1994–2013): Cosanga r anom 0,22 (0,10–0,37), P 0,17 (0,00–0,39); Quijos DJ Oyacachi r anom 0,35 (0,15–0,55), P 0,38 (0,12–0,67); Jatunyacu r anom 0,42 (0,29–0,57), P 0,50 (0,27–0,83). Relación positiva pero más débil que Coca–Mazar 2016–2026 (0,57); muestras cortas (8–11 años) e IC anchos. Las cuencas altas son pequeñas frente a la del Coca en la captación (3.600 km²).
  (b) ENSO 2016–2026: |r| ≤ 0,21 para Coca, Agoyán, Mazar y Manduriacu con ONI y Niño 1+2 (desfases 0–6). ENSO explica poco la variación mensual en este período.
### Cierre de la sesión 3
- Reproducibilidad: se borraron y regeneraron los 13 archivos de resultados de F6f y F9 (f6f → f9a → f9a v2 → f9b → f9c → f9e): idénticos (md5).
- Pendiente para una próxima sesión: Daule-Peripa (energía diaria pública), demanda del sistema, serie larga del Coca (pedido al INAMHI), y, cuando Luis lo decida, auditoría de Gemini Hydrogen y paper ES/EN.
