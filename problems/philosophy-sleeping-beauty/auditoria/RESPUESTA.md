# Respuesta a la auditoría de Gemini Hydrogen (14-dic-2026)

**Informe:** `2026-12-14-gemini-hydrogen.md`.
**Veredicto:** aprobado con observaciones menores. De 26 afirmaciones: 19 correctas, 6 dudosas y 1 incorrecta.
**Se atendieron las 7 observaciones calificadas y la nota de reproducibilidad.** Ningún teorema cambió de enunciado. Comprobé por mi cuenta cada observación antes de corregir.

| # | Observación | Verificación propia | Qué se cambió |
|---|---|---|---|
| **F3** (incorrecta) | La cita de T2>0 a "Halpern §3.1" es errónea | **Correcta.** §3.1 es "The synchronous case". La frase está en §1, p. 3 del arXiv cs/0410050: dar probabilidad 0 a e3 "seems quite unreasonable". En ese mismo pasaje Halpern observa lo que aquí es `choque_A'` | `principios.md`, `Principios.lean`, `mapa_principios.py` y los dos papers ahora citan §1, p. 3. El paper reconoce que Halpern ya observó en prosa el choque sin indiferencia |
| **F5** (dudosa) | Ackermans §3.1 da dos rutas a P\*(M) = 1/2; con la simetría simple, la independencia del §3.2 sí hace falta | **Correcta** (Ackermans 2026, §3.1, primer y segundo párrafo). Lo confirmé en Z3 con dos chequeos exploratorios nuevos: por simetría simple, sin independencia no sale 1/3 y con ella sí | Se matizó en el paper ("sobra en una de sus dos rutas"), en el resumen y en `abogado_del_diablo.md`. SUEÑO-IND se atribuye a Elga 2004 (DOI agregado) |
| **F8** (dudosa) | La novedad está exagerada: que el desacuerdo no depende de la moneda justa ya se sabía, y Ackermans discute las salidas en prosa | **Correcta.** Halpern §1 usa una moneda 0,99/0,01. Ackermans trata la no particionalidad, el mitadismo firme y la desanalogía (§2.3, §4) | El paper dice ahora que lo nuevo es (i) la prueba de que el choque **del sueño** no depende de la moneda y (ii) que las salidas son **exactamente tres dentro de los 12 principios** |
| **F9** (dudosa) | Faltaban los DOI de Oppenheimer y Zalta (2011) y de Garbacz (2012) | **Correcta.** Comprobados en Crossref: 10.1080/00048401003674482 y 10.1080/00048402.2011.636177 | Agregados en los dos papers |
| **F1** (dudosa) | `Cred` en Lean no acotaba `pp`, y la clave `¬COND-L` del cruce reportaba el valor de COND-L | **Correcta** las dos | `pp_nn` y `pp_le` agregados a `Cred`: Lean recompila con 19 teoremas y 0 `sorry`. El cruce ahora reporta el valor de la afirmación tal como la escribe Lean (`¬COND-L`: true) |
| **I2** (dudosa) | Las "tres salidas" valen solo dentro del espacio formalizado; fuera quedan la desanalogía y la RAEA (Ackermans §4–5) | **Correcta** (RAEA: Ackermans §5) | Se explicita en §3.3, en la clasificación y en P5 de `abogado_del_diablo.md` |
| **I3** (dudosa) | Faltaban dos desviaciones en el diario: PE y UN-ESPACIO fuera del mapa, y el chequeo P5 agregado tras ver F3 bajo "Chequeos del pre-registro" | **Correcta** | Declaradas en el diario, §10. `mapa_principios.py` separa ahora los chequeos pre-registrados de los exploratorios, y así lo dice `f3_mus_mss.md` |
| Nota de reproducibilidad | `reproducir.sh` escondía los errores de `pip` | **Correcta** | Ahora solo instala si faltan z3 o numpy, sin silenciar errores, y documenta las versiones probadas |

**Sin cambios:** las 12 afirmaciones lógicas (L1–L12), calificadas correctas. Los conteos (4096 subconjuntos; 3187 consistentes y 909 inconsistentes; 25 MUS; 20 MSS) siguen idénticos.
