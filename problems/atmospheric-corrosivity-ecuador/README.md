# Corrosividad atmosférica del acero y del galvanizado en el Ecuador (ISO 9223)

**Estado (2026-12-09, sesión 2):** primeros resultados de validación. Todavía no hay mapa de categorías.

**Problema.** La ISO 9223:2012 clasifica la agresividad del aire (C1–CX) a partir de:
- el clima (temperatura y humedad);
- los cloruros;
- el SO₂.

El Ecuador no tiene un mapa fino de corrosividad, y nadie había comprobado si las funciones dosis-respuesta (FDR) de la norma sirven aquí.

## Resultados hasta ahora

Cada número sale de un script de esta carpeta.

| Fase | Script | Resultado |
|---|---|---|
| F0 | `data/`, `validacion/v01`, `v02` | 5 estaciones MICAT 1993–94 (Quito Toro, ESPOL 1994), transcritas y cotejadas. FDR transcrita de la ISO 9223:2012 |
| F1 | `scripts/f1_*.py` (Actions, 8 máquinas) | ERA5 horario 0,25° del espejo NCAR/AWS, 1993–94 y 2015–24 |
| F2 | `scripts/f2_mapa_tow.py`, `f2b`, `f2c` | Mapa del tiempo de humectación. **ERA5 sobreestima las horas mojadas en la costa seca y en las islas** (Salinas 4.497 h frente a 2.105 h medidas) |
| F7 | `scripts/f7*.py` (Actions, 8 máquinas) | ERA5 frente a estaciones NOAA ISD a las mismas horas. Sesgo de HR de ERA5 (mediana): sierra +6,4 pts; costa −2,4 pts (de −6 a +10). En Guayaquil 1993–94, el aeropuerto (3.042 h) confirma el TDH de la tesis (2.800 h), mientras ERA5 da 5.268 h |
| F3 | `scripts/f3_validacion_micat.py` | FDR con datos medidos: **acero**, razón FDR/medido de 0,87 (media geométrica) y 4/5 categorías; **zinc**, razón de 2,08 y 4/5. Esmeraldas (acero) medida C4 y estimada C2 |
| F4 | `scripts/f4_vida_galvanizado.py` | En la costa marina la FDR da vidas del galvanizado más cortas que lo medido |
| F6 | `scripts/f6_umbral_cloruros.py` | Con la FDR, la costa pasa a C4 para el acero desde ~59 mg Cl⁻/m²·d |
| F5 | `scripts/f5_contexto_micat.py` | En 54 filas-año del MICAT de otros países, la FDR del acero acierta la categoría en el 61 % y la baja en el 31 %. El Ecuador no es distinto (p = 0,75) |

**Diario:** [`journal/2026-12-09-corrosividad-iso9223.md`](../../journal/2026-12-09-corrosividad-iso9223.md)

## Reglas

- Todo número sale de un script de esta carpeta.
- Solo datos públicos o descargas crudas.
- Ningún modelo privado ni dato de auditoría de empresas.
- La norma ISO no se incluye; solo se transcriben sus ecuaciones, con la cita.

Autor: Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090). La asistencia de IA se declarará en el paper final.
