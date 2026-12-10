# Respuesta a la auditoría de Gemini Hydrogen (2026-12-10)

La auditoría está en `AUDITORIA-GEMINI.md`, entregada por Luis a las 14:20 (hora de Ecuador).

**Veredictos de Gemini:** 5 correctos (puntos 1, 2, 5, 8 y 9), 4 dudosos (3, 4, 6 y 7) y ninguno incorrecto.

Abajo, qué se hizo con cada observación. Todo lo corregido se volvió a calcular con los scripts y los números no cambiaron salvo donde se indica.

| N.º | Observación de Gemini | Respuesta | Archivos |
|---|---|---|---|
| 1 | FDR y tablas coinciden con la norma | Sin cambios | — |
| 2 | La transcripción MICAT es correcta. Nota: la pág. 105 de la tesis repite el rótulo "Tabla XV" | Se acepta; se anota en `data/FUENTES.md` | `data/FUENTES.md` |
| 3 | Puerto López: la HR de 92 % (única, cerca del tope de 93 %) domina el resultado; con 71–81 % la FDR cuadraría. El factor 2,40 es incierto | **Aceptado.** La sensibilidad a la HR (ya calculada en F10b) pasa al apartado de limitaciones del paper, en español e inglés. El caso A, sin el factor 2,40, sigue siendo el principal | `paper/borrador-es.md`, `paper/draft-en.md` |
| 4 | "4 de 11" infla el fracaso: los 6 sitios de Puerto López son un solo transecto. Solo 2 de 11 superan el factor 2. El docstring de F14 decía 54+5+6 | **Aceptado.** La afirmación central pasa a ser: **4 de 6 localidades independientes** (4/5 MICAT y 0/1 transecto) y **61 % en el MICAT, con un error mediano de factor 1,5 y 26 % de las mediciones fuera del doble** (ahora lo imprime `f11`). Se retira "error típico de factor 2". Docstring de F14 corregido (59 sitios; el resultado no cambia) | `scripts/f11_sintesis_fdr.py`, `scripts/f14_ruido_entradas.py`, paper (es, en), `GUIA-AUDITORIA.md`, `README.md`, `REVIEW.md` |
| 5 | Comparación del reanálisis correcta. Detalles menores: `f7d` usaba sierra ≥ 1.500 m; `f13b` daba un aviso por horas sin datos | **Corregidos los dos.** `f7d` usa la regla común de `src/geo.py`. `f13b` ya no calcula medianas de columnas vacías. Los resultados de F13b no cambian (782/486/385 h en la sierra) | `scripts/f7d_*.py`, `scripts/f13b_*.py` |
| 6 | "C2 en todo el continente" excede la evidencia en la Amazonía; la Tabla C.1 de la norma asigna C3 a zonas tropicales poco contaminadas | **Aceptado y verificado** (Tabla C.1, pág. 13 de la ISO 9223:2012, informativa). El resultado queda así: C2 en costa y sierra, respaldado por mediciones; en la Amazonía, extrapolación de la FDR que contrasta con la Tabla C.1 y requiere medición | paper (es, en), `GUIA-AUDITORIA.md`, `REVIEW.md` |
| 7 | La guía va más allá en tres puntos: (a) "4 de 11", (b) "o de un estuario", (c) "acero y zinc" tierra adentro | **Aceptado.** (a) Pasa a 4/6 localidades. (b) El paso 1 queda en mar abierto; para estuarios se indica que la evidencia es mixta (Guayaquil C2 medido; Guerra 2018, C4 en el estuario de Bahía) y que hay que medir. (c) El paso 5 queda en acero para costa y sierra; zinc y Amazonía: medir | `GUIA-AUDITORIA.md` |
| 8 | Novedad confirmada. Referencia nueva: proyecto EPN PIJ-17-02, que mencionó un "Mapa de corrosividad atmosférica del Ecuador" | **Verificado** (leímos el acta de finalización de 2021). El proyecto tuvo estaciones en nueve ciudades (C2–C4; Esmeraldas C4) y el mapa quedó **presentado para financiamiento externo**; no encontramos un mapa publicado. Se cita en el paper (ref. 15) y en el diario. Las estaciones "siguen en funcionamiento": **el grupo de la EPN (F. Cadena) es un socio natural** para la campaña de cloruros | paper (es, en), diario |
| 9 | Privacidad correcta | Sin cambios | — |

## Lo que cambia en el mensaje del trabajo

- **Antes:** "la FDR acierta 4 de 11 y se equivoca por un factor de ~2".
- **Ahora:** "acierta 4 de 6 localidades ecuatorianas y el 61 % en el MICAT; el error es de un factor 1,5 en la mediana y supera el doble en una de cada cuatro mediciones; se equivoca hacia ambos lados".

La conclusión práctica no cambia: la estimación de escritorio no basta para decidir la protección en la costa ni junto a la industria. Lo que cambia es que se dice con la intensidad que la evidencia permite.
