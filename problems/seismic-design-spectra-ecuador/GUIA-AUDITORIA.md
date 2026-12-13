# Guía para la auditoría independiente (Gemini Hydrogen)

**Entrega pedida:** un archivo Markdown con cada afirmación del paper calificada como *correcta*, *dudosa* o *incorrecta*, con su justificación.

## 1. Reproducir

```bash
cd problems/seismic-design-spectra-ecuador
pip install -r requirements.txt   # OpenQuake: ver la nota dentro del archivo
./reproducir.sh                    # debe terminar en "TODO OK"
```

`reproducir.sh` hace todo esto desde cero:
- descarga de IRIS los registros y del USGS el catálogo;
- recalcula el Vs30 por pendiente;
- procesa los registros;
- corre el control de sensores, el análisis y las figuras;
- comprueba los números principales.

## 2. Qué revisar

1. **NEC en código** (`src/nec.py`): cotejar las tablas 1, 3, 4, 5, 15 y 19 y la sección 3.3.1 contra el PDF oficial (URL en el encabezado del archivo).
2. **Espectros** (`src/espectros.py`): fórmulas de Nigam–Jennings y la interpolación `_refinar`. Correr `validacion/v01_v02_pruebas.py`.
3. **Pre-registro y desviaciones:** comparar el commit `a958bdba` (diario, sección 9.2) con lo hecho (sección 9.3). ¿Hay alguna decisión tomada después de ver resultados que no esté declarada?
4. **Control de sensores** (`scripts/f1b_control_sensores.py`): ¿es razonable la banda de 0,5–5 Hz y la tolerancia de 0,8–1,25? ¿Cambiaría alguna conclusión con 0,7–1,4?
5. **GMPE** (`scripts/f3_analisis.py`): parámetros de contexto (Rrup, ztor, backarc, Vs30), regla de tipo de sismo y regiones elegidas (Parker SA/SA_N, Kuehn SAM, AG2020 SAM). ¿Están bien aplicadas en OpenQuake?
6. **Afirmaciones del paper:** cada número debe estar en `results/f3_resumen.json`, `f3_s3_ranking.csv`, `f3_s3_residuos.csv` o `f1b_control.csv`.
7. **Referencias:** comprobar los DOI.

## 3. Pruebas de sabotaje sugeridas

| Sabotaje | Qué debería pasar |
|---|---|
| Cambiar `Z` de IU.OTAV de 0,40 a 0,25 en `src/nec.py` | Cambia `max_R` de S1 |
| Quitar el refinamiento en `_refinar` (devolver `acc, dt` siempre) | Falla `v02b` |
| Cambiar un coeficiente Fa del suelo D, zona V | Falla `v01` |
| Multiplicar por 2 los datos crudos de un canal HN de IU.OTAV en un mseed | Ese registro deja de ser verificable en F1b; para que el control lo vea hay que alterar el archivo que lee F1b, o probar la lógica con un registro sintético |

## 4. Límites declarados (no son errores)

- Una sola estación verificable (OTAV).
- No hay campo cercano.
- No hay Vs30 medidos.
- El borrador NEC-24 no se evalúa, porque su texto no es público.
