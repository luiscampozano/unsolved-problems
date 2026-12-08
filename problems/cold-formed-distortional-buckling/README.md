# Pandeo distorsional en perfiles conformados en frío (NTE INEN 1623)

Proyecto de Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090), con apoyo de Claude (Anthropic); la auditoría independiente la hará Gemini.

**Pregunta:** ¿cuánto cambia la resistencia distorsional (método DSM, AISI S100) de los perfiles G del Anexo A de la NTE INEN 1623:2015 cuando sus dimensiones están en los límites de tolerancia de la propia norma? ¿Qué criterio práctico sirve para auditar lotes?

Diarios (en español): `journal/2026-12-03-pandeo-distorsional.md` y `journal/2026-12-08-pandeo-distorsional.md`.

## Estructura
| Carpeta / archivo | Contenido |
|---|---|
| `src/fsm_core.py` | Franjas finitas (pyCUFSM 0.2.0), geometría simétrica con radios y ángulos, propiedades de pared delgada, Euler, clasificación de modos, curvas DSM, parches de pyCUFSM |
| `src/mano_distorsional.py` | Solución a mano (Schafer) para columna y viga |
| `data/catalogo_inen1623_G.csv` | 88 perfiles G (tablas A.5 y A.6 de la norma) |
| `data/ensayos_santos2017.csv` | 23 ensayos con falla distorsional (tesis abierta COPPE/UFRJ) |
| `validacion/v01`–`v06` | Validaciones contra la AISI DSM Design Guide, Euler y ensayos (con sus `*_resultados.json`) |
| `scripts/f0_nominal.py` | Pandeo y DSM nominales |
| `scripts/f2_sensibilidad.py`, `f2m_flexion.py` | Una tolerancia a la vez (compresión y flexión) |
| `scripts/f3_peor_esquina.py`, `f3m_flexion.py` | Peor combinación de tolerancias |
| `scripts/f4_tabla_auditoria.py`, `f4_evaluar_lote.py` | Herramientas para auditoría |
| `scripts/f5_montecarlo_lineal.py` | Variabilidad con distribuciones supuestas (exploratorio) |
| `results/` | Salidas; las de `actions/` son las corridas de GitHub Actions |

## Reproducir
```
pip install -r requirements.txt     # Python 3.12; pyCUFSM 0.2.0 requiere numpy<2
python validacion/v02_mano.py
python scripts/f2_sensibilidad.py --shard 0 --nshards 1
```
En Actions: workflow `pandeo-distorsional.yml` (8 máquinas como máximo).

**Datos privados:** los informes de auditoría no se guardan en este repo.
