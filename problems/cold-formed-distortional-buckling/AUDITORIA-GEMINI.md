# Auditoría independiente — Pandeo distorsional y tolerancias NTE INEN 1623

**Auditor:** Gemini (Google)  
**Fecha:** 2026-12-08, 18:35 (hora de Ecuador, UTC-5)  
**Repositorio:** `github.com/luiscampozano/unsolved-problems` (`problems/cold-formed-distortional-buckling/`)  
**Alcance:** Revisión de `REVIEW.md` (afirmaciones A1–A7, B1–B9, C1–C4, D1–D2), `README.md`, `paper/borrador-es.md`, diarios (`2026-12-03`, `2026-12-08`), código fuente (`src/`, `scripts/`, `validacion/`), resultados (`results/`) y fuentes abiertas. Sin modificaciones al código ni a los resultados.

**Resumen de veredictos (22 afirmaciones):** **14 `correcto`** | **7 `dudoso`** | **1 `incorrecto`**

---

## 1. Tabla de verificación (A1–A7, B1–B9, C1–C4, D1–D2)

| # | Veredicto | Problema | Prueba propuesta o hecha |
|---|---|---|---|
| **A1** | **correcto** | Ninguno en las ecuaciones. Las curvas DSM de `src/fsm_core.py` (columna y viga) coinciden término a término con la AISI DSM Design Guide CF06-1 (cap. 8). | Ejecutado `validacion/v01_dsm_guide.py` (`Pnd = 19,577 kip` vs `19,6`; `Pnl = 19,39 kip` vs `19,4`) y `validacion/v06_viga.py` (`Mnd = 93,0085` y `103,0504 kip-in` vs `93` y `103`). |
| **A2** | **correcto** | Ninguno. Las ecuaciones de `src/mano_distorsional.py` (`props_ala`, `distorsional_columna`, `distorsional_viga`) reproducen exactamente las propiedades de ala y rigideces elásticas/geométricas de Schafer. | Ejecutado `validacion/v02_mano.py` (coinciden los 14 valores intermedios de `9CS2.5x059`, incl. `Lcr = 28,5196 in`, `fcrd = 17,8300 ksi`, `Pcrd = 16,1056 kip`) y `v06_viga.py` (7 valores de viga, `Mcrd = 94,7882` vs `94,784 kip-in`). |
| **A3** | **correcto** | Ninguno. El FSM con `nodos_g` y `parche_modos_multiples_m` reproduce las razones críticas y el pandeo global de Euler en barras largas. | Ejecutado `v01`, `v02` y `v06`: `Pcrl/Py = 0,1215` (`0,12`), `Pcrd/Py(Lcr_mano) = 0,2745` (`0,27`), `Mcrd/My = 0,8510` (`0,85`), `Mcrl/My = 0,6679` (`0,67`); error Euler `+0,0435 %` (`400 in`) y `+0,1271 %` (`800 in`). |
| **A4** | **dudoso** | `REVIEW.md` anuncia "cuatro defectos" pero en la celda enumera solo tres (omite `parche_resortes`, presente en `src/fsm_core.py` aunque no usado porque persiste un fallo compilado en resortes). | Inspección directa del código fuente de `pycufsm 0.2.0`: confirmado que `c_section` deja el labio superior más corto en `t` (`d-t - (d-l+t/2) = l - 3t/2` vs `l - t/2` abajo), `parche_modos_multiples_m` solo corrige el buffer `uniform_shapes`, y NumPy 2 rompe conversiones a escalar. **Propuesta:** listar explícitamente los 4 defectos en `REVIEW.md`. |
| **A5** | **correcto** | Ninguno. La sensibilidad al refinamiento de malla está acotada en el rango declarado. | Revisado `validacion/v03_resultados.json`: en 6 perfiles con doble densidad de malla (`lado/16`, esquinas `11,25°`), `PcrD(Lcr_mano)` varía entre `0,9990` y `1,0005` (`≤ 0,10 %`). |
| **A6** | **dudoso** | Usar FSM en `Lcr_mano` es defendible según CF06-1 §3.3.2 cuando el mínimo distorsional no es nítido. Sin embargo, `REVIEW.md` reporta `Pcrd(Lcr_mano)/Pcrd(mínimo) = 1,0015 (0,998–1,012)` sin aclarar que ese cociente excluye los ~23 perfiles que no tienen mínimo distorsional en la curva firma. | Comprobado sobre `results/f2/actions` y `results/f2m/actions`: en `Lcr_mano`, `tipo_modo` clasifica como `D` a **88/88** en compresión, **28/28** con un solo mínimo en flexión y **17/17** controlados en flexión. **Propuesta:** aclarar el denominador (`n` con mínimo nítido) en `REVIEW.md` y `borrador-es.md`. |
| **A7** | **correcto** | Ninguno. El método de pared delgada y el polígono exacto coinciden dentro de `0,4 %` en `Sx` y a 4 cifras en cocientes esquina/nominal. | Ejecutado `validacion/v07_My_poligono.py`: `G100x50x25x5` (`0,7731` vs `0,7731`), `G60x30x10x2` (`0,7812` vs `0,7813`), `G80x40x15x3` (`0,7912` vs `0,7913`), `G125x50x15x2` (`0,8525` vs `0,8525`). |
| **B1** | **incorrecto** | Inconsistencia numérica interna: aplicando `Pnd_Lmano_N < Py_N` sobre `results/f2/actions`, controlan **69/88** perfiles, no **68/88**. El perfil `G150x50x20x4` tiene `Pnd/Py = 0,999096 < 1` (`λd = 0,5618 > 0,561`), pero fue filtrado por `Pnd_sobre_Py >= 0.999` en `validacion/v03_controles_f2.py:98`. Además, **B3** sí incluye los 69 perfiles. | Conteo directo sobre `results/f2/actions/sens_shard*.csv`: `69` perfiles con `Pnd < Py`, `68` con `Pnd/Py < 0,999`. **Propuesta:** unificar en `69` (o documentar el umbral `0,999`) en B1, B2, B3 y `borrador-es.md`. |
| **B2** | **dudoso** | (1) Con `n = 69` (`G150x50x20x4`), `R = 3e` baja hasta **`0,960`** (`0,9598`), no `0,965` (que corresponde a `n = 68`). (2) Faltan tolerancias de §6.1: **§6.1.9** (paralelismo entre alas `±2°`, asimétrico; `nodos_g` solo varía `±2°` simétrico) y tolerancias longitudinales (arqueo/revirado). (3) Para los 6 perfiles con `e = 6 mm` (`e > 5 mm`), `f2_sensibilidad.py` usa `tb = 2,0 mm`. | Verificado sobre `results/f2/actions`: `e-5%` `0,9201–0,9499`, `c-` `0,9507–0,9893`, `R=3e` `0,9598–1,0003` (`n=69`) / `0,9645–1,0003` (`n=68`), `ala±2°` `0,9978–1,0020`. **Propuesta:** verificar §6.1.6 para `e > 5 mm` en la norma impresa y mencionar §6.1.9 como limitación geométrica simétrica. |
| **B3** | **correcto** | Ninguno en el cálculo (salvo alinear el rótulo `68` vs `69` con B1). | Verificado `results/f3/actions/*.csv`: `0,8405–0,9204` (media `0,8733` en 69 perfiles; `0,8732` en 68). Además, la corrida `f2_sensibilidad.py --solo G203x89x20x2` coincide dígito a dígito con `sens_shard6.csv`. |
| **B4** | **dudoso** | Signo invertido o convención no declarada: en `results/f3/actions` (`n = 69`), `Pnd_esq_rel - Pnd_lineal_rel` va de **`-0,44 %` a `+1,37 %`** (`-0,0044` a `+0,0137`), mientras `REVIEW.md` B4 reporta **`-1,5 % a +0,5 %`** (que corresponde a `lineal - real`, redondeado). | Cálculo directo de `Pnd_esq_rel - Pnd_lineal_rel` en `results/f3/actions/*.csv`. **Propuesta:** escribir explícitamente `error = lineal - real` o invertir el intervalo a `-0,4 % a +1,4 %`. |
| **B5** | **correcto** | Ninguno. La sobreestimación de la derivada respecto al labio por la fórmula a mano está demostrada simbólica y numéricamente. | Verificado en `validacion/v03_resultados.json`: cociente medio `1,53×` (mín. `1,13`, máx. `4,3`). |
| **B6** | **dudoso** | (1) Supuestos fuertes no medidos: variables normales, centradas en el nominal e independientes (en planta existen sesgos y correlaciones). (2) `f5_montecarlo_lineal.py` corrió sobre las **88** filas de `results/f4/sensibilidades_auditoria.csv` (incluye 19 perfiles con `Pnd = Py`), aunque los rangos de `REVIEW.md` (`0,019–0,042`) corresponden al subconjunto de 68/69 (`k=3` mín. `0,0188`; `k=2` máx. `0,0424`; sobre 88 es `0,0179–0,0424`). | Inspección de `scripts/f5_montecarlo_lineal.py` y `results/f5/montecarlo_lineal.csv` (`n=68/69/88`). **Propuesta:** filtrar por `Pnd < Py` en `f5` y enfatizar su carácter exploratorio en el texto. |
| **B7** | **dudoso** | Como conjetura (`H`), es coherente con B2 + B9, pero no hay datos públicos ecuatorianos de espesor (`BMT`) ni de geometría local, y Zhao & Schafer (2016/2017) no midieron espesor. No se puede afirmar en general que los sesgos geométricos de fabricación "no son dañinos" fuera de las dos secciones estadounidenses medidas. | Revisión cruzada de `results/f2`, `results/f7` y Zhao & Schafer (2016). **Propuesta:** formular B7 estrictamente como hipótesis prioritaria de muestreo y ensayos para Ecuador. |
| **B8** | **correcto** | Ninguno. | Verificado en `results/f2_fy340/actions` (`79/88` perfiles con `Pnd < Py`) y `results/f3_fy340/esquina_lineal.csv` (`0,839–0,907`). |
| **B9** | **correcto** | Ninguno. En `scripts/f7_sesgo_publicado.py`, las desviaciones de `H, B, D, r` y la asignación de ángulos (`θ1, θ2` ala-labio; `θ3, θ4` ala-alma) y el signo negativo de `al` (`-11,0°`, `-8,5°` cerrando el labio hacia adentro en `nodos_g`) coinciden exactamente con las Tablas 2a y 2b de Zhao & Schafer (2016, CCFSS). | Contraste directo contra Zhao & Schafer (2016, CCFSS, pp. 13–15) y verificación de `results/f7/actions` (compresión `n=69`: `0,993–1,036` y `1,005–1,061`; flexión `n=17`: `0,974–1,004` y `1,017–1,053`). |
| **C1** | **correcto** | Ninguno. | Verificado en `results/f2m/actions/*.csv`: `17/88` perfiles con `Mnd < My` (series `×89×20`, `h = 254–305 mm`). |
| **C2** | **correcto** | Ninguno. | Verificado en `results/f3m/actions/*.csv`: `0,8499–0,8703` (media `0,8629`) en esos 17 perfiles. |
| **C3** | **correcto** | Ninguno. Coincide la reducción de `My` por esquina de tolerancias entre `results/f3m` y el polígono independiente. | Verificado `results/f3m/actions` y `v07_My_poligono.py`: `G100x50x25x5` = `0,7731` (`-22,7 %`), `G60x30x10x2` = `0,7813`, `G80x40x15x3` = `0,7913`. |
| **C4** | **dudoso** | Solo se evaluaron 4 perfiles y únicamente las dos cotas extremas (`k_φ = 0` e `∞`), sin rigidez finita de tornillería/panel debido al fallo de resortes en `pyCUFSM 0.2.0`; además aplica solo a succión (ala libre comprimida). | Inspección de `scripts/f6x_restriccion_panel.py` y `results/f6x/panel.csv` (`Mnd_esq_rel` entre `0,8417` y `0,8604`). **Propuesta:** mantenerlo como nota exploratoria de cota inferior/superior, no como resultado general de catálogo. |
| **D1** | **correcto** | Ninguno. | Verificado en `validacion/v04_resultados.json` y `v05_resultados.json` (23 columnas de Santos 2017, COPPE/UFRJ): `PcrD(ANSYS)` queda entre apoyo simple (`0,76×`) y empotramiento (`1,43×`, mediana). |
| **D2** | **correcto** | Ninguno. Presentar B y C como cocientes relativos (`esquina / nominal`) cancela el sesgo sistemático del modelo respecto a los ensayos (`Pu/Pnd = 0,79` con apoyos simples). | Verificado en `validacion/v05_resultados.json` y `borrador-es.md` §3. |

---

## 2. Referencias que faltan o chocan, novedad y privacidad

### Referencias faltantes o incompletas para el paper
1. **AISI S100 (2016/2024)** y **AISI S240 / ASTM C955**: necesarias para citar formalmente las curvas DSM vigentes y las tolerancias de EE. UU. comparadas con la INEN 1623.
2. **EN 1090-2**: citada en `borrador-es.md` §5 ("tolerancias esenciales"), pero ausente de la lista de referencias.
3. **Zeinoddini & Schafer (2011)**: *"Global imperfections and dimensional variations in cold-formed steel members"*, Int. J. Struct. Stab. Dyn. / SSRC (figura como pendiente de lectura completa en el diario del 2026-12-08).
4. **Sadovský & Kriváček (2017)** (*J. Constr. Steel Res.*, `10.1016/j.jcsr.2016.10.006`) y **Aktepe & Guldur Erkal (2023)** (*J. Constr. Steel Res.*, `10.1016/j.jcsr.2023.107942`): antecedentes relevantes sobre imperfecciones geométricas medidas y sensibilidad al pandeo; conviene citarlos para acotar el estado del arte.
5. **Zhao & Schafer (2017, SSRC)**: completar título exacto y URL estable (`aisc.org`) en la bibliografía final.

### Novedad
La búsqueda en la literatura abierta (Fischer & Schafer 2016, Zhao & Schafer 2016/2017, Zeinoddini & Schafer 2011, Sadovský & Kriváček 2017, Aktepe & Guldur Erkal 2023 y actas CCFSS / Wei-Wen Yu) confirma que **no existe un estudio publicado** que evalúe dimensión por dimensión la caja completa de tolerancias de una norma nacional (NTE INEN 1623, 88 perfiles en compresión y flexión) vinculándola con una tabla de sensibilidades y una herramienta reproducible para auditoría de lote. El antecedente más cercano sigue siendo Fischer & Schafer (2016, SSRC), que usa Monte Carlo sobre 3 secciones con tolerancias de EE. UU. sin criterio de auditoría.

### Privacidad
Revisión exhaustiva del repositorio (`git grep` sobre todo el árbol): **no existen** nombres de fabricantes, informes de auditoría, códigos de lote, mediciones privadas ni firmas. Las únicas menciones a auditoría corresponden al marco metodológico de la norma y a la decisión explícita de excluir datos privados.

---

## 3. Salida de las validaciones ejecutadas

Entorno: Python 3.12, `numpy==1.26.4`, `scipy==1.13.1`, `pycufsm==0.2.0`. Todos los scripts terminaron con código de salida `0`.

### `validacion/v01_dsm_guide.py`
```text
{
 "a_Pnd_kip": 19.577,
 "a_Pnl_kip": 19.39,
 "b_PcrL_sobre_Py": 0.1215,
 "c_euler_L_in": [
  {"L_in": 100, "Pcr_FSM_kip": 340.66, "Pcr_Euler_kip": 388.3, "error_pct": -12.27},
  {"L_in": 200, "Pcr_FSM_kip": 104.3, "Pcr_Euler_kip": 105.15, "error_pct": -0.803},
  {"L_in": 400, "Pcr_FSM_kip": 36.22, "Pcr_Euler_kip": 36.2, "error_pct": 0.0435},
  {"L_in": 800, "Pcr_FSM_kip": 14.37, "Pcr_Euler_kip": 14.35, "error_pct": 0.1271}
 ]
}
```

### `validacion/v02_mano.py`
```text
Propiedades de ala (9CS2.5x059):
  Af     = 0.1878855    (pub 0.188)
  Jf     = 0.00021801   (pub 0.000218)
  Ixf    = 0.0067094    (pub 0.0067)
  Iyf    = 0.121599     (pub 0.122)
  Ixyf   = 0.015256     (pub 0.015)
  xof    = 0.93554      (pub 0.94)
  hxf    = -1.50546     (pub -1.51)
  Lcr    = 28.5196      (pub 28.52)
  kphife = 0.15412      (pub 0.154)
  kphifg = 0.0070762    (pub 0.0071)
  kphiwe = 0.12411      (pub 0.124)
  kphiwg = 0.0085285    (pub 0.0085)
  fcrd   = 17.8300      (pub 17.83)
  Pcrd   = 16.1056      (pub 16.11)
FSM_en_Lcr_mano: PcrD_Py = 0.274456 (pub 0.27)
```

### `validacion/v06_viga.py`
```text
DSM viga Ej. 8.1-1: Mnd = 93.0085 kip-in (pub 93)
DSM viga Ej. 8.2-1: Mnd = 103.0504 kip-in (pub 103)
Solucion a mano viga (9CS2.5x059):
  Lcr = 25.7830 (pub 25.78), kphife = 0.2225 (pub 0.22), kphifg = 0.0086580 (pub 0.0087)
  kphiwe = 0.2098 (pub 0.21), kphiwg = 0.0017831 (pub 0.0018)
  fcrd = 41.4103 (pub 41.41), Mcrd = 94.7882 (pub 94.784)
FSM flexion:
  Mcrl/My = 0.6679 (pub 0.67), Mcrd/My = 0.8510 (pub 0.85), Mcrd/My en Lmano = 0.8507
```

### `validacion/v07_My_poligono.py`
```text
G60x30x10x2   : pared delgada = 0.7812 | poligono = 0.7813
G100x50x25x5  : pared delgada = 0.7731 | poligono = 0.7731
G80x40x15x3   : pared delgada = 0.7912 | poligono = 0.7913
G125x50x15x2  : pared delgada = 0.8525 | poligono = 0.8525
```

### `scripts/f2_sensibilidad.py --solo G203x89x20x2`
- Salida estándar: `G203x89x20x2 listo`
- Comparación contra `results/f2/actions/sens_shard6.csv` (15 variantes de `G203x89x20x2`): **coincidencia exacta dígito a dígito** en todas las columnas (`A_mm2`, `Py_N`, `Lcr_mano_mm`, `PcrD_mano_N`, `PcrD_Lmano_N`, `Pnd_Lmano_N`, `LcrD_min_mm`, `PcrD_min_N`, `Pnd_min_N`, `PcrL_N`, `minimos`).
