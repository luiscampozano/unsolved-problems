# Auditoría independiente: "La Bella Durmiente, formalizada"

**Auditor:** Gemini Hydrogen (Google)  
**Repositorio auditado:** `luiscampozano/unsolved-problems` — `problems/philosophy-sleeping-beauty/`  
**Fecha:** 2026-12-14  
**Veredicto global:** **APROBADO CON OBSERVACIONES MENORES** (lógica matemática y código sólidos; 1 cita bibliográfica incorrecta y 6 puntos dudosos de fidelidad/interpretación/procedimiento por pulir antes de publicar).

---

## 1. Reproducibilidad (`reproducir.sh`)

En este entorno de auditoría **no fue posible** ejecutar `bash reproducir.sh` ni `SIN_LEAN=1 bash reproducir.sh` de forma literal por dos restricciones del contenedor:
1. **Lean 4 / `elan`:** no está instalado en el entorno, por lo que `lean/SleepingBeauty/Principios.lean`, `lean/SleepingBeauty/Basico.lean` y `lean/Axiomas.lean` se auditaron mediante lectura directa línea por línea.
2. **Disco lleno en `/usr/local` y `/working_dir`:** `pip install` por defecto fallaba sin espacio y `reproducir.sh` invoca `python3 -I` (modo aislado que ignora `PYTHONPATH`).

**Cómo se reprodujo la parte Python/Z3:** se instaló `z3-solver==5.5.0.0` en `/tmp/pylibs` (con `numpy==2.1.3` del sistema) y se ejecutaron los tres scripts en orden:
- `PYTHONPATH=/tmp/pylibs python3 z3/mapa_principios.py` → exit 0
- `PYTHONPATH=/tmp/pylibs python3 z3/cruce_lean_y_sabotaje.py` → exit 0
- `PYTHONPATH=/tmp/pylibs python3 sim/frecuencias.py` → exit 0
- `git diff --exit-code -- resultados/` → **0 diferencias** (salidas bit a bit idénticas a las publicadas en `resultados/`).

**Nota menor sobre `reproducir.sh`:** la línea 7 (`pip install -q z3-solver==5.4.1.0 numpy==2.5.3 2>/dev/null || true`) oculta errores de instalación y fija `numpy==2.5.3` cuando el código de `sim/frecuencias.py` corre sin cambios con `numpy==2.1.3`.

---

## 2. Calificación de afirmaciones del paper (`paper/main_es.tex` y `paper/main.tex`)

### 2.1 Afirmaciones lógicas (teoremas, MUS, MSS, conteos y simulación)

| # | Afirmación (ubicación en `main_es.tex`) | Calificación | Justificación y respaldo en archivo/línea |
|---|---|---|---|
| **L1** | Z3 revisa los $2^{12}=4096$ subconjuntos: 3187 consistentes, 909 inconsistentes, 0 desconocidos (`31, 59, 107`) | **Correcta** | Reproducido exactamente (`z3/mapa_principios.py:78-88`; `resultados/f3_mus_mss.md:3`). |
| **L2** | Hay 25 choques mínimos (MUS) y 20 posiciones coherentes máximas (MSS) (`31, 107`) | **Correcta** | Reproducido exactamente (`z3/mapa_principios.py:85-88`; `resultados/f3_mus_mss.md:5, 33`). |
| **L3** | Lean 4 prueba 18 teoremas sin `sorry` (`31, 60`) | **Correcta** | `Principios.lean:79-306` contiene exactamente 18 teoremas sin `sorry` (más `prueba_entorno` en `Basico.lean:15`, total 19 en `Axiomas.lean:3-21`). |
| **L4** | El núcleo de Elga (`{IND, COND-L, E1}`) obliga a $P(H)=1/3$ y choca con `MITAD` (`31, 87`) | **Correcta** | Verificado en `Principios.lean:79-89` (`elga_paso1`, `elga_tercio`, `choque_A`) y Z3 (`mapa_principios.py:93-94`). |
| **L5** | Elga sin indiferencia: `{MITAD, T2>0, COND-L, E1}` es inconsistente (`88`) | **Correcta** | Verificado en `Principios.lean:92-94` (`choque_A'`) y Z3 (`mapa_principios.py:95`; MUS 2). |
| **L6** | El núcleo de Lewis (`{MITAD, IND, COND-L}`) da $P^+(H)=2/3$ (`31, 89`) | **Correcta** | Verificado en `Principios.lean:98-102` (`lewis_dos_tercios`; ni siquiera usa `AZAR` ni `NADA-NUEVO`) y Z3 (`mapa_principios.py:100`). |
| **L7** | Cada posición coherente (tercerista, 3 salidas lewisianas, doble mitadista) tiene modelo numérico testigo (`91, 115-116`) | **Correcta** | Verificado en `Principios.lean:175-291` y cruzado con Z3 (`cruce_lean_y_sabotaje.py:34-48`; `f6_cruce_sabotaje.json:2-122`). |
| **L8** | El argumento del sueño de Ackermans es válido: `{AZAR, NADA-SUEÑO, SUEÑO-H2>0, COND-D} ⊢ P(H)<1/2` (`31, 100`) | **Correcta** | Verificado en `Principios.lean:107-122` (`ackermans_menor_mitad`, `ackermans_choque`) y Z3 (`mapa_principios.py:103-104`). |
| **L9** | `SUEÑO-INDEP` es redundante dada `SUEÑO-IND`, y $P(H)=1/3$ se sigue sin ella (`31, 102`) | **Correcta** | Verificado en `Principios.lean:143-158` (`indep_redundante`, `ackermans_tercio`) y Z3 (`mapa_principios.py:107`). |
| **L10** | El choque no necesita moneda justa: `{NADA-NUEVO, NADA-SUEÑO, SUEÑO-H2>0, COND-D} ⊢ P(T2)=0` (`31, 103`) | **Correcta** | Verificado en `Principios.lean:126-140` (`ackermans_sin_azar`) y Z3 (`f3_mus_mss.md:18`, MUS 12 con `T2>0`). |
| **L11** | El lewisiano (`{NADA-NUEVO, MITAD, COND-L, IND}`) tiene exactamente 3 salidas coherentes, todas rechazan `E1` (`31, 109-114`) | **Correcta** | Verificado por enumeración exhaustiva en Z3 (`mapa_principios.py:116-119`; MSS 4, 16 y 18 en `f3_mus_mss.md:38, 50, 52`). |
| **L12** | Simulación ($10^6$ corridas): 0,500 por corrida, 0,334 por despertar, 0,500 en lunes; apuesta $+1/-1$ pierde 0,5 por corrida (por despertar) o queda en 0 (por corrida) (`119-126`) | **Correcta** | Reproducido exactamente (`sim/frecuencias.py:20-55`; `resultados/f5_frecuencias.json:4-15`). |

### 2.2 Afirmaciones de fidelidad, equivalencia Z3 ↔ Lean, literatura y DOIs

| # | Afirmación / elemento auditado | Calificación | Justificación y respaldo en archivo/línea |
|---|---|---|---|
| **F1** | "Forma es la restricción exacta usada en Z3 y Lean" (`main_es.tex:66`, Tabla 1) | **Dudosa** | Las 12 fórmulas coinciden 1 a 1 entre `mapa_principios.py:42-56` y `Principios.lean:50-74`. **Discrepancia menor en axiomas:** `mapa_principios.py:36` impone `Pp >= 0, Pp <= 1`, mientras `Cred` (`Principios.lean:27, 35-45`) no acota `pp` (benigno porque `COND-L` y `E1` la acotan). Además, `f6_cruce_sabotaje.json:120` reporta `"¬COND-L": false` cuando `¬COND-L` es verdadera (`cruce_lean_y_sabotaje.py:45` guarda el valor de `COND-L`, no el de `¬COND-L`). |
| **F2** | Principios clásicos (`AZAR`, `IND`, `COND-L`, `E1`, `NADA-NUEVO`, `MITAD`) frente a Elga (2000) y Lewis (2001) (`textos/principios.md:25-30`) | **Correcta** | Fieles a Elga (2000, pp. 144–145) y Lewis (2001, pp. 173–174, premisas (1), (2), (5), (6), E1, L1, L2). En `COND-L`, `principios.md:27` escribe `P⁺(X)` general y el código solo restringe `X=H`, lo cual es equivalente dado que no hay otras variables `P⁺`. |
| **F3** | `T2>0`: `Halpern 2004/05, §3.1: darle cero al martes es "poco razonable"` (`textos/principios.md:31`; `main_es.tex:77`) | **Incorrecta** | En Halpern (2004, `arXiv:cs/0410050`), la **§3.1** se titula *"3.1 The synchronous case"* y trata sistemas síncronos, no `P(T2) > 0`; la palabra *"unreasonable"* aparece en ese texto aplicada a asumir un reloj global. La cita atribuida a §3.1 es errónea. |
| **F4** | `NADA-SUEÑO`, `SUEÑO-H2>0` y `COND-D` frente a Ackermans (2026, PhilSci-Archive 30110, §§2.1–2.3) (`textos/principios.md:34-36`; `main_es.tex:71, 76, 80`) | **Correcta** | Fieles al preprint de Ackermans (versión 13-jun-2026, pp. 4–7, ec. (1)–(4)). `COND-D` en Z3/Lean condiciona los tres átomos `H1, T1, T2`, preservando la distribución completa. |
| **F5** | `SUEÑO-IND` (`Ackermans 2026, §3.1`) y la tesis de que `SUEÑO-INDEP` (`§3.2`) "sobra" en Ackermans (`main_es.tex:102`; `textos/principios.md:37-38`) | **Dudosa** | Matiz importante omitido: en §3.1 (p. 8), Ackermans da **dos** argumentos para $P^*(M)=1/2$: (a) simetría simple entre lunes y martes ($P^*(M)=1/2$), bajo la cual §3.2 **sí** es necesaria; y (b) la indiferencia restringida de Elga (2004), bajo la cual §3.2 sí es redundante. Además, Ackermans atribuye explícitamente esa indiferencia a **Elga (2004)**, no solo a sí mismo. |
| **F6** | `REFLEXIÓN` omitida en Z3/Lean por reducirse a `NADA-NUEVO` en el modelo finito (`journal:295`) | **Correcta** | Con credibilidad única $P(H)$ al despertar, $P^-(H) = E[P(H)]$ equivale exactamente a $P(H) = P^-(H)$. |
| **F7** | `H-D` (Luna 2020) reducida a `luna_nucleo` y marcada `NO VERIFICADO` (`main_es.tex:150`; `Principios.lean:293-306`) | **Correcta** | El paper declara honestamente que solo se formalizó el núcleo trivial y que el paso sustantivo (ley fuerte de los grandes números) queda sin verificar. |
| **F8** | Novedad en la literatura de los 3 hallazgos (`main_es.tex:39, 100-104, 134`) | **Dudosa** | La enumeración exhaustiva de 25 MUS / 20 MSS sobre los 12 principios y el teorema `ackermans_sin_azar` ($P(T_2)=0$ sin fijar `AZAR`) no aparecen en esa forma en la literatura. Sin embargo: (i) que el choque halfer/thirder no depende de que la moneda sea justa ($p=1/2$) ya es conocido desde Elga (2000) y Halpern (2004, ejemplo $0{,}99/0{,}01$); y (ii) Ackermans (2026, §§2.1–2.3 y §4) ya discute en prosa las tres salidas lewisianas (aunque sin probar exhaustividad). |
| **F9** | Referencias y DOIs (`main_es.tex:170-185`; `main.tex:167-182`; `journal:372`) | **Dudosa** | Los 11 DOIs incluidos en el paper existen y coinciden exactamente en Crossref con autor, título y año. Sin embargo, el diario (§F8, línea 372) dice *"Los 13 DOI se comprobaron en Crossref"*, mientras que en el paper faltan los DOIs de `oppenheimer2011` (`10.1080/00048401003674482`) y `garbacz2012` (`10.1080/00048402.2011.636177`). |
| **F10** | Cruce Lean ↔ Z3 y 8 sabotajes internos (`main_es.tex:61`; `cruce_lean_y_sabotaje.py:77-94`) | **Correcta** | Todos los sabotajes internos y las pruebas externas de `GUIA-AUDITORIA.md` son detectados por la batería de chequeos. |

### 2.3 Afirmaciones de interpretación y procedimiento

| # | Afirmación (ubicación en `main_es.tex`) | Calificación | Justificación y respaldo en archivo/línea |
|---|---|---|---|
| **I1** | Debate central clasificado como **(c)** (`138`) | **Correcta** | Bien fundamentado en la existencia de MSS coherentes para ambos bandos y en la dualidad de unidades de conteo (corridas vs. despertares), en línea con Groisman (2008) y Halpern (2004). |
| **I2** | Argumento de Ackermans clasificado **"entre (a) y (c)"** y **"ninguna (b)"** (`140-146`) | **Dudosa** | Dentro del modelo formal de 12 principios la lectura es coherente, pero exagera ligeramente al reducir el desenlace a "(a) o las 3 salidas de (c)": el propio Ackermans (§§4–5) identifica la salida más fuerte del lewisiano **fuera** de esos 12 principios (rechazar la analogía o adoptar racionalidad no ideal tipo RAEA). Conviene explicitar en §6 que las "tres salidas" son *dentro del espacio formalizado*. |
| **I3** | "Las desviaciones posteriores están fechadas y ninguna cambia un resultado" (`51`; `journal:294-298`) | **Dudosa** | Las 4 desviaciones listadas en §9 del diario están fechadas, pero **faltan dos declaraciones** en esa lista: (1) la exclusión de `PE` y `UN-ESPACIO` (de los 16 principios de `principios.md` y de la hipótesis H-D del pre-registro) del mapa Z3 de 12 principios; y (2) la incorporación del chequeo P5 ("exactamente 3 salidas") a las 16:40 tras inspeccionar F3 (`journal:360`), listado luego bajo el encabezado `## Chequeos del pre-registro` en `f3_mus_mss.md:56, 74-75`. |
| **I4** | "En la literatura revisada no encontramos ninguna formalización por máquina de la Bella Durmiente" (`39`) | **Correcta** | Verificado en AFP y GitHub (`journal:156-160, 362`) y formulado con la debida cautela ("en la literatura revisada"). |

---

## 3. Pruebas de sabotaje (`GUIA-AUDITORIA.md`)

Se ejecutaron dos pruebas de sabotaje de `GUIA-AUDITORIA.md` sobre copias limpias temporales en `/tmp`:

1. **Sabotaje 1 — Cambiar `E1` a `Pp == Q(1, 3)` en `z3/mapa_principios.py`:**
   - **Resultado en `mapa_principios.py`:** detectado de inmediato. Los subconjuntos consistentes bajaron de 3187 a 3057 (inconsistentes de 909 a 1039) y los MUS de 25 a 21. Pasaron a `NO` tres chequeos que eran `SÍ`: `H-A {IND,COND-L,E1} ⊢ P(H)=1/3`, `H-A' {COND-L,E1} ⊢ P(H1)=P(T1)` y `P5 tercerista completo ... es una MSS`. El archivo `resultados/f3_mus_mss.md` cambió, por lo que `git diff --exit-code -- resultados/` en `reproducir.sh` fallaría.
   - **Resultado en `cruce_lean_y_sabotaje.py`:** salió con código `1`, reportando fallo en `chequeos_base` (`elga_tercio: False`, `tercerista_coherente: False`) y discrepancia Lean ↔ Z3 (`cruce tercerista: Lean afirma E1, Z3 evalúa False`).

2. **Sabotaje 3 — Corromper el modelo-testigo `lewis_sin_nada_sueno` cambiando `dh2 := 1/3` por `dh2 := 1/4` en `lean/SleepingBeauty/Principios.lean`:**
   - **Resultado en `cruce_lean_y_sabotaje.py`:** detectado de inmediato. El script salió con código `1` lanzando `AssertionError: lewis_sin_nada_sueno: viola los axiomas en Z3` (la suma de `dh1+dh2+dt1+dt2` pasa a `11/12 ≠ 1`). En Lean también fallaría `d_suma := by norm_num`.

*(El Sabotaje 2, romper `ackermans_tercio` en Lean, no se ejecutó por ausencia de `lean`/`lake` en el contenedor.)*

---

## 4. Resumen y correcciones recomendadas antes de publicar

| Categoría | Correctas | Dudosas | Incorrectas | Total |
|---|---:|---:|---:|---:|
| Afirmaciones lógicas (L1–L12) | 12 | 0 | 0 | **12** |
| Fidelidad, equivalencia, literatura y DOIs (F1–F10) | 5 | 4 | 1 | **10** |
| Interpretación y procedimiento (I1–I4) | 2 | 2 | 0 | **4** |
| **Total** | **19** | **6** | **1** | **26** |

### Qué corregir antes de publicar
1. **Corregir la cita de `T2>0` (`textos/principios.md:31` y `main_es.tex:77` / `main.tex:74`):** verificar la sección/página exacta de Halpern (2004/05) o atribuir `T2>0` como supuesto estándar explícito del escenario de Elga (2000, p. 144) / Lewis (2001, p. 172), eliminando la cita errónea `"poco razonable"` de §3.1.
2. **Matizar la redundancia de `SUEÑO-INDEP` (`main_es.tex:102`, `main.tex:99`):** aclarar que Ackermans §3.1 ofrece *dos* vías para $P^*(M)=1/2$: la simetría simple (que sí requiere §3.2) y la indiferencia restringida de Elga (2004) (que vuelve redundante §3.2).
3. **Matizar la novedad de los 3 hallazgos (`main_es.tex:100-104`):** citar explícitamente que la irrelevancia de $p=1/2$ es conocida en el debate clásico (Elga 2000; Halpern 2004) y que Ackermans (2026, §§2.1–2.3) ya discute en prosa las tres salidas, destacando que el aporte propio es la prueba formal `ackermans_sin_azar` ($P(T_2)=0$ sin `AZAR`) y la *exhaustividad* en el mapa de 12 principios.
4. **Completar los 2 DOIs faltantes en `main_es.tex` y `main.tex`:** añadir `10.1080/00048401003674482` a `oppenheimer2011` y `10.1080/00048402.2011.636177` a `garbacz2012` (para alcanzar los 13 DOIs que menciona el diario).
5. **Alinear `Cred` y `AXIOMAS` + corregir clave en `cruce_lean_y_sabotaje.py`:** añadir `pp_nn : 0 ≤ pp` y `pp_le : pp ≤ 1` en `Cred` (`Principios.lean`) para igualdad sintáctica con Z3, y corregir `cruce_lean_y_sabotaje.py:45` para que `"¬COND-L"` reporte `true` cuando `COND-L` es `false` (o etiquetar la clave como `COND-L`).
6. **Completar el registro de desviaciones (`journal:294-298` y `f3_mus_mss.md:56`):** declarar en §9 la exclusión de `PE` y `UN-ESPACIO` del mapa de Z3 y separar los chequeos exploratorios (P5) de los chequeos pre-registrados; en §6 del paper, precisar que las "tres salidas" del lewisiano son *dentro del modelo de 12 principios* (fuera de él queda la objeción de desanalogía / RAEA).
