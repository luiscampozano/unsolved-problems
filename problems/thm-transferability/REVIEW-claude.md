# Revisión cruzada (Claude) — Transferibilidad de modelos de THM

**Fecha:** 2026-11-29 · **Revisor:** Claude (claude-opus-5-5) · **Objeto:** `ANALYSIS.md`, `scripts/01–05`, `results/`

## Veredicto
**El núcleo se sostiene y se reproduce; hay que corregir cuatro afirmaciones antes del paper.**
Descargué de nuevo `DBPICR_Aux1` (EPA), exporté las tablas con mdbtools y corrí los scripts 01→05: todas las cifras principales salen idénticas (LOUO de los cuatro modelos, transferencia SW→GW, varianza residual por planta). Las unidades están bien manejadas: en el ICR el bromuro está en mg/L (`Br_ppmBr`), el tiempo en horas (`Dist_Sys_Time_hrs`) y los THM en µg/L (`TTHM_ppb`), según la guía de usuario.

Los chequeos independientes están en `review/review_checks.py` y sus resultados en `review/claude_review_checks.json`.

## Hallazgos

### 1. El "53,1 % irreducible" está sobrestimado y mal nombrado (importante)
El 0,531 se calcula como varianza de las medias por planta ÷ varianza total. Esa cuenta mete en la parte "entre plantas" el ruido de cada media (con ~6,5 muestras por planta). Con el estimador ANOVA de efectos aleatorios, la fracción entre plantas es **0,45 (IC 95 % por bootstrap de empresas: 0,31–0,55)**.
Además, "irreducible" no corresponde: es heterogeneidad entre plantas **que las variables del ICR no explican**, no un límite físico. Propuesta de texto: *"entre un tercio y la mitad del error restante es un sesgo propio de cada planta que las variables rutinarias no capturan"*.

### 2. La mejora SW→GW de −27,8 % no está demostrada (importante)
- Son **38 muestras de solo 14 empresas** subterráneas. Con bootstrap por empresa, el cambio de RMSE del modelo cinético frente a Amy es **IC 95 % [−37 %, +2 %]** (el modelo cinético gana en el 96,7 % de las réplicas). Es un indicio fuerte, no una demostración.
- Casi toda la ganancia viene de `FCL2_SDS`, el cloro residual medido **al final de la misma prueba SDS** en la que se miden los THM. Sin esa variable, el RMSE del modelo cinético en agua subterránea es **31,7 µg/L** (−9 % frente a Amy), no 25,1. El modelo sirve para explicar el mecanismo, pero no es un predictor *a priori* desde el agua cruda. Hay que decirlo explícitamente.

### 3. La degradación de +64,6 % entre regiones compara peras con manzanas
El RMSE de 11,35 µg/L de la Región 4 es **dentro de la muestra de ajuste**; el de 18,68 µg/L es fuera de muestra. La comparación justa es LOUO dentro de la Región 4: **15,50 µg/L (R² = 0,27)**. Entonces la degradación al cambiar de región es **+20,5 %**, no +64,6 %.

### 4. Ecuaciones publicadas: verificar contra los originales
- **Amy et al. (1987):** las revisiones secundarias no coinciden en la unidad de salida (µg/L o µmol/L). Si fuera µmol/L, convertida con la masa molar del cloroformo, el RMSE baja de 51,2 a **31,2 µg/L** (sigue subestimando, sesgo −24 µg/L). Hay que leer el artículo original (JAWWA 79(7):89–97) antes de afirmar un "colapso".
- **Amy et al. (1998):** el código usa exponente de tiempo **0,363**; en las citas habituales aparece **0,263**. Verificar en el informe EPA original.

### 5. Reproducibilidad del repo (corregir antes del DOI)
- `01_ingest_icr.py` no genera `01_audit_summary.json`; ningún script commiteado genera los campos `coefficients` (02) ni `one_sample_local_anchoring` (04). Por lo tanto, la afirmación "anclar con 1 muestra empeora el error (20,93 → 23,69)" **no se puede reproducir desde el repo**.
- El paso de exportar la base Access a CSV (`mdb-export`) no está en un script, y las rutas (`thm_work/…`) no coinciden con la carpeta del repo (`results/`).
- Las figuras usan números escritos a mano en el código (R², RMSE) en lugar de leerlos de los JSON; solo se subió la figura 2 de 3.

## Lo que queda firme
- Copiar una ecuación de la literatura sin recalibrar da errores grandes frente al límite de 80 µg/L.
- Fuera de la planta de ajuste (LOUO), ningún modelo con datos rutinarios pasa de R² ≈ 0,53 (HGBR), y el boosting apenas gana +0,03 sobre un log-lineal tipo Amy.
- Un modelo calibrado en agua superficial **sobreestima** en agua subterránea (sesgo de +25 a +33 µg/L).
- Una parte grande del error (≈ 0,31–0,55) es un sesgo persistente por planta.

## Antes de redactar el paper
1. Reemplazar el ICC por el estimador ANOVA con su IC y quitar "irreducible".
2. Reportar SW→GW con IC por empresa y separar las variantes con y sin `FCL2_SDS`.
3. Rehacer la comparación por regiones con LOUO dentro de la región.
4. Confirmar las ecuaciones de Amy 1987 y 1998 en las fuentes originales.
5. Subir los scripts que generan todos los JSON (incluido el anclaje con 1 muestra), automatizar la exportación desde Access y hacer que las figuras lean los JSON.

---

## Segunda ronda (2026-11-29, tras las correcciones de Gemini)
Corrí desde cero `00` → `05` en una carpeta limpia con los datos de la EPA: **todas las cifras del `ANALYSIS.md` corregido se reproducen** (ICC ANOVA 0,451 con IC 0,314–0,547; SW→GW con 14 empresas e IC [−37,1 %, +2,5 %]; variante sin `FCL2_SDS` 31,68 µg/L; LOUO intrarregional 15,50 µg/L y degradación +20,5 %; anclaje con 1 muestra 20,93 → 23,69 µg/L, ahora generado por el script). Los cinco hallazgos de la primera ronda quedan atendidos.

Ajustes que hice yo en esta ronda:
1. `00_download_and_export.sh` descargaba haciéndose pasar por el rastreador de Google (`User-Agent: Google-Agent`). Lo quité: la descarga directa de la EPA funciona sin disfrazar la identidad.
2. Los JSON commiteados de `01` y `03` no coincidían con lo que generan los scripts actuales (campos faltantes) y faltaban las figuras 1 y 3: los reemplacé por la salida de la corrida limpia.
3. Nota en la tabla: la fila del cinético *a priori* en LOUO coincide con la del cinético con `FCL2_SDS` por casualidad (0,3794 frente a 0,3792), no por copia.

Pendiente antes de Zenodo (no se puede cerrar desde el código):
- **Citar con página** el origen de la unidad µmol/L de Amy et al. (1987, JAWWA 79(7):89–97) y la ecuación de Amy et al. (1998) con t^0,263 del manual del EPA WTP Model v2.0. No pude verificar ninguna de las dos en fuentes primarias accesibles; si no se confirman, el paper debe presentar ambas variantes como supuestos.

**Veredicto:** listo para redactar el paper, con ese pendiente de citas.

---

## Pendiente de citas: cerrado (2026-11-29)
- **Amy et al. (1987):** Rodriguez, Sérodes y Morin (2000), *J. Water Supply Res. Technol.–AQUA* 49(2):57–73, tabla 1, da la salida en **µmol/L** y el bromuro en **µg/L** (el script anterior usaba mg/L). Con la masa molar medida de cada muestra: RMSE 24,53 µg/L.
- **Amy et al. (1998):** el manual del EPA WTP Model v2.0 (2001) confirma **t^0,263** (ec. 5-130, p. 91). Pero esa es la ecuación para **agua cruda**; para agua tratada el manual usa la ec. 5-138 (p. 95), que es la adecuada para las muestras del ICR. Resultado: RMSE 26,94 µg/L; solo el 29,8 % de las muestras está dentro de los límites de calibración.
- **Sohn et al. (2004), versión UV254:** no se encontró en ninguna fuente primaria; se retiró del análisis.
- Script nuevo: `scripts/06_published_equations_verified.py`. La conclusión no cambia: todas las ecuaciones publicadas subestiman (sesgo −11,7 a −17,5 µg/L) y tienen RMSE de 24,5–27 µg/L.
