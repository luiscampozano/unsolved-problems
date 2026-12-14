#!/usr/bin/env bash
# Reproduce TODO el análisis desde los datos crudos del repo (y del Release datos-insar), sin reutilizar resultados.
# Uso (desde problems/sea-level-gulf-guayaquil):  bash scripts/reproducir_todo.sh
# Al final compara cada CSV/JSON recalculado con la copia guardada en el repo (scripts/verificar_reproduccion.py).
set -euo pipefail
rm -rf /tmp/resultados_repo && cp -r results /tmp/resultados_repo
touch /tmp/inicio_reproduccion; sleep 1
mkdir -p cache
REL=https://github.com/luiscampozano/unsolved-problems/releases/download/datos-insar
for m in 018A_09253_131313 040D_09102_131313 040D_09302_131313; do
  [ -f cache/recortes_$m.npz ] || curl -sL --retry 5 -o cache/recortes_$m.npz $REL/recortes_$m.npz
done
python scripts/f1_tendencias.py
python scripts/f1b_escalones_sensibilidad.py
python scripts/f1c_eventos_base1993.py
python scripts/f4a_pleamares_la_libertad.py
python scripts/f5_ar6.py
python scripts/f2b_cierre_c3s.py
python scripts/f2c_escalon_sismo.py
python scripts/f4b_transferencia.py
python scripts/f4c_transferencia_armonica.py
python scripts/f4d_resumen_dias.py
python scripts/f1d_erfen_agosto2026.py
python scripts/f3e_sbas.py
python scripts/f3f_vertical.py
python scripts/f3g_absoluto_guec.py
F3_SIN_FILTRO=1 python scripts/f3f_vertical.py
python scripts/f3i_robustez.py
python scripts/f3h_series_zonas.py
python scripts/f3j_diagnostico_filtro.py
python scripts/verificar_reproduccion.py /tmp/resultados_repo results
