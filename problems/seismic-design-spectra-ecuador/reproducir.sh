#!/usr/bin/env bash
# Reproduce todo el problema desde cero (datos públicos de IRIS/EarthScope y USGS).
# Requisitos: pip install -r requirements.txt   (OpenQuake: pip install --no-deps openquake.engine + deps listadas)
set -euo pipefail
cd "$(dirname "$0")"
ok=0; falla=0
chk(){ if eval "$2"; then echo "OK   $1"; ok=$((ok+1)); else echo "FALLA $1"; falla=$((falla+1)); fi; }
python3 validacion/v01_v02_pruebas.py | tail -1 | grep -q "TODO OK"; chk "v01-v02 NEC y espectros" true
python3 scripts/f0_descarga_iris.py >/dev/null 2>&1; chk "F0 descarga (>=140 registros)" '[ $(ls data/raw/*.mseed | wc -l) -ge 140 ]'
python3 scripts/f0_vs30_pendiente.py >/dev/null; chk "F0 Vs30 por pendiente (9 estaciones)" '[ $(($(wc -l < data/catalog/vs30_pendiente.csv)-1)) -eq 9 ]'
python3 scripts/f1_procesar.py >/dev/null 2>&1; chk "F1 136 registros aceptados" '[ $(($(wc -l < results/f1_im.csv)-1)) -eq 136 ]'
python3 scripts/f1b_control_sensores.py >/dev/null 2>&1; chk "F1b 48 registros verificables" 'python3 -c "import pandas as p;import sys;sys.exit(0 if p.read_csv(\"results/f1b_control.csv\").verificable.sum()==48 else 1)"'
python3 scripts/f3_analisis.py >/dev/null 2>&1; chk "F3 resumen generado" '[ -s results/f3_resumen.json ]'
chk "S1 ningún registro verificable supera la NEC" 'python3 -c "import json,sys;r=json.load(open(\"results/f3_resumen.json\"));sys.exit(0 if r[\"S1\"][\"pendiente\"][\"frac_R_mayor_1\"]==0 else 1)"'
chk "S3 mejor GMPE de interfase = BC Hydro" 'grep -q "AbrahamsonEtAl2015SInter" <(python3 -c "import json;print(json.load(open(\"results/f3_resumen.json\"))[\"S3_mejor_por_tipo\"][\"interfase\"])")'
python3 scripts/f3b_sensibilidad_t0.py >/dev/null; chk "F3b rama T0 no cambia S1" 'python3 -c "import json,sys;r=json.load(open(\"results/f3b_t0.json\"))[\"verificables_pendiente\"];sys.exit(0 if r[\"frac_R_t0_mayor_1\"]==0 and abs(r[\"max_R_t0\"]-r[\"max_R\"])<1e-12 else 1)"'
python3 scripts/f4_figuras.py >/dev/null 2>&1; chk "F4 figuras" '[ $(ls figuras/*.png | wc -l) -ge 4 ]'
echo "checks OK=$ok FALLAS=$falla"; [ $falla -eq 0 ] && echo "TODO OK"
