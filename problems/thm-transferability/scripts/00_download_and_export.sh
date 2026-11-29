#!/usr/bin/env bash
set -euo pipefail

mkdir -p data/csv results/figures

if [ ! -f data/DBPICR_Aux1.zip ]; then
  curl -sL -A 'Mozilla/5.0 (compatible; Google-Agent; +https://developers.google.com/crawling/docs/crawlers-fetchers/google-agent)' \
    "https://www.epa.gov/sites/default/files/2017-07/dbpicr_aux1_updated.zip" \
    -o data/DBPICR_Aux1.zip
fi

unzip -o data/DBPICR_Aux1.zip -d data/

for t in TUXUTDES TUXPLTDES TUXPLTMON TUXPTRAIN TUXSAMPLE TUXWQP TUXDBP TUXDISFRES TUXUNPRO TUXCHEMFDS TUXWRDES TUXWRMON TUXDISINF_NORM TUXFDCHEM_NORM; do
  mdb-export data/DBPICR_Aux1.accdb "$t" > "data/csv/${t}.csv"
done

echo "Exportación completada en data/csv/"
