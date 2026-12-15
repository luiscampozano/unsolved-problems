#!/usr/bin/env bash
# Reproduce todo el problema de Fitch desde cero y comprueba que los resultados guardados no cambian.
# Requisitos: elan (Lean 4), Python 3 con z3-solver==5.4.1.0. Isabelle es opcional (lo corre el workflow).
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")"
echo "== Z3 (regenera resultados/*.json y lean/Fitch/Contramodelos.lean)"
for f in z3/menu_piezas.py z3/fan_global.py z3/paraconsistente.py z3/fan_humberstone.py z3/idealizacion.py z3/tennant_sintactico.py z3/dummett.py z3/tennant_z3.py z3/tennant_nucleo_insat.py z3/paraconsistente_material.py; do
  echo "-- $f"; python3 -I "$f" > /dev/null
done
echo "== Lean 4"
cd lean
lake build
{ echo 'import Fitch'; while read -r n; do [ -n "$n" ] && echo "#print axioms $n"; done < teoremas.txt; } > /tmp/ax_fitch.lean
lake env lean /tmp/ax_fitch.lean > ../resultados/axiomas.txt
if grep -q sorryAx ../resultados/axiomas.txt; then echo "HAY sorry"; exit 1; fi
cd ..
echo "== ¿Cambió algo respecto a lo guardado en git?"
if git diff --quiet -- resultados ':!resultados/no_deterministas' lean/Fitch/Contramodelos.lean lean/Fitch/Paraconsistente.lean lean/Fitch/ParaconsistenteMaterial.lean; then
  echo "OK: todo reproduce idéntico ($(grep -c . resultados/axiomas.txt) teoremas revisados, sin sorry)."
else
  echo "DIFERENCIAS:"; git --no-pager diff --stat -- resultados ':!resultados/no_deterministas' lean/Fitch; exit 1
fi
