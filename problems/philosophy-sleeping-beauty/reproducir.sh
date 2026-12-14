#!/usr/bin/env bash
# Reproduce todo: Z3, simulación, cruce/sabotaje y Lean. Requiere python3, git y (para Lean) elan.
# Uso: bash reproducir.sh            (todo)
#      SIN_LEAN=1 bash reproducir.sh (solo Z3 y simulación, ~30 s)
set -euo pipefail
cd "$(dirname "$0")"
pip install -q z3-solver==5.4.1.0 numpy==2.5.3 2>/dev/null || true
for f in z3/mapa_principios.py z3/cruce_lean_y_sabotaje.py sim/frecuencias.py; do
  echo "== $f"; python3 -I "$f" > /dev/null
done
git diff --exit-code -- resultados/ && echo "OK: resultados idénticos a los publicados"
if [ -z "${SIN_LEAN:-}" ]; then
  cd lean
  lake exe cache get
  lake build
  lake env lean Axiomas.lean | tee /tmp/ax_sb.out
  test "$(grep -c 'depends on axioms' /tmp/ax_sb.out)" = "$(grep -c '#print axioms' Axiomas.lean)"
  ! grep -q sorryAx /tmp/ax_sb.out
  echo "OK: $(grep -c 'depends on axioms' /tmp/ax_sb.out) teoremas sin sorry"
fi
echo "TODO OK"
