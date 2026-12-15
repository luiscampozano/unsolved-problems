#!/usr/bin/env bash
# Reproduce todo el problema del tranvía: mapa en Python + Z3, sensibilidad, Lean. Termina en "TODO OK".
set -euo pipefail
cd "$(dirname "$0")"
python3 -c "import z3" 2>/dev/null || pip install z3-solver
python3 -I z3/f3_mapa.py
python3 -I z3/f3b_implica.py
python3 -I z3/f3c_informe.py
python3 -I z3/f5_sensibilidad.py        # ~10 min
python3 -I z3/gen_lean.py
python3 -I z3/gen_lean_robustez.py
git diff --quiet -- lean/Tranvia/Mapa.lean || { echo "Mapa.lean regenerado difiere del versionado"; exit 1; }
cd lean
command -v lake >/dev/null || { curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none; export PATH=$HOME/.elan/bin:$PATH; }
lake exe cache get
lake build
{ echo 'import Tranvia'; while read -r n; do [ -n "$n" ] && echo "#print axioms $n"; done < teoremas.txt; } > /tmp/tranvia_ax.lean
lake env lean /tmp/tranvia_ax.lean | tee /tmp/tranvia_ax.out
! grep -q sorryAx /tmp/tranvia_ax.out
! grep -rn --include=*.lean -w sorry Tranvia Tranvia.lean
echo "TODO OK: $(grep -cE 'depends on axioms|does not depend on any axioms' /tmp/tranvia_ax.out) teoremas sin sorry"
