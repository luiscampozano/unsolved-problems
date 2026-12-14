#!/usr/bin/env bash
# Reproduce todo el problema de Newcomb: Z3 y Lean. Termina en "TODO OK" o falla.
set -euo pipefail
cd "$(dirname "$0")"
python3 -c "import z3" 2>/dev/null || pip install z3-solver
for f in z3/f*.py; do python3 -I "$f"; done
cd lean
command -v lake >/dev/null || { curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none; export PATH=$HOME/.elan/bin:$PATH; }
lake exe cache get
lake build
{ echo 'import Newcomb'; while read -r n; do [ -n "$n" ] && echo "#print axioms $n"; done < teoremas.txt; } > /tmp/newcomb_ax.lean
lake env lean /tmp/newcomb_ax.lean | tee /tmp/newcomb_ax.out
! grep -q sorryAx /tmp/newcomb_ax.out
! grep -rn --include=*.lean -w sorry Newcomb Newcomb.lean
echo "TODO OK: $(grep -c 'depends on axioms' /tmp/newcomb_ax.out) teoremas sin sorry"
