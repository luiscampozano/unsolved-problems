#!/usr/bin/env bash
# Reproduce y comprueba el problema completo. Uso, desde cualquier carpeta:
#   ./reproducir.sh            todo: datos, generadores, compilación de Lean desde cero, axiomas y segunda pasada del núcleo
#   ./reproducir.sh rapido     solo la parte de Python (cerca de un minuto; no comprueba ninguna prueba)
#   ./reproducir.sh lean       solo la parte de Lean
# Requisitos: python3 con requirements.txt; elan (https://github.com/leanprover/elan) para Lean y unos 10 GB de disco.
# Si la caché de Mathlib no está disponible: SIN_CACHE=1 ./reproducir.sh lean   (compila Mathlib desde fuente; mucho más lento)
set -euo pipefail
cd "$(dirname "$0")"
modo="${1:-todo}"
case "$modo" in todo|rapido|lean) ;; *) echo "modo desconocido: $modo (use todo, rapido o lean)"; exit 2;; esac
paso() { printf '\n== %s\n' "$1"; }
falla() { echo "FALLA: $1"; exit 1; }
# busca una frase exacta en la salida de un comprobador; si no está, falla
espera() { local out; out="$(python3 "scripts/$1")" || falla "$1 terminó con error"; shift
  for t in "$@"; do grep -qF -- "$t" <<<"$out" || { echo "$out"; falla "no aparece: $t"; }; echo "  ok: $t"; done; }

if [ "$modo" != lean ]; then
  paso "1. Los generadores reproducen los archivos de Lean subidos"
  copia="$(mktemp -d)"; trap 'rm -rf "$copia"' EXIT
  cp -r lean/CSTR lean/CSTR.lean "$copia/"
  for g in f1_lean f1_coverage f2a_lean f2b_lean f3_lean; do python3 "scripts/$g.py" >/dev/null || falla "$g"; done
  diff -r "$copia/CSTR" lean/CSTR && diff "$copia/CSTR.lean" lean/CSTR.lean || falla "un generador cambió los archivos de Lean"
  cp -r paper "$copia/"; python3 scripts/f5_tables.py >/dev/null || falla f5_tables
  for a in app_atoms app_atoms_es app_maximal app_maximal_es; do diff "$copia/paper/$a.tex" "paper/$a.tex" || falla "cambió la tabla $a del paper"; done
  echo "  ok: sin diferencias"
  paso "2. Comprobaciones que no usan los generadores"
  espera f0_check.py "witnesses verified independently: 294"
  espera f1_crosschecks.py "4 370 294 76" "total 681"
  espera f2b_check.py "statements 76 expected 76 same ids True different reactions 0"
  espera f3_check.py "26 directed reactions: True | atoms = catalog: True | 32 masks: True" "maximal sets recomputed: 36 equal to max36: True" \
    "random sets that disagree: 0" "300 of 300" "with negative determinant 0"
  espera peng_check.py "networks 27 different up to A<->B 27 without an atom 0"
  espera f5_check.py "paper tables: all correct"
fi

if [ "$modo" != rapido ]; then
  paso "3. Texto de Lean: sin sorry, sin native_decide, sin axiomas propios, sin módulos huérfanos"
  if grep -rnwE "sorry|admit|native_decide|axiom" lean/CSTR lean/CSTR.lean; then falla "palabra prohibida"; fi
  python3 scripts/f4_orphans.py
  cd lean
  if [ -z "${SIN_CACHE:-}" ]; then paso "4. Mathlib (caché)"; lake exe cache get; fi
  paso "5. Compilación desde cero de los módulos del proyecto"
  rm -rf .lake/build
  lake build
  paso "6. Axiomas de todas las constantes del proyecto"
  lake env lean AxiomCheck.lean
  paso "7. Segunda pasada del núcleo (leanchecker)"
  # por grupos: revisar todos los módulos a la vez pasa de 16 GB; DirCover solo ya usa unos 9 GB
  revisa() { lake env leanchecker "$@" || falla "leanchecker: $*"; echo "  ok: $*"; }
  revisa CSTR.DirCover; revisa CSTR.AllSizes
  mapfile -t mods < <(ls CSTR/*.lean | sed 's|/|.|; s|\.lean$||' | grep -vxE 'CSTR\.(DirCover|AllSizes)')
  for ((i = 0; i < ${#mods[@]}; i += 4)); do revisa "${mods[@]:i:4}"; done
  echo "  módulos revisados: $((${#mods[@]} + 2))"
  cd ..
fi
paso "Todo correcto ($modo)"
