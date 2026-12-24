#!/usr/bin/env bash
# Builds the two PDFs (needs pdflatex with babel-spanish).  Run from any folder.
set -euo pipefail
cd "$(dirname "$0")/../paper"
t="$(mktemp -d)"; trap 'rm -rf "$t"' EXIT
b() { for _ in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error -output-directory "$t" "$1.tex" > "$t/$1.txt" || { tail -30 "$t/$1.txt"; exit 1; }; done
  grep -E "undefined|multiply|Overfull .hbox \(([2-9][0-9]|[0-9]{3})" "$t/$1.log" || true; cp "$t/$1.pdf" "$2"; }
b main_es Campozano_2026_biestabilidad_dos_especies_ES.pdf
if [ -f main.tex ]; then b main Campozano_2026_bistability_two_species_EN.pdf; fi
