#!/usr/bin/env bash
# Reproduce y comprueba el problema completo. Uso, desde cualquier carpeta:
#   ./reproducir.sh            todo
#   ./reproducir.sh rapido     datos y enunciados con Python (cerca de un minuto; no comprueba ninguna prueba)
#   ./reproducir.sh busqueda   repite la búsqueda numérica: 27 redes de Peng, 162 mínimas, 33 maximales (unos minutos; pide g++)
#   ./reproducir.sh lean       compilación de Lean desde cero, axiomas y segunda pasada del núcleo
# Requisitos: python3 con requirements.txt, g++; elan (https://github.com/leanprover/elan) para Lean y unos 10 GB de disco.
# Si la caché de Mathlib no está disponible: SIN_CACHE=1 ./reproducir.sh lean   (compila Mathlib desde fuente; mucho más lento)
set -euo pipefail
cd "$(dirname "$0")"
modo="${1:-todo}"
case "$modo" in todo|rapido|busqueda|lean) ;; *) echo "modo desconocido: $modo (use todo, rapido, busqueda o lean)"; exit 2;; esac
paso() { printf '\n== %s\n' "$1"; }
falla() { echo "FALLA: $1"; exit 1; }
# busca frases exactas en la salida de un comprobador; si falta alguna, falla
espera() { local out s="$1"; out="$(cd scripts && python3 "$s")" || { echo "$out"; falla "$s terminó con error"; }; shift
  for t in "$@"; do grep -qF -- "$t" <<<"$out" || { echo "$out"; falla "no aparece: $t"; }; echo "  ok: $s: $t"; done; }

if [ "$modo" = todo ] || [ "$modo" = rapido ]; then
  paso "1. El generador reproduce los archivos de Lean subidos"
  copia="$(mktemp -d)"; trap 'rm -rf "$copia"' EXIT
  cp -r lean/Bistab "$copia/"; (cd scripts && python3 f5_lean.py) >/dev/null || falla f5_lean
  diff -r "$copia/Bistab" lean/Bistab || falla "el generador cambió los archivos de Lean"
  echo "  ok: sin diferencias"
  paso "2. Comprobaciones que no usan el generador ni la búsqueda"
  (cd scripts && python3 f3_check.py) || falla f3_check
  espera f4_cases.py "undecided []"
  python3 scripts/f5_check.py || falla f5_check
  paso "2b. Tablas del paper: patrones, conteos y apéndices"
  cp catalog/boxes.json catalog/counts.json "$copia/"; cp -r paper "$copia/"
  espera f6_boxes.py "exactly the 162 networks: True"; espera f6_counts.py "total 33562624 32398728 32159642"; espera f6_tables.py "tables written 162 33"
  diff "$copia/boxes.json" catalog/boxes.json && diff "$copia/counts.json" catalog/counts.json || falla "cambiaron los patrones o los conteos"
  for a in "$copia"/paper/*.tex; do diff "$a" "paper/$(basename "$a")" || falla "cambió $(basename "$a")"; done
  echo "  ok: tablas sin diferencias"
fi

if [ "$modo" = todo ] || [ "$modo" = busqueda ]; then
  paso "3. La búsqueda, repetida (los testigos pueden salir distintos; las listas deben ser las mismas)"
  guarda="$(mktemp -d)"; cp catalog/*.json "$guarda/"
  espera f1_peng.py "bistable with exact witness 27" "same list: True"
  (cd scripts && python3 f3_scan.py) | tail -3; (cd scripts && python3 f3_dual.py) | tail -3
  python3 - "$guarda" <<'PY' || falla "la búsqueda dio otra lista"
import json, sys
for n in ("minimal", "maximal"):
    a, b = ([r["set"] for r in json.load(open(p))] for p in (f"catalog/{n}.json", f"{sys.argv[1]}/{n}.json"))
    print(f"  {n}: {len(a)} conjuntos, iguales a los subidos: {sorted(a) == sorted(b)}")
    if sorted(a) != sorted(b): sys.exit(1)
PY
  cp "$guarda"/*.json catalog/; rm -rf "$guarda"
  paso "3b. Segundo conteo de la tabla por tamaños, conjunto por conjunto"
  espera f7_counts.py "same as Table 3: True"
fi

if [ "$modo" = todo ] || [ "$modo" = lean ]; then
  paso "4. Texto de Lean: sin sorry, sin native_decide, sin axiomas propios, sin módulos huérfanos"
  if grep -rnwE "sorry|admit|native_decide|axiom" lean/Bistab lean/Bistab.lean; then falla "palabra prohibida"; fi
  python3 scripts/f5_orphans.py
  cd lean
  if [ -z "${SIN_CACHE:-}" ]; then paso "5. Mathlib (caché)"; lake exe cache get; fi
  paso "6. Compilación desde cero de los módulos del proyecto"
  rm -rf .lake/build
  lake build
  paso "7. Axiomas de todas las constantes del proyecto"
  lake env lean AxiomCheck.lean
  paso "8. Segunda pasada del núcleo (leanchecker), módulo por módulo"
  for f in Bistab/*.lean; do m="Bistab.$(basename "$f" .lean)"; lake env leanchecker "$m" || falla "leanchecker: $m"; echo "  ok: $m"; done
  for m in CSTR.Field CSTR.TwoTanks CSTR.DirFamilies; do lake env leanchecker "$m" || falla "leanchecker: $m"; echo "  ok: $m"; done
  cd ..
fi
paso "Todo correcto ($modo)"
