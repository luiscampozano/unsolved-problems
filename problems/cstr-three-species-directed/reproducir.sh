#!/usr/bin/env bash
# Reproduce y comprueba el problema. Uso, desde cualquier carpeta:
#   ./reproducir.sh            todo
#   ./reproducir.sh rapido     datos, generadores y controles (unos dos minutos; no comprueba ninguna prueba)
#   ./reproducir.sh lean       compilación desde cero, axiomas y segunda pasada del núcleo
# Requisitos: python3 con requirements.txt y g++; elan (https://github.com/leanprover/elan) para Lean y unos 10 GB de disco.
# Si la caché de Mathlib no está disponible: SIN_CACHE=1 ./reproducir.sh lean   (compila Mathlib desde fuente; mucho más lento)
# No repite la búsqueda que encontró átomos y pesos: no hace falta para confiar en el resultado. Está descrita en el diario.
set -euo pipefail
cd "$(dirname "$0")"
modo="${1:-todo}"
case "$modo" in todo|rapido|lean) ;; *) echo "modo desconocido: $modo (use todo, rapido o lean)"; exit 2;; esac
paso() { printf '\n== %s\n' "$1"; }
falla() { echo "FALLA: $1"; exit 1; }
espera() { local out; out="$(python3 "$1" ${ARGS:-})" || { echo "$out"; falla "$1 terminó con error"; }; shift
  for t in "$@"; do grep -qF -- "$t" <<<"$out" || { echo "$out"; falla "no aparece: $t"; }; echo "  ok: $t"; done; }

if [ "$modo" != lean ]; then
  paso "1. Los generadores reproducen los archivos subidos"
  tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
  cp -r lean/CSTR3 lean/CSTR3.lean paper/tab22.tex paper/app_atoms.tex paper-biestabilidad/app_min.tex paper-biestabilidad/app_medio.tex paper-biestabilidad/tab_medio.tex "$tmp/"
  g++ -O3 -std=c++17 -pthread -o "$tmp/arbol" src/arbol.cpp
  "$tmp/arbol" catalog/atomos.txt catalog/pesos.txt "$tmp/arbol_s" >/dev/null || falla "arbol"
  python3 scripts/lean_datos.py "$tmp/arbol_s" >/dev/null; python3 scripts/lean_biest.py >/dev/null; python3 scripts/tablas.py >/dev/null
  PYTHONPATH=scripts python3 scripts/lean_conos.py >/dev/null; python3 scripts/lean_regiones.py >/dev/null
  PYTHONPATH=scripts python3 scripts/lean_tres.py >/dev/null; PYTHONPATH=scripts python3 scripts/lean_cuatro.py >/dev/null
  PYTHONPATH=scripts python3 scripts/lean_medio.py >/dev/null; PYTHONPATH=scripts python3 scripts/lean_polinomio.py >/dev/null; python3 scripts/paper_biestabilidad.py >/dev/null
  diff -r "$tmp/CSTR3" lean/CSTR3 && diff "$tmp/CSTR3.lean" lean/CSTR3.lean || falla "un generador cambió los archivos de Lean"
  for a in tab22 app_atoms; do diff "$tmp/$a.tex" "paper/$a.tex" || falla "cambió la tabla $a del paper"; done
  for a in app_min app_medio tab_medio; do diff "$tmp/$a.tex" "paper-biestabilidad/$a.tex" || falla "cambió $a del paper de biestabilidad"; done
  echo "  ok: sin diferencias"
  paso "2. Comprobador independiente (no usa los demás programas)"
  espera scripts/verifica.py "RESULTADO: todo correcto"
  paso "3. Control con el trabajo anterior"
  espera scripts/control.py "1022" "841"
  espera scripts/joshi_shiu.py "de Joshi y Shiu: 11 | iguales: True"
  paso "4. Consecuencias: redes reversibles mínimas y tamaño máximo sin átomos"
  ARGS=40 espera scripts/corolarios.py "404 [(2, 26), (3, 283), (4, 95)]" "máximo de pares reversibles sin átomo: ('Optimization terminated successfully. (HiGHS Status 7: Optimal)', 15" \
    "máximo de reacciones sin átomo: ('Optimization terminated successfully. (HiGHS Status 7: Optimal)', 48"
  paso "4b. Átomos que no son biestables: los certificados que usa Lean, comprobados además con otro programa"
  ARGS=4 espera scripts/verifica_conos.py "523 de 523"
  ARGS="" espera scripts/atomo113.py "identidades correctas"
  paso "4b bis. Redes biestables mínimas de tres reacciones (además, en Lean: lean/CSTR3/Three.lean)"
  ARGS="4 catalog/conos3.jsonl catalog/redes3.json" espera scripts/verifica_conos.py "243 de 243"
  ARGS=comprueba espera scripts/biestables3.py "sin decidir: 0" "78 átomos + 173 = 251"
  ARGS="" espera scripts/control_dos_especies.py "trabajo anterior: 44 | aquí: 44 | iguales: True"
  ARGS="" espera scripts/lema14.py "pares red-E autónomo: 153 | con suma distinta de 0: 0" "no nula: 44 de 44"
  ARGS="" espera scripts/rechazo_conos.py "8 alterados y rechazados"
  paso "4d. Redes biestables mínimas de cuatro reacciones (calculado; en Lean, testigos y minimalidad)"
  ARGS="" espera scripts/redes4_lista.py "entran: 322854 | salen: 26724"
  ARGS="" espera scripts/redes4_planas.py "aquí 100 ( 0 átomos ) | trabajo anterior 100"
  ARGS=comprueba espera scripts/biestables4.py "con testigo exacto comprobado: 6767"
  ARGS=comprueba espera scripts/polinomio4.py "mal: [] | biestables entre ellas: 0"
  ARGS="4 catalog/conos4.jsonl.gz" espera scripts/verifica_conos4.py "mal: []"
  ARGS="catalog/medio4.jsonl.gz catalog/redes_medio4.txt" espera scripts/verifica_medio.py "redes pedidas 67 | probadas 67 | faltan 0"
  ARGS="catalog/medio4_muestra.jsonl.gz" espera scripts/verifica_medio.py "correctas 2232 | mal 0 | redes completas (24 celdas) 93 de 93"
  ARGS="testigos" espera scripts/control_medio.py "entran: 7172 | salen: 7004 | descartados: 168"
  ARGS="rechazo catalog/medio4.jsonl.gz" espera scripts/control_medio.py "alteraciones que debían rechazarse y no: 0"
  ARGS="" espera scripts/cuentas4.py "= 6921 (total exacto)"
  [ ! -s catalog/no_decididas4.txt ] || falla "quedan redes sin decidir"; echo "  ok: ninguna red sin decidir"
  paso "4c. Los máximos por un segundo método (SAT)"
  sat="${CADICAL:-$(command -v cadical || ls "$HOME"/.elan/toolchains/*/bin/cadical 2>/dev/null | head -1 || true)}"
  if [ -n "$sat" ]; then ARGS="$sat" espera scripts/maximos_sat.py "pares, 16 o más: NO" "reacciones, 49 o más: NO"
  else echo "  (sin cadical: se omite el segundo método; viene con Lean, o use CADICAL=ruta)"; fi
fi

if [ "$modo" != rapido ]; then
  paso "5. Texto de Lean: sin sorry, sin native_decide, sin axiomas propios"
  if grep -rnwE "sorry|admit|native_decide|axiom" lean/CSTR3 lean/CSTR3.lean; then falla "palabra prohibida"; fi
  cd lean
  if [ -z "${SIN_CACHE:-}" ]; then paso "6. Mathlib (caché)"; lake exe cache get; fi
  paso "7. Compilación desde cero de los módulos del proyecto"
  rm -rf .lake/build
  lake build
  paso "8. Axiomas de todas las constantes del proyecto"
  lake env lean AxiomCheck.lean
  paso "9. Segunda pasada del núcleo (leanchecker), por grupos para caber en memoria"
  mapfile -t mods < <(ls CSTR3/*.lean | sed 's|/|.|; s|\.lean$||' | sort)
  # los archivos de certificados C??_??.lean usan hasta 5 GB cada uno: de dos en dos
  i=0; while [ $i -lt ${#mods[@]} ]; do g=4; [[ "${mods[*]:i:4}" =~ \.C[0-9] ]] && g=2
    lake env leanchecker "${mods[@]:i:g}" || falla "leanchecker: ${mods[*]:i:g}"; echo "  ok: ${mods[*]:i:g}"; i=$((i+g)); done
  echo "  módulos revisados: ${#mods[@]}"
  cd ..
fi
paso "Todo correcto ($modo)"
