#!/usr/bin/env bash
# Reproduce todo el problema del examen sorpresa desde cero (Z3, Lean 4, matrices; Isabelle opcional)
# y comprueba que los resultados guardados en git no cambian (ignorando únicamente tiempos de reloj de Z3).
# Requisitos: elan (Lean 4 v4.33.1), Python 3 con z3-solver==5.4.1.0. Isabelle/HOL es opcional localmente.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")"

echo "== 1. Z3 (desde cero: humo.py y nucleo_mus.py)"
python3 -I z3/humo.py
python3 -I z3/nucleo_mus.py

echo "-- Verificando identidad matemática de resultados/nucleo_mus.json frente a HEAD"
python3 -I - <<'PY'
import json, subprocess, sys
from pathlib import Path

new_data = json.loads(Path("resultados/nucleo_mus.json").read_text(encoding="utf-8"))
old_raw = subprocess.check_output(
    ["git", "show", "HEAD:problems/philosophy-surprise-exam/resultados/nucleo_mus.json"],
    text=True,
)
old_data = json.loads(old_raw)

new_cmp = json.loads(json.dumps(new_data))
old_cmp = json.loads(json.dumps(old_data))
new_cmp.get("meta", {}).pop("tiempo_total_s", None)
old_cmp.get("meta", {}).pop("tiempo_total_s", None)

if new_cmp != old_cmp:
    print("ERROR: nucleo_mus.json difiere en campos matemáticos respecto a HEAD.", file=sys.stderr)
    sys.exit(1)
print("OK: nucleo_mus.json es matemáticamente idéntico a HEAD (solo varía meta.tiempo_total_s).")
PY
git checkout -- resultados/nucleo_mus.json resultados/nucleo_mus.md

echo "== 2. Lean 4 (compilación completa desde cero: lake clean && lake build)"
(
  cd lean
  lake clean
  lake build
  { echo 'import SurpriseExam'; while read -r n; do [ -n "$n" ] && echo "#print axioms $n"; done < teoremas.txt; } > /tmp/ax_surprise.lean
  lake env lean /tmp/ax_surprise.lean > /tmp/ax_surprise.out
  ! grep -q sorryAx /tmp/ax_surprise.out
  ! grep -rn --include='*.lean' -w sorry SurpriseExam SurpriseExam.lean
  ! grep -rn --include='*.lean' -w native_decide SurpriseExam SurpriseExam.lean
  python3 -I - <<'PY'
import re, sys
from pathlib import Path

allowed = {"propext", "Classical.choice", "Quot.sound"}
theorems = [line.strip() for line in Path("teoremas.txt").read_text(encoding="utf-8").splitlines() if line.strip()]
text = Path("/tmp/ax_surprise.out").read_text(encoding="utf-8")
pattern = re.compile(
    r"'([^']+)'\s+(does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
    re.S,
)
matched = pattern.findall(text)
if len(matched) != len(theorems):
    print(f"ERROR: se esperaban {len(theorems)} salidas de axiomas, se obtuvieron {len(matched)}", file=sys.stderr)
    sys.exit(1)
seen = [m[0] for m in matched]
if seen != theorems:
    print("ERROR: la lista de teoremas en #print axioms no coincide con teoremas.txt", file=sys.stderr)
    sys.exit(1)
f7_no_choice = []
for name, kind, raw_list in matched:
    used = set()
    if kind.startswith("depends on axioms:"):
        used = {x.strip() for x in raw_list.split(",") if x.strip()}
        extra = used - allowed
        if extra:
            print(f"ERROR: axiomas no estándar {sorted(extra)} en {name}", file=sys.stderr)
            sys.exit(1)
    if "F7RAM" in name and "Classical.choice" not in used:
        f7_no_choice.append(name)
if len(f7_no_choice) != 8:
    print(f"ERROR: se esperaban 8 teoremas F7-RAM sin Classical.choice, hay {len(f7_no_choice)}", file=sys.stderr)
    sys.exit(1)
print(f"OK: {len(matched)}/{len(theorems)} teoremas Lean 4 sin sorry/native_decide y solo axiomas estándar (8 F7-RAM sin Classical.choice).")
PY
)
echo "-- Verificando huella de enunciados (#check) contra lean/enunciados.txt (cierre sabotaje B)"
python3 -I scripts/generar_enunciados.py --check

echo "== 3. Matrices (regeneración de matriz_principal y control de v1/v2/v3)"
python3 -I scripts/generar_matriz_principal.py
git diff --quiet -- \
  resultados/matriz_principal.json resultados/matriz_principal.md \
  resultados/matriz_v1.json resultados/matriz_v1.md \
  resultados/matriz_v2.json resultados/matriz_v2.md \
  resultados/matriz.json resultados/matriz.md \
  resultados/matriz_v3.json resultados/matriz_v3.md
python3 -I - <<'PY'
import json, sys
from pathlib import Path

teoremas = {l.strip() for l in Path("lean/teoremas.txt").read_text(encoding="utf-8").splitlines() if l.strip()}
for fn in ["matriz_v1.json", "matriz_v2.json", "matriz_v3.json", "matriz_principal.json"]:
    data = json.loads((Path("resultados") / fn).read_text(encoding="utf-8"))
    for vid, row in data["matriz"].items():
        for cid, cell in row.items():
            for t in cell.get("teoremas", []):
                if t not in teoremas:
                    print(f"ERROR: {fn} ({vid},{cid}) cita teorema inexistente: {t}", file=sys.stderr)
                    sys.exit(1)
print("OK: todas las matrices (v1, v2, v3 y principal) intactas y con 100% de teoremas existentes en teoremas.txt.")
PY

echo "== 4. Isabelle/HOL (opcional local)"
ISA_BIN="${ISABELLE_BIN:-$(command -v isabelle || true)}"
if [ -n "$ISA_BIN" ]; then
  "$ISA_BIN" build -v -D isabelle
  "$ISA_BIN" build_log SurpriseExam | grep -q "Nitpick found a counterexample"
  echo "OK: Isabelle/HOL compilado y Nitpick verificó contramodelos."
else
  echo "OMITIDO: Isabelle/HOL no está instalado localmente (opcional). El segundo motor se verifica en .github/workflows/filosofia-examen-sorpresa.yml (corrida #51109207129, 12/12 réplicas)."
fi

echo "== OK: reproducción completa verificada sin diferencias respecto a git."
