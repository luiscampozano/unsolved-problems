#!/usr/bin/env bash
# Prueba asistida completa (B8): ASM3 aerobio + nitrificantes, kLa fijo, cinética ASM3 por defecto.
# La caja O ∈ [0,003; 8] × TRS ∈ [3; 30] d (× S_S,in, X_S,in, ν completos) se reparte en subcajas que cubren todo.
# Cada línea debe terminar en "DEMOSTRADO". Tiempo total ≈ 4–5 h de CPU (Python + python-flint).
# Por debajo de O = 0,003 los heterótrofos no son viables para ninguna TRS ≤ 30 d: (μ_H − b_H)τ(0,003) = 0,0266 < 1/30.
set -u; cd "$(dirname "$0")"
P=fase9_asm3_kla_prueba.py
correr () { echo "== O ∈ [$2, $5], TRS ∈ [$3, $4] d"; python3 -u $P 50 "$2" "$3" "$4" "$5" | grep -E "certificadas:|DEMOSTRADO|SIN CERT"; }
correr x 0.003               9.4868 30 8.0                  # rama B
correr x 0.003               3 9.4868 0.021558
correr x 0.021558            3 9.4868 0.0577903
correr x 0.0577903           3 9.4868 0.15491933384829668
correr x 0.15491933384829668 3 9.4868 8.0
