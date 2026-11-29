"""Fase 3: prueba de histéresis en kLa con afluente BSM1 (barrido cuasiestático subiendo y bajando kLa).
Si las curvas de subida y bajada no coinciden, PUEDE haber un rango de kLa con dos estados estables.

ATENCIÓN (resultado de fase3_diag.py): la diferencia que da este barrido en kLa ≈ 97–101 (TRS = 15 d)
NO es biestabilidad. El estado sin nitrificantes ya es inestable ahí (tasa de invasión > 0), pero en la
subida los nitrificantes partían de una semilla casi nula y no alcanzaron a recrecer en 400 d.
Es un transitorio lento, no un segundo equilibrio."""
import sys
import numpy as np
from fase3_asm1_full import BSM1_IN, settle, starts
SRT = float(sys.argv[1]) if len(sys.argv) > 1 else 15
HRT = 0.25
D, d = 1 / HRT, 1 / SRT
klas = np.round(np.linspace(80, 170, 31), 1)
y = starts(BSM1_IN)['sin_nitrif']; y[5] = 1e-2
up = []
for k in klas:
    y, res = settle(y, D, d, k, BSM1_IN); up.append((k, y[5], y[7], y[9]))
dn = []
for k in klas[::-1]:
    y, res = settle(y, D, d, k, BSM1_IN); dn.append((k, y[5], y[7], y[9]))
dn = dn[::-1]
maxgap = 0
for (k, a1, o1, n1), (_, a2, o2, n2) in zip(up, dn):
    gap = abs(a1 - a2); maxgap = max(maxgap, gap)
    print(f"TRS={SRT} kLa={k:6.1f}  subida XBA={a1:7.2f} SNH={n1:6.2f} | bajada XBA={a2:7.2f} SNH={n2:6.2f}")
print(f"máxima diferencia de XBA entre subida y bajada: {maxgap:.3f} mg DQO/L")
