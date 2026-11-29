"""Fase 3: diagnóstico de la ventana de histéresis (TRS = 15 d). Para cada kLa:
(1) estado sin nitrificantes con XBA = 0 exacto y su tasa de invasión mu_A - b_A - d;
(2) estado nitrificante integrado 3000 d, residuo y autovalor dominante."""
import sys
import numpy as np
from scipy.integrate import solve_ivp
from fase3_asm1_full import BSM1_IN, P, rhs, jac, starts
SRT = float(sys.argv[1]) if len(sys.argv) > 1 else 15
D, d = 4.0, 1 / SRT
def run(y0, kla, T):
    s = solve_ivp(rhs, (0, T), y0, args=(D, d, kla, BSM1_IN), method='LSODA', rtol=1e-10, atol=1e-10)
    return np.maximum(s.y[:, -1], 0)
for kla in [float(x) for x in (sys.argv[2:] or [95, 97, 98, 99, 100, 101, 102, 103])]:
    y0 = starts(BSM1_IN)['sin_nitrif']; y0[5] = 0.0
    y0 = run(y0, kla, 3000)
    inv = P['muA'] * y0[9] / (P['KNH'] + y0[9]) * y0[7] / (P['KOA'] + y0[7]) - P['bA'] - d
    yn = starts(BSM1_IN)['maduro']
    yn = run(yn, kla, 3000)
    res = np.max(np.abs(rhs(0, yn, D, d, kla, BSM1_IN)))
    ev = max(np.linalg.eigvals(jac(yn, D, d, kla, BSM1_IN)).real)
    print(f"kLa={kla:6.1f} | sin nitrif: SO={y0[7]:.4f} SNH={y0[9]:.2f} invasión={inv:+.5f} d-1 "
          f"| desde lodo maduro: XBA={yn[5]:.3f} SO={yn[7]:.4f} SNO={yn[8]:.2f} residuo={res:.1e} autovalor máx={ev:+.5f}")
