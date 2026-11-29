"""Diagnóstico de los casos marcados 'BIESTABLE' en fase3_do_fijo.py: tasa de invasión de los nitrificantes
en el estado sin nitrificantes (XBA = 0). Si es casi cero, el sistema está en la bifurcación transcrítica:
los estados 'distintos' son transitorios lentísimos, no equilibrios distintos."""
import numpy as np
from scipy.integrate import solve_ivp
from fase3_do_fijo import rhs, BSM1_IN, P
for HRT, SRT, so in [(0.25, 3, 1.5), (0.25, 20, 0.1), (1.0, 3, 1.5), (1.0, 20, 0.1), (0.5, 3, 1.5)]:
    D, d = 1 / HRT, 1 / SRT
    y0 = BSM1_IN.copy(); y0[[4, 5, 7]] = [2000, 0.0, so]
    s = solve_ivp(rhs, (0, 3000), y0, args=(D, d, so, BSM1_IN), method='LSODA', rtol=1e-10, atol=1e-10)
    y = s.y[:, -1]
    inv = P['muA'] * y[9] / (P['KNH'] + y[9]) * so / (P['KOA'] + so) - P['bA'] - d
    print(f"TRH={HRT} TRS={SRT} OD={so}: SNH={y[9]:.2f}, tasa de invasión = {inv:+.5f} d^-1 "
          f"(tiempo característico {abs(1/inv) if inv else float('inf'):.0f} d)")
