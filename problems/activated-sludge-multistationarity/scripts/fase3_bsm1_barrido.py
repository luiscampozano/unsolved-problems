"""Barrido de la planta BSM1: purga Q_w (edad de lodo) × factor de aireación a (kLa = a·[0,0,240,240,84])
× recirculación interna Q_a/Q_0, 5 arranques aleatorios cada uno. Uso: python3 fase3_bsm1_barrido.py Qw"""
import sys
import numpy as np
from scipy.integrate import solve_ivp
from fase3_bsm1_planta import plant_rhs, srt, BSM1_IN, Q0, NS
Qw = float(sys.argv[1]); Qr = Q0
for qa in (0.0, 1.0, 3.0, 5.0):
    for a in (0.15, 0.25, 0.4, 0.6, 1.0, 1.5):
        kla = a * np.array([0, 0, 240, 240, 84], float)
        rng = np.random.default_rng(int(Qw * 10 + a * 100 + qa))
        fins = []
        for trial in range(5):
            z0 = np.tile(BSM1_IN, (5, 1)).astype(float)
            lo = np.log([0.1, 1, 0.1, 1e-3, 1, 0.01, 0.01, 0.1, 0.1, 0.1]); hi = np.log([200, 2000, 6000, 600, 5000, 8, 40, 60, 20, 100])
            for k in range(5):
                z0[k, [1, 3, 4, 5, 6, 7, 8, 9, 10, 11]] = np.exp(rng.uniform(lo, hi))
            s = solve_ivp(plant_rhs, (0, 2000), z0.ravel(), args=(qa * Q0, Qr, Qw, kla), method='BDF', rtol=1e-6, atol=1e-6)
            Z = np.maximum(s.y[:, -1], 0).reshape(5, NS)
            res = np.max(np.abs(plant_rhs(0, Z.ravel(), qa * Q0, Qr, Qw, kla)))
            fins.append((Z, res))
        distinct = []
        for Z, r in fins:
            if not any(np.allclose(Z, W, rtol=2e-3, atol=2e-2) for W, _ in distinct):
                distinct.append((Z, r))
        flag = "  <-- REVISAR" if len(distinct) > 1 else ""
        print(f"Qw={Qw:.0f} Qa/Q0={qa} aire×{a}: TRS≈{srt(fins[0][0], Qr, Qw):.1f} d, {len(distinct)} final(es): "
              + " | ".join(f"XBA5={Z[4][5]:.1f} SNH5={Z[4][9]:.2f} SO5={Z[4][7]:.2f} res={r:.0e}" for Z, r in distinct) + flag, flush=True)
