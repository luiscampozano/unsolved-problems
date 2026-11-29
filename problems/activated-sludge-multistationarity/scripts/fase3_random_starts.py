"""Fase 3: búsqueda de biestabilidad en ASM1 completo con afluente BSM1, arranques aleatorios.
Para cada (TRH, TRS, kLa): 6 condiciones iniciales aleatorias (log-uniformes), integración larga
(T = max(1500, 60·TRS) d), agrupación de estados finales y estabilidad por autovalores.
Uso: python3 fase3_random_starts.py TRH"""
import sys
import numpy as np
from scipy.integrate import solve_ivp
from fase3_asm1_full import BSM1_IN, rhs, jac
HRT = float(sys.argv[1]); D = 1 / HRT
rng = np.random.default_rng(int(HRT * 1000))
for SRT in (3, 6, 10, 20, 40):
    d = 1 / SRT
    for kla in (15, 30, 60, 90, 120, 180, 240, 360):
        fins = []
        for _ in range(6):
            y0 = BSM1_IN.copy()
            y0[[1, 3, 4, 5, 6, 7, 8, 9, 10, 11]] = np.exp(rng.uniform(np.log([0.1, 1, 0.1, 1e-3, 1, 0.01, 0.01, 0.1, 0.1, 0.1]),
                                                                        np.log([200, 2000, 8000, 800, 5000, 8, 40, 60, 20, 100])))
            s = solve_ivp(rhs, (0, max(1500, 60 * SRT)), y0, args=(D, d, kla, BSM1_IN), method='LSODA', rtol=1e-8, atol=1e-9)
            fins.append(np.maximum(s.y[:, -1], 0))
        distinct = []
        for y in fins:
            if not any(np.allclose(y, z, rtol=1e-3, atol=1e-2) for z in distinct):
                distinct.append(y)
        st = [max(np.linalg.eigvals(jac(y, D, d, kla, BSM1_IN)).real) < 0 for y in distinct]
        flag = 'BIESTABLE' if sum(st) >= 2 else ''
        print(f"TRH={HRT} TRS={SRT} kLa={kla}: {len(distinct)} final(es), estables={sum(st)} "
              + " | ".join(f"XBH={y[4]:.0f} XBA={y[5]:.2f} SO={y[7]:.3f}" for y in distinct) + f" {flag}", flush=True)
