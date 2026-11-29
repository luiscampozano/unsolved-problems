"""Fase 3, variante A (OD controlado): ASM1 completo con S_O fijo en la consigna (control ideal de OD).
Afluente BSM1, arranques aleatorios, misma lógica que fase3_random_starts.py. Uso: python3 fase3_do_fijo.py TRH"""
import sys
import numpy as np
from scipy.integrate import solve_ivp
from fase3_asm1_full import BSM1_IN, P, rhs as rhs_kla, jac
def rhs(t, y, D, d, so, yin):
    y = y.copy(); y[7] = so
    f = rhs_kla(t, y, D, d, 0.0, yin); f[7] = 0.0
    return f
if __name__ == '__main__':
    HRT = float(sys.argv[1]); D = 1 / HRT
    rng = np.random.default_rng(int(HRT * 1000) + 1)
    for SRT in (3, 6, 10, 20, 40):
        d = 1 / SRT
        for so in (0.05, 0.1, 0.2, 0.4, 0.8, 1.5, 3.0):
            fins = []
            for _ in range(6):
                y0 = BSM1_IN.copy()
                y0[[1, 3, 4, 5, 6, 8, 9, 10, 11]] = np.exp(rng.uniform(np.log([0.1, 1, 0.1, 1e-3, 1, 0.01, 0.1, 0.1, 0.1]),
                                                                        np.log([200, 2000, 8000, 800, 5000, 40, 60, 20, 100])))
                y0[7] = so
                s = solve_ivp(rhs, (0, max(1500, 60 * SRT)), y0, args=(D, d, so, BSM1_IN), method='LSODA', rtol=1e-8, atol=1e-9)
                fins.append(np.maximum(s.y[:, -1], 0))
            distinct = []
            for y in fins:
                if not any(np.allclose(y, z, rtol=1e-3, atol=1e-2) for z in distinct):
                    distinct.append(y)
            def J(y):
                f0 = rhs(0, y, D, d, so, BSM1_IN); idx = [i for i in range(12) if i != 7]; M = np.zeros((11, 11))
                for a, j in enumerate(idx):
                    yy = y.copy(); h = 1e-6 * max(1, abs(yy[j])); yy[j] += h
                    M[:, a] = ((rhs(0, yy, D, d, so, BSM1_IN) - f0) / h)[idx]
                return M
            st = [max(np.linalg.eigvals(J(y)).real) < 0 for y in distinct]
            print(f"TRH={HRT} TRS={SRT} OD={so}: {len(distinct)} final(es), estables={sum(st)} "
                  + " | ".join(f"XBH={y[4]:.0f} XBA={y[5]:.2f} SNH={y[9]:.2f}" for y in distinct)
                  + (" BIESTABLE" if sum(st) >= 2 else ""), flush=True)
