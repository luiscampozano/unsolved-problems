"""Fase 3: planta BSM1 (2 tanques anóxicos de 1.000 m³ + 3 aerobios de 1.333 m³), recirculación interna
Q_a (de la salida del tanque 5 al tanque 1), recirculación de lodos Q_r y purga Q_w con sedimentador ideal
(efluente sin particulados). Cinética ASM1 con parámetros BSM1 (fase3_asm1_full.py).

Detector de biestabilidad: arranques aleatorios, integración larga, comparación de estados finales.
Uso: python3 fase3_bsm1_planta.py Qw kLa5     (BSM1 abierto: Qw = 385 m³/d, kLa5 = 84 d⁻¹)
"""
import sys
import numpy as np
from scipy.integrate import solve_ivp
from fase3_asm1_full import rates, P, BSM1_IN, SOL

V = np.array([1000, 1000, 1333, 1333, 1333], float)
Q0 = 18446.0
NS = 12


def plant_rhs(t, z, Qa, Qr, Qw, kla):
    Z = np.maximum(z.reshape(5, NS), 0)
    out = np.zeros_like(Z)
    Q5 = Q0 + Qa + Qr
    # sedimentador ideal: particulados del flujo (Q0 + Qr) vuelven concentrados en Qr + Qw
    under = Z[4].copy()
    under[~SOL] = Z[4][~SOL] * (Q0 + Qr) / (Qr + Qw)
    feed = (Q0 * BSM1_IN + Qa * Z[4] + Qr * under) / Q5
    prev = feed
    for k in range(5):
        dz = Q5 / V[k] * (prev - Z[k]) + rates(Z[k])
        if kla[k] > 0:
            dz[7] += kla[k] * (P['Osat'] - Z[k][7])
        out[k] = dz
        prev = Z[k]
    return out.ravel()


def srt(Z, Qr, Qw):
    part = ~SOL
    mass = sum(V[k] * Z[k][part].sum() for k in range(5))
    Q5 = Q0 + 3 * Q0 + Qr
    xu = Z[4][part].sum() * (Q0 + Qr) / (Qr + Qw)
    return mass / (Qw * xu)


if __name__ == '__main__':
    Qw, kla5 = float(sys.argv[1]), float(sys.argv[2])
    Qa, Qr = 3 * Q0, Q0
    kla = np.array([0, 0, 240, 240, kla5], float)
    rng = np.random.default_rng(int(Qw + kla5))
    fins = []
    for trial in range(5):
        z0 = np.tile(BSM1_IN, (5, 1)).astype(float)
        lo = np.log([0.1, 1, 0.1, 1e-3, 1, 0.01, 0.01, 0.1, 0.1, 0.1])
        hi = np.log([200, 2000, 6000, 600, 5000, 8, 40, 60, 20, 100])
        for k in range(5):
            z0[k, [1, 3, 4, 5, 6, 7, 8, 9, 10, 11]] = np.exp(rng.uniform(lo, hi))
        s = solve_ivp(plant_rhs, (0, 1500), z0.ravel(), args=(Qa, Qr, Qw, kla), method='BDF', rtol=1e-6, atol=1e-6)
        Z = np.maximum(s.y[:, -1], 0).reshape(5, NS)
        res = np.max(np.abs(plant_rhs(0, Z.ravel(), Qa, Qr, Qw, kla)))
        fins.append((Z, res))
        print(f"Qw={Qw} kLa5={kla5} arranque {trial}: TRS≈{srt(Z, Qr, Qw):.1f} d  XBH5={Z[4][4]:.0f} XBA5={Z[4][5]:.1f} "
              f"SNH5={Z[4][9]:.2f} SNO5={Z[4][8]:.2f} SO5={Z[4][7]:.2f} residuo={res:.1e}", flush=True)
    distinct = []
    for Z, _ in fins:
        if not any(np.allclose(Z, W, rtol=2e-3, atol=2e-2) for W in distinct):
            distinct.append(Z)
    print(f"RESUMEN Qw={Qw} kLa5={kla5}: {len(distinct)} estado(s) final(es) distinto(s)")
