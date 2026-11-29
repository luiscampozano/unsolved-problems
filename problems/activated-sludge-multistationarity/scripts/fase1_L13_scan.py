"""L1.3: búsqueda de dos equilibrios con biomasa usando parámetros ASM1 por defecto (20 °C, Henze et al. 1987).

Las raíces r no dependen del TRH (todos los coeficientes tienen el factor D); solo de TRS e influente.
Para cada caso: raíces del cuadrático, estado completo, autovalores del jacobiano y simulación.
"""
import numpy as np
from scipy.integrate import solve_ivp

P = dict(muH=6.0, KS=20.0, bH=0.62, YH=0.67, fP=0.08, kh=3.0, KX=0.03)


def equilibria(Sin, Xsin, SRT, HRT, p=P):
    D, d = 1 / HRT, 1 / SRT
    m = p['bH'] + d
    if m >= p['muH']:
        return []
    Ss = p['KS'] * m / (p['muH'] - m)
    Y, b, fP, kh, KX = p['YH'], p['bH'], p['fP'], p['kh'], p['KX']
    a = m / Y - (1 - fP) * b
    C = D * (Sin - Ss + Xsin)
    if C <= 0:
        return []
    # F(r)(KX+r) = c2 r^2 + c1 r + c0
    c2 = D * d * (Ss - Sin)
    c1 = D * Xsin * (a + d * KX) - D * Xsin * a + 0  # placeholder, se recalcula abajo
    # expansión directa
    A0 = D * Xsin * a + C * (1 - fP) * b      # término constante de F
    A1 = D * Xsin * d - C * d                 # coeficiente lineal de F
    c2 = A1
    c1 = A0 + A1 * KX - C * kh
    c0 = A0 * KX
    roots = np.roots([c2, c1, c0]) if abs(c2) > 0 else np.array([-c0 / c1])
    out = []
    for rr in roots:
        if abs(rr.imag) < 1e-12 and rr.real > 0:
            rr = rr.real
            X = C / (a + d * rr)
            out.append((Ss, rr * X, X))
    return sorted(out, key=lambda t: t[2])


def rhs(t, y, Sin, Xsin, SRT, HRT, p=P):
    S, Xs, X = np.maximum(y, 0)
    D, d = 1 / HRT, 1 / SRT
    mu = p['muH'] * S / (p['KS'] + S)
    hyd = p['kh'] * Xs * X / (p['KX'] * X + Xs) if X + Xs > 0 else 0.0
    return [D * (Sin - S) - mu * X / p['YH'] + hyd,
            D * Xsin - d * Xs + (1 - p['fP']) * p['bH'] * X - hyd,
            (mu - p['bH'] - d) * X]


def jac(y, *args):
    eps = 1e-6
    f0 = np.array(rhs(0, y, *args))
    J = np.zeros((3, 3))
    for j in range(3):
        yy = np.array(y, float); h = eps * max(1, abs(yy[j])); yy[j] += h
        J[:, j] = (np.array(rhs(0, yy, *args)) - f0) / h
    return J


if __name__ == '__main__':
    HRT = 0.25  # 6 h; no afecta la cantidad de equilibrios
    hits = []
    for Sin in [0, 5, 10, 20, 40, 80]:
        for Xsin in [50, 100, 200, 400, 1000, 3000]:
            for SRT in np.round(np.geomspace(0.15, 30, 60), 4):
                eq = equilibria(Sin, Xsin, SRT, HRT)
                if len(eq) == 2:
                    hits.append((Sin, Xsin, SRT, eq))
    print(f"casos con 2 equilibrios con biomasa: {len(hits)}")
    for Sin, Xsin, SRT, eq in hits[:: max(1, len(hits) // 12)]:
        print(f"S_in={Sin:5} Xs_in={Xsin:5} TRS={SRT:7.3f} d  X={[round(e[2],1) for e in eq]}")
    # rango de TRS biestable por influente
    import collections
    rng = collections.defaultdict(list)
    for Sin, Xsin, SRT, eq in hits:
        rng[(Sin, Xsin)].append(SRT)
    print("\nRango de TRS con 2 equilibrios (días):")
    for k, v in sorted(rng.items()):
        print(k, min(v), "-", max(v))
