"""Pendiente 1: prueba asistida por computador (intervalos) del contraejemplo de ASM3 con nitrificantes y kLa fijo.
Modelo: ASM3 completo de fase4_asm3_full.py (12 procesos, con procesos anóxicos y N de S_S y X_S por defecto),
parámetros del caso de fase6_asm3_kla_full.py redondeados a 4 decimales (racionales exactos), TRH 6 h, kLa 92,4.
Krawczyk (10 variables) para cada equilibrio; estabilidad: polinomio característico en intervalos
(Faddeev–LeVerrier) + menores de Hurwitz por eliminación con pivoteo en intervalos; inestabilidad: p(0) < 0
(un autovalor real positivo). Uso: DPS=60 python3 fase6_asm3_kla_krawczyk.py"""
import os, numpy as np, sympy as sp, mpmath
from mpmath import iv, mp
import warnings; warnings.filterwarnings('ignore')
mp.dps = int(os.environ.get('DPS', 60)); iv.dps = mp.dps
import fase4_asm3_full as F
R = lambda x: sp.Rational(str(round(x, 4)))
P = dict(F.P)
P.update({"kH": 1.4807, "KX": 2.0755, "kSTO": 10.316, "KO2": 0.0922, "KS": 1.0743, "KSTO": 1.9627, "muH": 0.9773,
          "bHO2": 0.3939, "bSTOO2": 0.3731, "muA": 0.8205, "KANH4": 0.938, "KAO2": 0.4213, "bAO2": 0.2825,
          "YSTOO2": 0.7432, "YHO2": 0.6027, "YA": 0.2841})
p = {k: R(v) for k, v in P.items()}
D, d, kla = sp.Integer(4), R(0.0608), R(92.4)
Sin, Xsin, Nin = R(17.4753), R(375.6907), R(9.6751)
y = sp.symbols('SO SI SS SNH SNOX XI XS XH XSTO XA'); SO, SI, SS, SNH, SNOX, XI, XS, XH, XSTO, XA = y
sO = SO / (p['KO2'] + SO); iO = p['KO2'] / (p['KO2'] + SO); sNO = SNOX / (p['KNOX'] + SNOX)
sS = SS / (p['KS'] + SS); sNH = SNH / (p['KNH4'] + SNH); gSTO = XSTO / (p['KSTO'] * XH + XSTO)
sAO = SO / (p['KAO2'] + SO); iAO = p['KAO2'] / (p['KAO2'] + SO)
r = [p['kH'] * XS * XH / (p['KX'] * XH + XS), p['kSTO'] * sO * sS * XH, p['kSTO'] * p['etaNOX'] * iO * sNO * sS * XH,
     p['muH'] * sO * sNH * gSTO * XH, p['muH'] * p['etaNOX'] * iO * sNO * sNH * gSTO * XH, p['bHO2'] * sO * XH,
     p['bHNOX'] * iO * sNO * XH, p['bSTOO2'] * sO * XSTO, p['bSTONOX'] * iO * sNO * XSTO,
     p['muA'] * sAO * SNH / (p['KANH4'] + SNH) * XA, p['bAO2'] * sAO * XA, p['bANOX'] * iAO * sNO * XA]
f_ = sp.Rational(1); nu = sp.zeros(12, 10); fX = p['fXI']; dN = p['iNBM'] - fX * p['iNXI']; c286 = sp.Rational(286, 100)
nu[0, 6], nu[0, 2], nu[0, 3] = -1, 1, p['iNXS'] - p['iNSS']
nu[1, 2], nu[1, 8], nu[1, 0], nu[1, 3] = -1, p['YSTOO2'], -(1 - p['YSTOO2']), p['iNSS']
nu[2, 2], nu[2, 8], nu[2, 4], nu[2, 3] = -1, p['YSTONOX'], -(1 - p['YSTONOX']) / c286, p['iNSS']
nu[3, 7], nu[3, 8], nu[3, 0], nu[3, 3] = 1, -1 / p['YHO2'], -(1 / p['YHO2'] - 1), -p['iNBM']
nu[4, 7], nu[4, 8], nu[4, 4], nu[4, 3] = 1, -1 / p['YHNOX'], -(1 / p['YHNOX'] - 1) / c286, -p['iNBM']
nu[5, 7], nu[5, 5], nu[5, 0], nu[5, 3] = -1, fX, -(1 - fX), dN
nu[6, 7], nu[6, 5], nu[6, 4], nu[6, 3] = -1, fX, -(1 - fX) / c286, dN
nu[7, 8], nu[7, 0] = -1, -1
nu[8, 8], nu[8, 4] = -1, -1 / c286
nu[9, 9], nu[9, 3], nu[9, 4], nu[9, 0] = 1, -(p['iNBM'] + 1 / p['YA']), 1 / p['YA'], -(sp.Rational(457, 100) - p['YA']) / p['YA']
nu[10, 9], nu[10, 5], nu[10, 0], nu[10, 3] = -1, fX, -(1 - fX), dN
nu[11, 9], nu[11, 5], nu[11, 4], nu[11, 3] = -1, fX, -(1 - fX) / c286, dN
yin = [0, 0, Sin, Nin, 0, 0, Xsin, 0, 0, 0]; sol = [1, 1, 1, 1, 1, 0, 0, 0, 0, 0]
rv = sp.Matrix(r).T * nu
f = sp.Matrix([D * yin[i] - (D if sol[i] else d) * y[i] + rv[i] for i in range(10)])
f[0] += kla * (p['Osat'] - SO)
J = f.jacobian(y)
f_np = sp.lambdify(y, list(f), 'numpy'); J_np = sp.lambdify(y, J.tolist(), 'numpy')
f_mp = sp.lambdify(y, list(f), 'mpmath'); J_mp = sp.lambdify(y, J.tolist(), 'mpmath')
f_iv = sp.lambdify(y, list(f), modules=[{'mpf': iv.mpf}, 'mpmath']); J_iv = sp.lambdify(y, J.tolist(), modules=[{'mpf': iv.mpf}, 'mpmath'])
n = 10

def krawczyk(xt, rad):
    X = [iv.mpf([xt[i] - rad[i], xt[i] + rad[i]]) for i in range(n)]
    Y = mpmath.inverse(mpmath.matrix(J_mp(*xt))); fx = f_iv(*[iv.mpf(v) for v in xt]); JX = J_iv(*X); K = []
    for i in range(n):
        acc = iv.mpf(xt[i]) - sum((iv.mpf(Y[i, j]) * fx[j] for j in range(n)), iv.mpf(0))
        for j in range(n):
            mij = (iv.mpf(1) if i == j else iv.mpf(0)) - sum((iv.mpf(Y[i, k]) * JX[k][j] for k in range(n)), iv.mpf(0))
            acc += mij * (X[j] - iv.mpf(xt[j]))
        K.append(acc)
    return all(K[i].a > X[i].a and K[i].b < X[i].b for i in range(n)), X

def charpoly_iv(A):
    I = [[iv.mpf(1) if i == j else iv.mpf(0) for j in range(n)] for i in range(n)]
    M = [[iv.mpf(0)] * n for _ in range(n)]; co = [iv.mpf(1)]; cp = iv.mpf(1)
    for k in range(1, n + 1):
        M = [[sum((A[i][l] * M[l][j] for l in range(n)), iv.mpf(0)) + cp * I[i][j] for j in range(n)] for i in range(n)]
        cp = -sum((sum((A[i][l] * M[l][i] for l in range(n)), iv.mpf(0)) for i in range(n)), iv.mpf(0)) / k
        co.append(cp)
    return co

def det_iv(M):
    M = [row[:] for row in M]; m = len(M); det = iv.mpf(1)
    for c in range(m):
        piv = max(range(c, m), key=lambda i: abs(float(mpmath.mpf(M[i][c].mid))))
        if 0 in M[piv][c]: return None
        if piv != c: M[c], M[piv] = M[piv], M[c]; det = -det
        det = det * M[c][c]
        for i in range(c + 1, m):
            fct = M[i][c] / M[c][c]
            for j in range(c, m): M[i][j] = M[i][j] - fct * M[c][j]
    return det

def hurwitz_ok(a):
    H = [[a[2 * (j + 1) - (i + 1)] if 0 <= 2 * (j + 1) - (i + 1) <= n else iv.mpf(0) for j in range(n)] for i in range(n)]
    for m in range(1, n + 1):
        dm = det_iv([row[:m] for row in H[:m]])
        if dm is None or not dm.a > 0: return False
    return True

if __name__ == '__main__':
    from scipy.optimize import fsolve
    starts = [[0.0209, 0, 2.17, 19.5, 1e-3, 0, 7731, 858, 4797, 0.0],
              [3.265, 0, 0.26, 0.72, 5.0, 0, 21563, 130.6, 226, 40.0],
              [5.299, 0, 0.262, 11.9, 1e-3, 0, 21558, 130.8, 225, 0.0]]
    boxes = []
    for st in starts:
        z = fsolve(lambda v: np.array(f_np(*v), float), st, fprime=lambda v: np.array(J_np(*v), float), xtol=1e-14)
        x = mpmath.matrix([mpmath.mpf(v) for v in z])
        for _ in range(80):
            dx = mpmath.lu_solve(mpmath.matrix(J_mp(*x)), mpmath.matrix(f_mp(*x))); x = x - dx
            if mpmath.norm(dx) < mpmath.mpf(10) ** (-(mp.dps - 10)): break
        ok = False
        for rel in ('1e-' + str(mp.dps - 40), '1e-' + str(mp.dps - 60), '1e-30', '1e-20'):
            rad = [abs(v) * mpmath.mpf(rel) + mpmath.mpf(10) ** (-(mp.dps - 30)) for v in x]
            ok, X = krawczyk(x, rad)
            if ok: break
        a = charpoly_iv(J_iv(*X))
        st_ok = hurwitz_ok(a); unst = a[n].b < 0          # p(0) = a_n < 0 ⇒ raíz real positiva
        boxes.append((ok, X, st_ok, unst))
        print(f"  O={float(x[0]):.5f} X_S={float(x[6]):.0f} X_H={float(x[7]):.1f} X_A={float(x[9]):.3f} | Krawczyk {'OK' if ok else 'FALLA'}"
              f" | estable (Hurwitz) {st_ok} | inestable (p(0) < 0) {unst}")
    nonneg = all(X[i].a >= 0 or i == 9 and X[i].a > -mpmath.mpf(10) ** -30 for _, X, _, _ in boxes for i in range(n))
    disj = all(any(boxes[i][1][k].b < boxes[j][1][k].a or boxes[j][1][k].b < boxes[i][1][k].a for k in range(n))
               for i in range(3) for j in range(i + 1, 3))
    if all(b[0] for b in boxes) and disj and sum(b[2] for b in boxes) == 2 and boxes[2][3]:
        print("=> DEMOSTRADO (intervalos): ASM3 completo con kLa fijo tiene 3 equilibrios distintos: 2 estables y 1 inestable")
    else:
        print("=> no concluyente", disj, nonneg)
