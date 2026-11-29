"""L2.3: prueba asistida por computador (aritmética de intervalos, test de Krawczyk) de que el modelo de un
tanque con kLa fijo, nitrificación y desnitrificación simultánea tiene DOS equilibrios de coexistencia distintos
(y un estado sin heterótrofos) para parámetros racionales exactos.

Krawczyk: si K(X) = x̃ − Y f(x̃) + (I − Y J(X))(X − x̃) ⊂ int(X), entonces X contiene exactamente un cero de f.
Todo se evalúa con mpmath.iv (redondeo dirigido), así que el resultado es una prueba rigurosa.
Uso: python3 fase2_L23_krawczyk.py [caso]   caso = 'caso1' (semilla 2, n.º 5834) o 'caja2' (búsqueda adversarial)
"""
import sys, json
import numpy as np
import sympy as sp
import mpmath
from mpmath import iv, mp
from fractions import Fraction
from scipy.optimize import fsolve

import os
mp.dps = int(os.environ.get('DPS', 40)); iv.dps = mp.dps
CASES = {
    'caja2': (dict(muHm=3.003, KS=17.31135, KOH=0.19848, KNO=0.3936, etag=0.60275, bH=1.89335, YH=0.73995,
                   muAm=0.77333, KNH=0.66332, KOA=0.40369, bA=0.05038, YA=0.20272, iXB=0.08954, Osat=8.0),
              dict(Sin=250.3232, Nin=12.1357, SRT=59.5494, HRT=0.2769, kla=19.2974)),
}
name = sys.argv[1] if len(sys.argv) > 1 else 'caja2'
if name == 'tri':
    c = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'datos', 'l23_tri.json')))
    CASES['tri'] = (c['p'], c['op'])
if name == 'caso1':
    c = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'datos', 'l23_caso1.json')))
    c['p'] = {k: round(v, 5) for k, v in c['p'].items()}; c['op'] = {k: round(v, 5) for k, v in c['op'].items()}
    CASES['caso1'] = (c['p'], c['op'])
pf, opf = CASES[name]
Q = lambda x: sp.Rational(str(x))               # decimal exacto → racional
p = {k: Q(v) for k, v in pf.items()}; op = {k: Q(v) for k, v in opf.items()}
D, d, kla, Sin, Nin = 1 / op['HRT'], 1 / op['SRT'], op['kla'], op['Sin'], op['Nin']

y = sp.symbols('S XH NH NO XA O')
S, XH, NH, NO, XA, O = y
s = S / (p['KS'] + S); gO = O / (p['KOH'] + O); gNO = NO / (p['KNO'] + NO)
muae = p['muHm'] * s * gO
muax = p['muHm'] * s * p['etag'] * (1 - gO) * gNO
muA = p['muAm'] * NH / (p['KNH'] + NH) * O / (p['KOA'] + O)
f = sp.Matrix([
    D * (Sin - S) - (muae + muax) * XH / p['YH'],
    (muae + muax - p['bH'] - d) * XH,
    D * (Nin - NH) - p['iXB'] * (muae + muax) * XH - (p['iXB'] + 1 / p['YA']) * muA * XA,
    -D * NO + muA * XA / p['YA'] - (1 - p['YH']) / (sp.Rational(286, 100) * p['YH']) * muax * XH,
    (muA - p['bA'] - d) * XA,
    kla * (p['Osat'] - O) - (1 - p['YH']) / p['YH'] * muae * XH - (sp.Rational(457, 100) - p['YA']) / p['YA'] * muA * XA])
J = f.jacobian(y)
f_np = sp.lambdify(y, list(f), 'numpy'); J_np = sp.lambdify(y, J.tolist(), 'numpy')
f_mp = sp.lambdify(y, list(f), 'mpmath'); J_mp = sp.lambdify(y, J.tolist(), 'mpmath')
# versiones en intervalos: las constantes racionales se encierran con iv.mpf (redondeo dirigido)
f_iv = sp.lambdify(y, list(f), modules=[{'mpf': iv.mpf}, 'mpmath'])
J_iv = sp.lambdify(y, J.tolist(), modules=[{'mpf': iv.mpf}, 'mpmath'])


def newton_mp(x0):
    x = mpmath.matrix([mpmath.mpf(v) for v in x0])
    for _ in range(60):
        F = mpmath.matrix(f_mp(*x)); Jm = mpmath.matrix(J_mp(*x))
        dx = mpmath.lu_solve(Jm, F); x = x - dx
        if mpmath.norm(dx) < mpmath.mpf(10) ** (-(mp.dps - 5)): break
    return x


def krawczyk(xt, rad):
    n = 6
    X = [iv.mpf([xt[i] - rad[i], xt[i] + rad[i]]) for i in range(n)]
    Y = mpmath.inverse(mpmath.matrix(J_mp(*xt)))
    Yi = iv.matrix(n, n)
    for i in range(n):
        for j in range(n):
            Yi[i, j] = iv.mpf(Y[i, j])
    fx = f_iv(*[iv.mpf(v) for v in xt])                 # f(x̃) con intervalos (redondeo dirigido)
    JX = J_iv(*X)
    K = []
    for i in range(n):
        acc = iv.mpf(xt[i])
        for j in range(n):
            acc -= Yi[i, j] * fx[j]
        for j in range(n):
            mij = (iv.mpf(1) if i == j else iv.mpf(0))
            for k in range(n):
                mij -= Yi[i, k] * JX[k][j]
            acc += mij * (X[j] - iv.mpf(xt[j]))
        K.append(acc)
    inside = all(K[i].a > X[i].a and K[i].b < X[i].b for i in range(n))
    return inside, X, K


# arranques: desde la reducción Ψ/G (fase2_L23_verifica) en punto flotante
sys.path.insert(0, '.')
from fase2_L23_psi import G_curve
pfl = {k: float(v) for k, v in p.items()}; Df, df = float(D), float(d)
Os, G, _ = G_curve(pfl, df, float(kla) * float(op['HRT']), float(Sin), float(Nin), nO=40000)
idx = [i for i in range(len(G) - 1) if np.isfinite(G[i]) and np.isfinite(G[i + 1]) and np.sign(G[i]) != np.sign(G[i + 1])]
mH, mA = pfl['bH'] + df, pfl['bA'] + df
qv = pfl['iXB'] + 1 / pfl['YA']; c4 = (1.71 - pfl['YA']) / pfl['YA']; g3 = (1 - pfl['YH']) / pfl['YH'] - c4 * pfl['iXB'] / qv
starts = []
for i in idx:
    Ov = Os[i]; gOv = Ov / (pfl['KOH'] + Ov)
    Nv = pfl['KNH'] * mA / (pfl['muAm'] * Ov / (pfl['KOA'] + Ov) - mA)
    S_of = lambda nov: pfl['KS'] * mH / (pfl['muHm'] * (gOv + pfl['etag'] * (1 - gOv) * nov / (pfl['KNO'] + nov)) - mH)
    psi = lambda nov: float(kla) * float(op['HRT']) * (pfl['Osat'] - Ov) - 2.86 * nov - g3 * pfl['YH'] * (float(Sin) - S_of(nov)) - c4 * (float(Nin) - Nv) / qv
    lo, hi = 0.0, 1000.0
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if psi(mid) > 0 else (lo, mid)
    NOv = lo; Sv = S_of(NOv); R = pfl['YH'] * (float(Sin) - Sv); A = (float(Nin) - Nv - pfl['iXB'] * R) / qv
    starts.append([Sv, R * Df / mH, Nv, NOv, A * Df / mA, Ov])
print(f"caso {name}: {len(starts)} coexistencias candidatas")
proved = []
for st in starts:
    x0 = fsolve(lambda z: np.array(f_np(*z), float), st, xtol=1e-14)
    xt = newton_mp(x0)
    ok = False
    for rel in ([mpmath.mpf(10) ** (-(mp.dps // 2))] + [mpmath.mpf(x) for x in ('1e-20', '1e-16', '1e-12', '1e-9')]):
        rad = [abs(v) * rel + mpmath.mpf(10) ** (-(mp.dps // 2 + 5)) for v in xt]
        ok, X, K = krawczyk(xt, rad)
        if ok: break
    eig = np.linalg.eigvals(np.array(J_np(*[float(v) for v in xt]), float))
    print(f"  S={float(xt[0]):.6f} XH={float(xt[1]):.6f} NH={float(xt[2]):.6f} NO={float(xt[3]):.6f} XA={float(xt[4]):.6f} "
          f"O={float(xt[5]):.6f} | Krawczyk {'OK (cero único en la caja, radio relativo ' + mpmath.nstr(rel, 3) + ')' if ok else 'FALLA'} "
          f"| λmáx (numérico) = {max(eig.real):+.5f}")
    proved.append((ok, X))
if len(proved) >= 2 and all(o for o, _ in proved):
    disjoint = all(any(proved[a][1][i].b < proved[b][1][i].a or proved[b][1][i].b < proved[a][1][i].a for i in range(6))
                   for a in range(len(proved)) for b in range(a + 1, len(proved)))
    pos = all(Xk[i].a > 0 for _, Xk in proved for i in range(6))
    print(f"RESULTADO: dos cajas disjuntas = {disjoint}; todas las coordenadas positivas = {pos}")
    print(f"=> DEMOSTRADO: el modelo tiene al menos {len(proved)} equilibrios de coexistencia distintos (XH > 0, XA > 0)."
          if disjoint and pos else "=> no concluyente")
print("parámetros racionales exactos:", {k: str(v) for k, v in p.items()}, {k: str(v) for k, v in op.items()})


# ---------------- estabilidad rigurosa: polinomio característico en intervalos + Routh–Hurwitz ----------------
def charpoly_iv(A, n):
    """Faddeev–LeVerrier en aritmética de intervalos: λ^n + a1 λ^(n-1) + ... + an."""
    I = [[iv.mpf(1) if i == j else iv.mpf(0) for j in range(n)] for i in range(n)]
    M = [[iv.mpf(0)] * n for _ in range(n)]
    coeffs = [iv.mpf(1)]
    c_prev = iv.mpf(1)
    for k in range(1, n + 1):
        M = [[sum((A[i][l] * M[l][j] for l in range(n)), iv.mpf(0)) + c_prev * I[i][j] for j in range(n)] for i in range(n)]
        AM_tr = sum((sum((A[i][l] * M[l][i] for l in range(n)), iv.mpf(0)) for i in range(n)), iv.mpf(0))
        c_prev = -AM_tr / k
        coeffs.append(c_prev)
    return coeffs                     # [1, a1, ..., an]


def hurwitz_minors(a):
    n = len(a) - 1
    H = [[iv.mpf(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            k = 2 * (j + 1) - (i + 1)
            if 0 <= k <= n:
                H[i][j] = a[k]
    mins = []
    for m in range(1, n):
        mins.append(iv_det([row[:m] for row in H[:m]]))
    mins.append(a[n] * mins[-1])          # Δn = a_n·Δ(n−1) (identidad exacta)
    return mins


def iv_det(M):
    n = len(M)
    if n == 1: return M[0][0]
    if n == 2: return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    tot = iv.mpf(0)
    for j in range(n):
        minor = [row[:j] + row[j + 1:] for row in M[1:]]
        term = M[0][j] * iv_det(minor)
        tot = tot + term if j % 2 == 0 else tot - term
    return tot


def certify_stability(X, n=6):
    A = J_iv(*X)
    a = charpoly_iv(A, n)
    mins = hurwitz_minors(a)
    stable = all(mm.a > 0 for mm in mins)
    det_neg = (a[n] * (iv.mpf(-1) ** n)).b < 0   # det(J) = (−1)^n a_n
    return stable, det_neg, a, mins


print("\nEstabilidad (rigurosa):")
for ok, X in proved:
    if not ok: continue
    st, dn, a, mins = certify_stability(X)
    print(f"  O ∈ [{float(X[5].a):.6f}, {float(X[5].b):.6f}]: Routh–Hurwitz todos > 0: {st}; det(J) < 0 (⇒ autovalor real positivo, inestable): {dn}")
    xm = [(X[i].a + X[i].b) / 2 for i in range(6)]
    Jex = np.array([[float(mpmath.mpf(v)) for v in row] for row in J_mp(*[mpmath.mpf(v) for v in xm])])
    print("     autovalores del jacobiano exacto:", np.round(np.sort_complex(np.linalg.eigvals(Jex)), 5))
    print("     menores de Hurwitz:", [f"[{mpmath.nstr(m.a, 6)}, {mpmath.nstr(m.b, 6)}]" for m in mins])

# estado sin heterótrofos (XH = 0): Krawczyk en las 5 variables restantes y estabilidad en el sistema completo
idx5 = [0, 2, 3, 4, 5]
f5 = sp.Matrix([f[i].subs(XH, 0) for i in idx5]); v5 = [S, NH, NO, XA, O]
J5 = f5.jacobian(v5)
f5_mp = sp.lambdify(v5, list(f5), 'mpmath'); J5_mp = sp.lambdify(v5, J5.tolist(), 'mpmath')
f5_iv = sp.lambdify(v5, list(f5), modules=[{'mpf': iv.mpf}, 'mpmath'])
J5_iv = sp.lambdify(v5, J5.tolist(), modules=[{'mpf': iv.mpf}, 'mpmath'])
z0 = fsolve(lambda z: np.array([float(v) for v in f5_mp(*z)]), [float(Sin), 2.0, 9.0, 100.0, 0.05], xtol=1e-14)
x = mpmath.matrix([mpmath.mpf(v) for v in z0])
for _ in range(60):
    dx = mpmath.lu_solve(mpmath.matrix(J5_mp(*x)), mpmath.matrix(f5_mp(*x))); x = x - dx
    if mpmath.norm(dx) < mpmath.mpf(10) ** (-35): break
rad = [abs(v) * mpmath.mpf('1e-20') + mpmath.mpf(10) ** (-25) for v in x]
X5 = [iv.mpf([x[i] - rad[i], x[i] + rad[i]]) for i in range(5)]
Y = mpmath.inverse(mpmath.matrix(J5_mp(*x)))
fx = f5_iv(*[iv.mpf(v) for v in x]); JX = J5_iv(*X5)
K = []
for i in range(5):
    acc = iv.mpf(x[i]) - sum((iv.mpf(Y[i, j]) * fx[j] for j in range(5)), iv.mpf(0))
    for j in range(5):
        mij = (iv.mpf(1) if i == j else iv.mpf(0)) - sum((iv.mpf(Y[i, k]) * JX[k][j] for k in range(5)), iv.mpf(0))
        acc += mij * (X5[j] - iv.mpf(x[j]))
    K.append(acc)
ok5 = all(K[i].a > X5[i].a and K[i].b < X5[i].b for i in range(5))
Xfull = [X5[0], iv.mpf(0), X5[1], X5[2], X5[3], X5[4]]
st, dn, a, mins = certify_stability(Xfull)
print(f"  sin heterótrofos: S={float(x[0]):.4f} NH={float(x[1]):.4f} NO={float(x[2]):.4f} XA={float(x[3]):.4f} O={float(x[4]):.6f} | "
      f"Krawczyk {'OK' if ok5 else 'FALLA'} | XA > 0: {X5[3].a > 0} | Routh–Hurwitz todos > 0: {st}")
