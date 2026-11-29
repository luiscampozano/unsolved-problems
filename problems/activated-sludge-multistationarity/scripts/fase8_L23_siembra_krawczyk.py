"""Pendiente 3 (siembra + desnitrificación simultánea, L2.3): ¿la siembra X_H,in > 0 garantiza un solo estado?
NO en general: prueba asistida por computador (Krawczyk + Routh–Hurwitz en intervalos, como fase2_L23_krawczyk.py)
de que con X_H,in > 0 el caso 'tri' sigue teniendo tres equilibrios, dos de ellos estables (biestabilidad).
Además, por continuación numérica, el umbral de siembra que elimina la biestabilidad.
Uso: DPS=60 python3 fase8_L23_siembra_krawczyk.py [XHIN racional, p. ej. 1/10] | umbral"""
import sys, os, json
import numpy as np, sympy as sp, mpmath
from mpmath import iv, mp
from scipy.optimize import fsolve
mp.dps = int(os.environ.get('DPS', 60)); iv.dps = mp.dps
c = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'datos', 'l23_tri.json')))
Q = lambda x: sp.Rational(str(x))
p = {k: Q(v) for k, v in c['p'].items()}; op = {k: Q(v) for k, v in c['op'].items()}
D, d, kla, Sin, Nin = 1 / op['HRT'], 1 / op['SRT'], op['kla'], op['Sin'], op['Nin']
y = sp.symbols('S XH NH NO XA O'); S, XH, NH, NO, XA, O = y; XHin = sp.Symbol('XHin')
s = S / (p['KS'] + S); gO = O / (p['KOH'] + O); gNO = NO / (p['KNO'] + NO)
muae = p['muHm'] * s * gO; muax = p['muHm'] * s * p['etag'] * (1 - gO) * gNO
muA = p['muAm'] * NH / (p['KNH'] + NH) * O / (p['KOA'] + O)
fsym = sp.Matrix([
    D * (Sin - S) - (muae + muax) * XH / p['YH'],
    D * XHin + (muae + muax - p['bH'] - d) * XH,
    D * (Nin - NH) - p['iXB'] * (muae + muax) * XH - (p['iXB'] + 1 / p['YA']) * muA * XA,
    -D * NO + muA * XA / p['YA'] - (1 - p['YH']) / (sp.Rational(286, 100) * p['YH']) * muax * XH,
    (muA - p['bA'] - d) * XA,
    kla * (p['Osat'] - O) - (1 - p['YH']) / p['YH'] * muae * XH - (sp.Rational(457, 100) - p['YA']) / p['YA'] * muA * XA])
# puntos de partida: los tres equilibrios sin siembra (fase2_L23_tri_siembra.py y Newton)
STARTS = [[318.837107, 133.658117, 2.389118, 10.942505, 298.228932, 0.031989],
          [158.423452, 1150.711026, 0.216087, 1.027040, 94.545126, 0.409593]]

def setup(xhin):
    f = fsym.subs(XHin, xhin); J = f.jacobian(y)
    return (sp.lambdify(y, list(f), 'numpy'), sp.lambdify(y, J.tolist(), 'numpy'), sp.lambdify(y, list(f), 'mpmath'),
            sp.lambdify(y, J.tolist(), 'mpmath'), sp.lambdify(y, list(f), modules=[{'mpf': iv.mpf}, 'mpmath']),
            sp.lambdify(y, J.tolist(), modules=[{'mpf': iv.mpf}, 'mpmath']))

def all_equilibria(f_np, J_np, n=400, seed=0):
    rng = np.random.default_rng(seed); sols = []
    lo = np.log([1e-2, 1e-1, 1e-3, 1e-3, 1e-1, 1e-4]); hi = np.log([float(Sin), 5000, float(Nin), 200, 2000, 7.9])
    for st in STARTS + [list(np.exp(rng.uniform(lo, hi))) for _ in range(n)]:
        z, info, ier, _ = fsolve(lambda v: np.array(f_np(*v), float), st, fprime=lambda v: np.array(J_np(*v), float),
                                 full_output=True, xtol=1e-13)
        if ier != 1 or np.any(z[[0,1,2,3,5]] <= 0) or z[4] < -1e-9 or np.max(np.abs(f_np(*z))) > 1e-7: continue
        if not any(np.allclose(z, w, rtol=1e-6) for w in sols): sols.append(z)
    return sorted(sols, key=lambda v: v[5])

def krawczyk(xt, rad, f_iv, J_iv, J_mp):
    n = 6; X = [iv.mpf([xt[i] - rad[i], xt[i] + rad[i]]) for i in range(n)]
    Y = mpmath.inverse(mpmath.matrix(J_mp(*xt)))
    fx = f_iv(*[iv.mpf(v) for v in xt]); JX = J_iv(*X); K = []
    for i in range(n):
        acc = iv.mpf(xt[i]) - sum((iv.mpf(Y[i, j]) * fx[j] for j in range(n)), iv.mpf(0))
        for j in range(n):
            mij = (iv.mpf(1) if i == j else iv.mpf(0)) - sum((iv.mpf(Y[i, k]) * JX[k][j] for k in range(n)), iv.mpf(0))
            acc += mij * (X[j] - iv.mpf(xt[j]))
        K.append(acc)
    return all(K[i].a > X[i].a and K[i].b < X[i].b for i in range(n)), X

def charpoly_iv(A, n):
    I = [[iv.mpf(1) if i == j else iv.mpf(0) for j in range(n)] for i in range(n)]
    M = [[iv.mpf(0)] * n for _ in range(n)]; coeffs = [iv.mpf(1)]; cp = iv.mpf(1)
    for k in range(1, n + 1):
        M = [[sum((A[i][l] * M[l][j] for l in range(n)), iv.mpf(0)) + cp * I[i][j] for j in range(n)] for i in range(n)]
        cp = -sum((sum((A[i][l] * M[l][i] for l in range(n)), iv.mpf(0)) for i in range(n)), iv.mpf(0)) / k
        coeffs.append(cp)
    return coeffs

def iv_det(M):
    if len(M) == 1: return M[0][0]
    if len(M) == 2: return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    tot = iv.mpf(0)
    for j in range(len(M)):
        t = M[0][j] * iv_det([r[:j] + r[j + 1:] for r in M[1:]]); tot = tot + t if j % 2 == 0 else tot - t
    return tot

def hurwitz(a):
    n = len(a) - 1; H = [[a[2 * (j + 1) - (i + 1)] if 0 <= 2 * (j + 1) - (i + 1) <= n else iv.mpf(0) for j in range(n)] for i in range(n)]
    mins = [iv_det([r[:m] for r in H[:m]]) for m in range(1, n)]; mins.append(a[n] * mins[-1]); return mins

if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'umbral':
        def ncoex(x):
            f_np, J_np, *_ = setup(sp.Rational(str(x)))
            return len([z for z in all_equilibria(f_np, J_np, n=60) if z[4] > 1e-6])
        lo, hi = 0.05, 0.1                       # 3 coexistencias en lo, 1 en hi
        for _ in range(12):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if ncoex(mid) >= 3 else (lo, mid)
        print(f"umbral de siembra del caso tri (continuación numérica): X_H,in* ≈ {lo:.4f}–{hi:.4f} mg DQO/L")
        sys.exit()
    xhin = sp.Rational(sys.argv[1] if len(sys.argv) > 1 else '1/10')
    f_np, J_np, f_mp, J_mp, f_iv, J_iv = setup(xhin)
    E = [z for z in all_equilibria(f_np, J_np) if z[4] > 1e-6]     # coexistencias (X_A > 0)
    print(f"caso tri con X_H,in = {xhin} mg DQO/L: {len(E)} coexistencias candidatas")
    boxes = []
    for z in E:
        x = mpmath.matrix([mpmath.mpf(v) for v in z])
        for _ in range(80):
            dx = mpmath.lu_solve(mpmath.matrix(J_mp(*x)), mpmath.matrix(f_mp(*x))); x = x - dx
            if mpmath.norm(dx) < mpmath.mpf(10) ** (-(mp.dps - 8)): break
        ok = False
        for rel in ('1e-25', '1e-20', '1e-15', '1e-10'):
            rad = [abs(v) * mpmath.mpf(rel) for v in x]
            ok, X = krawczyk(x, rad, f_iv, J_iv, J_mp)
            if ok: break
        a = charpoly_iv(J_iv(*X), 6); mins = hurwitz(a)
        stable = all(m.a > 0 for m in mins); det_neg = a[6].b < 0
        boxes.append((ok, X, stable))
        print(f"  O={float(x[5]):.5f} X_H={float(x[1]):.2f} X_A={float(x[4]):.2f} | Krawczyk {'OK' if ok else 'FALLA'} | "
              f"Routh–Hurwitz todos > 0 (estable): {stable} | det(J) < 0 (inestable): {det_neg}")
    disj = all(any(boxes[i][1][k].b < boxes[j][1][k].a or boxes[j][1][k].b < boxes[i][1][k].a for k in range(6))
               for i in range(len(boxes)) for j in range(i + 1, len(boxes)))
    pos = all(X[k].a > 0 for _, X, _ in boxes for k in range(6))
    nst = sum(1 for ok, _, st in boxes if ok and st)
    if all(ok for ok, _, _ in boxes) and disj and pos:
        print(f"=> DEMOSTRADO (intervalos): con X_H,in = {xhin} hay al menos {len(boxes)} coexistencias distintas y {nst} son estables")
    else:
        print("=> no concluyente")
