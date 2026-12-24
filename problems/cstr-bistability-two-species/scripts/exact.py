"""Exact rational witnesses.  A witness is (S, k, u, d, [p1,p2,p3]) with every number a positive rational."""
from fractions import Fraction as Q
import math
from crn import *


def nullspace(M):
    """Reduced row echelon null space of a rational matrix (list of rows)."""
    M = [r[:] for r in M]; n = len(M[0]); piv = []; r = 0
    for c in range(n):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        pv = M[r][c]; M[r] = [v / pv for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                q = M[i][c]; M[i] = [a - q * b for a, b in zip(M[i], M[r])]
        piv.append(c); r += 1
        if r == len(M): break
    free = [c for c in range(n) if c not in piv]
    out = []
    for f in free:
        v = [Q(0)] * n; v[f] = Q(1)
        for i, c in enumerate(piv): v[c] = -M[i][f]
        out.append(v)
    return out


def rows(S, P):
    R = []
    for sp in (0, 1):
        for x, y in P:
            row = [Q(0)] * 4
            row[sp] = Q(1); row[2 + sp] = -(x, y)[sp]
            row += [(DIRS[i][1][sp] - DIRS[i][0][sp]) * mono(DIRS[i][0], x, y) for i in S]
            R.append(row)
    return R


def check(S, k, u, d, pts, need=2):
    """Exact check: all constants and points positive, pts distinct steady states, first and last with trace<0<det."""
    S = list(S)
    if not all(v > 0 for v in list(k) + list(u) + list(d)): return False
    if len(k) != len(S) or len(set(pts)) != len(pts): return False
    stable = 0
    for x, y in pts:
        if not (x > 0 and y > 0): return False
        if field(S, k, u, d, x, y) != (0, 0): return False
        de, tr = det_tr(jac(S, k, d, x, y))
        stable += de > 0 and tr < 0
    return stable >= need


def rat(v, den):
    """Rational close to the positive real v with about `den` relative precision."""
    e = 10 ** max(0, math.ceil(math.log10(den / v)))
    return Q(round(v * e), e)


def exact3(S, pts):
    """S of any size: exact vertex solution when the flux ray is unique (three reactions)."""
    ns = nullspace(rows(S, pts))
    if len(ns) != 1: return None
    v = ns[0]
    if all(t < 0 for t in v): v = [-t for t in v]
    if not all(t > 0 for t in v): return None
    return v[:2], v[2:4], v[4:]


def rat_triple(P, mode, den):
    """Rational points near P that satisfy the mode equations exactly (single modes only)."""
    (x1, y1), (x2, y2), (x3, y3) = [(rat(x, den), rat(y, den)) for x, y in P]
    mf, mg = mode
    if mf and mg: return None
    try:
        if mf == (1, 1):
            al = (x3 * y3 - x1 * y1) / (x3 - x1); x2 = (x1 * y1 - al * x1) / (y2 - al)
        elif mf:
            q = mf[1]; x2 = x1 + (x3 - x1) * (y2 ** q - y1 ** q) / (y3 ** q - y1 ** q)
        if mg == (1, 1):
            al = (x3 * y3 - x1 * y1) / (y3 - y1); y2 = (x1 * y1 - al * y1) / (x2 - al)
        elif mg:
            q = mg[0]; y2 = y1 + (y3 - y1) * (x2 ** q - x1 ** q) / (x3 ** q - x1 ** q)
    except ZeroDivisionError:
        return None
    if not (x1 < x2 < x3 and (y2 - y1) * (y3 - y2) > 0 or x1 < x2 < x3 and len({y1, y2, y3}) == 3) or min(x2, y2) <= 0: return None
    return [(x1, y1), (x2, y2), (x3, y3)]


def solve_flows(T, pts, kap, den):
    """Constants k near kap (positive reals) that satisfy both curvature equations exactly at the rational points pts,
    and the flows (u, d) that they force.  None if something is not positive."""
    n = len(T); z = [[p[0] for p in pts], [p[1] for p in pts]]
    C = []
    for q in (0, 1):
        t1, t2, t3 = z[q]; lam = (t2 - t1) / (t3 - t1)
        C.append([(DIRS[i][1][q] - DIRS[i][0][q]) * (mono(DIRS[i][0], *pts[1]) - (1 - lam) * mono(DIRS[i][0], *pts[0])
                  - lam * mono(DIRS[i][0], *pts[2])) for i in T])
    rowsC = [r for r in C if any(r)]
    k = [rat(v, den) for v in kap]
    if len(rowsC) == 1:
        r = rowsC[0]; j = max(range(n), key=lambda j: abs(float(r[j])) * kap[j])
        k[j] = -sum(r[i] * k[i] for i in range(n) if i != j) / r[j]
    elif len(rowsC) == 2:
        a, b = rowsC
        sc = [max(abs(float(v)) * w for v, w in zip(r, kap)) for r in (a, b)]
        det = lambda i, j: a[i] * b[j] - a[j] * b[i]
        i, j = max(combinations(range(n), 2), key=lambda t: abs(float(det(*t))) * kap[t[0]] * kap[t[1]]) if n > 1 else (0, 0)
        D = det(i, j)
        if D == 0: return None
        ra = -sum(a[t] * k[t] for t in range(n) if t not in (i, j)); rb = -sum(b[t] * k[t] for t in range(n) if t not in (i, j))
        k[i] = (ra * b[j] - rb * a[j]) / D; k[j] = (a[i] * rb - b[i] * ra) / D
    if not all(v > 0 for v in k): return None
    u, d = [], []
    for q in (0, 1):
        S = [sum((DIRS[i][1][q] - DIRS[i][0][q]) * v * mono(DIRS[i][0], *p) for i, v in zip(T, k)) for p in (pts[0], pts[2])]
        dq = (S[1] - S[0]) / (z[q][2] - z[q][0]); d.append(dq); u.append(dq * z[q][0] - S[0])
    return k, u, d


def exact_vertex(T, P, kap, mode=(None, None), dens=(10**7, 10**5, 1000, 100, 30, 10)):
    """T = support of an LP solution kap at P.  Exact constants for rational points near P, or None.  Simplest found."""
    out = None
    for den in dens:
        pts = rat_triple(P, mode, den)
        if pts is None: continue
        w = solve_flows(T, pts, kap, den)
        if w and check(T, *w, pts): out = (T,) + w + (pts,)
    return out
