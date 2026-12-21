"""F2b: two-tank argument, searched exactly.

Two steady states x and x' = (l x0, m x1) with the same constants.  For weights (p0, p1, q0, q1) the combination
  sum_i p_i f_i(x) - q_i f_i(x') = 0
is linear in the constants; the coefficient of each one, divided by its monomial at x, is
  inflow i: p_i - q_i;   outflow i: l_i q_i - p_i;   reaction a -> b: sum_i (b_i - a_i)(p_i - q_i l^a).
If all are >= 0 and an inflow one is > 0 (inflows are > 0), there is no second steady state with these ratios.
The weights are extreme rays: three coefficients equal to 0, hence polynomials in l, m.
For each network and region of (l, m) this lists rays that are valid on a whole sample of the region."""
import itertools, sys
import numpy as np, sympy as sp
sys.path.insert(0, "scripts")
import classify as C
from f0_certs7 import NETS, V
l, m = sp.symbols("l m", positive=True)

def cons(directed):
    out = []; names = []
    for i, z in enumerate((l, m)):
        e = [0, 0, 0, 0]; e[i] = 1; e[2 + i] = -1; out.append(e); names.append(f"u{i}")
        e = [0, 0, 0, 0]; e[i] = -1; e[2 + i] = z; out.append(e); names.append(f"d{i}")
    for r, (a, b) in enumerate(directed):
        s = [b.count(i) - a.count(i) for i in (0, 1)]; mo = l ** a.count(0) * m ** a.count(1)
        out.append([s[0], s[1], -mo * s[0], -mo * s[1]]); names.append(f"k{r}")
    return out, names

def rays(cs):
    seen = {}
    for t in itertools.combinations(range(len(cs)), 3):
        M = sp.Matrix([cs[i] for i in t]); v = [sp.expand((-1) ** j * M[:, [c for c in range(4) if c != j]].det()) for j in range(4)]
        if all(x == 0 for x in v): continue
        g = sp.gcd_list(v); v = [sp.factor(sp.cancel(x / g)) for x in v]
        if next(x for x in v if x != 0).could_extract_minus_sign(): v = [sp.expand(-x) for x in v]
        seen.setdefault(tuple(sp.factor(x) for x in v), t)
    return list(seen)

def region_samples(seed=0, n=400):
    r = np.random.default_rng(seed); g = lambda k: np.exp(r.choice([.01, .1, 1, 3], k) * r.random(k))
    a, b, c = g(n), g(n), g(n)
    return {"l>=m>1": (a * b, b), "m>=l>1": (b, a * b), "l>1=m": (a, 1 + 0 * a), "l=1<m": (1 + 0 * a, a), "l>1>m": (a, 1 / b)}

def analyse(directed):
    cs, names = cons(directed); rs = rays(cs); res = {}
    F = [sp.lambdify((l, m), r, "numpy") for r in rs]; G = sp.lambdify((l, m), sp.Matrix(cs), "numpy")
    for reg, (L, M_) in region_samples().items():
        A = np.array([np.array(G(x, y), float) for x, y in zip(L, M_)])       # n x c x 4
        ok = []; cov = []
        for r, f in zip(rs, F):
            W = np.array([np.array(f(x, y), float) for x, y in zip(L, M_)]); val = np.einsum("ncj,nj->nc", A, W)
            sc = 1e-9 * np.abs(A).max(axis=(1, 2)) * (np.abs(W).max(axis=1) + 1e-300)
            for sg in (1, -1):
                good = (sg * val >= -sc[:, None]).all(axis=1) & ((sg * val[:, [0, 2]]).max(axis=1) > sc)
                cov.append((good, sg, r))
                if good.all(): ok.append((sg, r))
        un = np.any([c[0] for c in cov], axis=0)
        res[reg] = (ok, un.mean(), cov)
    return res, names

if __name__ == "__main__":
    for n in NETS:
        d = C.directed({"n": 2, "reactions": [[V[u], V[v]] for u, v in (q.split("-") for q in n.split())]})
        res, _ = analyse(d); print("==", n)
        for reg, (ok, un, cov) in res.items():
            ok.sort(key=lambda t: sum(sp.count_ops(x) for x in t[1]))
            print(f"   {reg:8s} rays valid on the whole region: {len(ok):2d}  covered {un:.3f}", [(s, *map(str, r)) for s, r in ok[:2]],
                  "" if ok else sorted([(round(c[0].mean(), 2), c[1], tuple(map(str, c[2]))) for c in cov], key=lambda t: -t[0])[:4], flush=True)
