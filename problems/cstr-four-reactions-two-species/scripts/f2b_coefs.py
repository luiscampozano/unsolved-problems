"""F2b: exact check of the weights chosen for each family.  Every coefficient is factored and its sign is checked on a
grid that includes the borders of each region.  Writes nothing."""
import sys, numpy as np, sympy as sp
sys.path.insert(0, "scripts")
import classify as C
from f0_certs7 import NETS, V
from f2b_rays import cons, l, m
O = sp.Integer(0); I = sp.Integer(1); T = sp.Integer(2)
OPP = [("lm>=1", (l*m, O, I, O)), ("lm<1", (O, -l*m, O, -I))]
A = (l, O, I, O); B = (O, m, O, I); G = (l*m*(l-1), l*m*(m-1), m*(l-1), l*(m-1)); D = (l, 2*l, I, T); E_ = (2*m, m, T, I)
W = [{"l>=m>=1": (m, m, I, I), "m>=l>=1": (l, l, I, I), **dict(OPP)}, {"l>=m>=1": G, "m>=l>=1": G, "l>1>m": G}, {"l>=m>=1": A, "m>=l>=1": D, **dict(OPP)},
     {"l>=m>=1": A, "m>=l>=1": B, **dict(OPP)}, {"l>=m>=1": E_, "m>=l>=1": D, **dict(OPP)}, {"l>=m>=1": A, "m>=l>=1": D, "l>1>m": A}, {"l>=m>=1": A, "m>=l>=1": B, "l>1>m": A}]
g = np.concatenate([1 + np.array([0, 1e-3, .05, .3, 1, 4, 30]), 1 / (1 + np.array([1e-3, .05, .3, 1, 4, 30]))])
L, M = (a.ravel() for a in np.meshgrid(g, g)); half = (L > 1) | ((L == 1) & (M > 1))
REG = {"l>=m>=1": half & (L >= M) & (M >= 1), "m>=l>=1": half & (M >= L) & (L >= 1), "l>1>m": half & (M < 1), "lm>=1": half & (M < 1) & (L*M >= 1), "lm<1": half & (M < 1) & (L*M < 1)}
if __name__ == "__main__":
    for n, w in zip(NETS, W):
        d = C.directed({"n": 2, "reactions": [[V[u], V[v]] for u, v in (q.split("-") for q in n.split())]}); cs, names = cons(d); print("==", n)
        for reg, p in w.items():
            co = [sp.factor(sum(a*b for a, b in zip(c, p))) for c in cs]; s = REG[reg]
            v = np.array([np.broadcast_to(sp.lambdify((l, m), c)(L, M), L.shape)[s] for c in co])
            print("  ", reg, "min", v.min(), "strict", v[:4].max(axis=0).min() > 0, [str(c) for c in co[4:] if c != 0])
