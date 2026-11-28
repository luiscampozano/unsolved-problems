"""Exact rational witness from a z3_unique3 model: x = (1,...,1), y and k from the model,
d_i = N_i/(y_i - 1) (or a large value when y_i = 1), u_i = d_i - (S k)_i; then checked exactly."""
import math, sys
from fractions import Fraction as F
sys.path.insert(0, "scripts")
import classify as C
def witness(net, m):
    n = net["n"]; R = C.directed(net)
    k = [F(m[f"k{r}"]) if f"k{r}" in m else F(1) for r in range(len(R))]
    y = [F(m[f"y{j}"]) if f"y{j}" in m else F(1) for j in range(n)]
    S = [[C.counts(b, n)[j] - C.counts(a, n)[j] for j in range(n)] for a, b in R]
    mono = lambda z, a: math.prod(z[j] ** C.counts(a, n)[j] for j in range(n))
    N = [sum(S[r][j] * k[r] * (mono(y, R[r][0]) - 1) for r in range(len(R))) for j in range(n)]
    Sk = [sum(S[r][j] * k[r] for r in range(len(R))) for j in range(n)]
    d = [N[j] / (y[j] - 1) if y[j] != 1 else max(F(1), Sk[j] + 1) for j in range(n)]
    u = [d[j] - Sk[j] for j in range(n)]
    th = k + u + d; x = [F(1)] * n
    assert all(t > 0 for t in th) and y != x
    assert all(v == 0 for v in C.f_exact(net, th, x)) and all(v == 0 for v in C.f_exact(net, th, y))
    return {"x": [str(t) for t in x], "y": [str(t) for t in y], "theta": [str(t) for t in th],
            "detJx": str(C.jac_det_exact(net, th, x)), "detJy": str(C.jac_det_exact(net, th, y)), "method": "z3 model"}
