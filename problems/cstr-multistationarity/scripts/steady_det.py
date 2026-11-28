"""Sign of det(-J) at every positive steady state, exactly.

At a steady state u = d x - S r(k, x), so d_i = (u_i + (S r)_i) / x_i. Substituting this into
det(-J) and multiplying by x_1 ... x_n gives a polynomial P(u, k, x). If every coefficient of P is
positive, then det(-J) > 0 at every positive steady state, for every choice of parameters.
(For a fully open network whose trajectories stay bounded this gives a unique steady state by
degree theory; that step is not formalized here.)"""
import json, sys
import sympy as sp
sys.path.insert(0, "scripts")
import classify as C

def steady_det_positive(net):
    x, k, u, d, f = C.rhs_symbolic(net)
    J = sp.Matrix(f).jacobian(sp.Matrix(x))
    det = (-J).det(method="berkowitz")
    sub = {}
    for i in range(net["n"]):
        prod_i = sp.expand(f[i] - u[i] + d[i] * x[i])  # = (S r)_i
        sub[d[i]] = (u[i] + prod_i) / x[i]
    P = sp.expand(sp.together(det.subs(sub)) * sp.Mul(*x))
    P = sp.expand(sp.cancel(P))
    num, den = sp.fraction(sp.together(P))
    coeffs = sp.Poly(sp.expand(num), *(list(u) + list(k) + list(x))).coeffs()
    return all(c > 0 for c in coeffs), sum(1 for c in coeffs if c < 0)

if __name__ == "__main__":
    out = {}
    for src in sys.argv[1:]:
        nets = [e for e in json.load(open(src)) if e["status"] == "undecided" and not e["inherited"]]
        ok = 0
        for e in nets:
            pos, nneg = steady_det_positive(e)
            ok += pos
            out[f"{src.split('/')[-1]}:{e['id']}"] = {"positive": pos, "negative_terms": nneg}
        print(src, "undecided", len(nets), "det(-J) > 0 at every steady state (positive coefficients):", ok, flush=True)
    json.dump(out, open("catalog/steady_det.json", "w"), indent=1)
