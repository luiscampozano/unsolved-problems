"""Convex/concave argument for two-species networks whose cross-dependence is linear.

If f_A = alpha(a) + c*b and f_B = beta(b) + c'*a with constants c, c' > 0, alpha and beta
quadratics with alpha(0), beta(0) > 0 and nonpositive leading coefficients, then:
- f_A = 0 gives b = g(a) = -alpha(a)/c, convex, g(0) < 0, increasing wherever g > 0;
- f_B = 0 gives a = h(b) = -beta(b)/c', convex, h(0) < 0, increasing wherever h > 0.
On the positive quadrant the second curve is the graph b = h^{-1}(a) of a concave increasing
function starting at (0, b*) with b* > 0, and the first starts at (a*, 0) with a* > 0. Their
difference h^{-1} - g is concave on [a*, inf) and positive at a*, so it has at most one zero.
Hence at most one positive steady state."""
import json, sys
import sympy as sp
sys.path.insert(0, "scripts")
import classify as C
from descartes2 import coeff_sign

def applies(net):
    x, k, u, d, f = C.rhs_symbolic(net)
    a, b = x
    fA, fB = sp.expand(f[0]), sp.expand(f[1])
    def ok(F, own, other):
        P = sp.Poly(F, own, other)
        if P.degree(other) != 1 or P.degree(own) > 2: return False
        c = sp.expand(F.coeff(other, 1))
        if c.has(own) or coeff_sign(c) != 1: return False
        al = sp.expand(F - c * other)
        if al.has(other): return False
        c0 = al.subs(own, 0); c2 = sp.expand(al).coeff(own, 2)
        return coeff_sign(c0) == 1 and (c2 == 0 or coeff_sign(c2) == -1)
    return ok(fA, a, b) and ok(fB, b, a)

if __name__ == "__main__":
    d = json.load(open("catalog/descartes_r3_n2.json"))
    nets = {str(e["id"]): e for e in json.load(open("catalog/classification_r3_n2.json"))}
    hits = [i for i, v in d.items() if not v["ok"] and applies(nets[i])]
    for i in hits:
        d[i]["ok"] = True; d[i]["how"] = "convex/concave curves (scripts/concave2.py)"
    json.dump(d, open("catalog/descartes_r3_n2.json", "w"), indent=1)
    print("new by convex/concave:", hits, "| total unique:", sum(v["ok"] for v in d.values()), "of", len(d))
