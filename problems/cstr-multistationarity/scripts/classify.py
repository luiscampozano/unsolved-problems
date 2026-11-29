"""Classify fully open CFSTRs by multistationarity (mass-action kinetics).

For each network in catalog/networks.json (two reversible non-flow reactions, all inflows
0 -> X_i and outflows X_i -> 0 added):

1. Jacobian criterion (Craciun-Feinberg): expand det(-J) as a polynomial in the rate
   constants and concentrations.  If every coefficient has the same sign, the network
   cannot have two positive steady states.  Result: "injective".
2. Otherwise search for a witness: two distinct positive rational points x, y and positive
   rational rate constants that make both of them steady states, checked exactly with
   fractions, plus the Jacobian determinant at each point (nonzero = nondegenerate).
   Result: "multistationary".
3. Neither: "undecided" (the paper settles these with deficiency theory).

Output: catalog/classification.json.
"""
import json, random, sys
from fractions import Fraction as F
import sympy as sp
import numpy as np
from scipy.optimize import linprog

def directed(net):
    """Directed reactions. A network given by "directed" (irreversible reactions, e.g. sub-networks of
    atoms) is used as is; otherwise each entry of "reactions" is a reversible pair."""
    if net.get("directed"): return [(tuple(a), tuple(b)) for a, b in net["directed"]]
    out = []
    for a, b in net["reactions"]:
        out.append((tuple(a), tuple(b)))
        out.append((tuple(b), tuple(a)))
    return out

def counts(y, n):
    v = [0] * n
    for i in y:
        v[i] += 1
    return v

def rhs_symbolic(net):
    n = net["n"]
    rx = directed(net)
    x = sp.symbols(f"x0:{n}", positive=True)
    k = sp.symbols(f"k0:{len(rx)}", positive=True)
    u = sp.symbols(f"u0:{n}", positive=True)
    d = sp.symbols(f"d0:{n}", positive=True)
    f = []
    for i in range(n):
        e = u[i] - d[i] * x[i]
        for r, (a, b) in enumerate(rx):
            ca, cb = counts(a, n), counts(b, n)
            mono = sp.Integer(1)
            for j in range(n):
                mono *= x[j] ** ca[j]
            e += k[r] * mono * (cb[i] - ca[i])
        f.append(e)
    return x, k, u, d, f

def jacobian_criterion(net):
    x, k, u, d, f = rhs_symbolic(net)
    J = sp.Matrix(f).jacobian(sp.Matrix(x))
    det = sp.expand((-J).det(method="berkowitz"))
    coeffs = sp.Poly(det, *(list(k) + list(d) + list(x))).coeffs()
    signs = {c > 0 for c in coeffs}
    return len(signs) == 1

def theta_rows(net, pt):
    """Rows of A with A @ theta = f(pt), theta = (k..., u..., d...)."""
    n = net["n"]
    rx = directed(net)
    rows = []
    for i in range(n):
        row = []
        for a, b in rx:
            ca, cb = counts(a, n), counts(b, n)
            mono = F(1)
            for j in range(n):
                mono *= pt[j] ** ca[j]
            row.append(mono * (cb[i] - ca[i]))
        row += [F(1) if j == i else F(0) for j in range(n)]
        row += [-pt[i] if j == i else F(0) for j in range(n)]
        rows.append(row)
    return rows

def f_exact(net, theta, pt):
    return [sum(c * t for c, t in zip(row, theta)) for row in theta_rows(net, pt)]

def jac_det_exact(net, theta, pt):
    n = net["n"]
    rx = directed(net)
    nk = len(rx)
    M = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            s = sp.Rational(0)
            if i == j:
                s -= sp.Rational(theta[nk + n + i].numerator, theta[nk + n + i].denominator)
            for r, (a, b) in enumerate(rx):
                ca, cb = counts(a, n), counts(b, n)
                if ca[j] == 0:
                    continue
                mono = sp.Rational(ca[j])
                for l in range(n):
                    e = ca[l] - (1 if l == j else 0)
                    mono *= sp.Rational(pt[l].numerator, pt[l].denominator) ** e
                s += sp.Rational(theta[r].numerator, theta[r].denominator) * mono * (cb[i] - ca[i])
            M[i, j] = s
    return M.det()

def rand_pt(n, rng):
    return [F(rng.choice([1, 2, 3, 4, 5, 6, 8, 10]), rng.choice([1, 2, 3, 4, 5])) for _ in range(n)]

def find_witness(net, rng, tries=400):
    n = net["n"]
    m = len(directed(net)) + 2 * n
    for _ in range(tries):
        x, y = rand_pt(n, rng), rand_pt(n, rng)
        if x == y:
            continue
        A = theta_rows(net, x) + theta_rows(net, y)
        Af = np.array([[float(v) for v in row] for row in A])
        res = linprog(np.zeros(m), A_eq=Af, b_eq=np.zeros(len(A)), bounds=[(1, 1e4)] * m, method="highs")
        if res.status != 0:
            continue
        # exact: nullspace of A over Q, positive combination close to the LP point
        N = sp.Matrix([[sp.Rational(v.numerator, v.denominator) for v in row] for row in A]).nullspace()
        if not N:
            continue
        B = np.array([[float(v) for v in vec] for vec in N]).T  # m x r
        c, *_ = np.linalg.lstsq(B, res.x, rcond=None)
        for den in (1, 2, 4, 8, 16, 64, 256):
            cq = [sp.Rational(round(ci * den), den) for ci in c]
            th = sum((cq[j] * N[j] for j in range(len(N))), sp.zeros(m, 1))
            if all(t > 0 for t in th):
                theta = [F(int(t.p), int(t.q)) for t in th]
                assert all(v == 0 for v in f_exact(net, theta, x))
                assert all(v == 0 for v in f_exact(net, theta, y))
                dx, dy = jac_det_exact(net, theta, x), jac_det_exact(net, theta, y)
                if dx != 0 and dy != 0:
                    return {"x": [str(v) for v in x], "y": [str(v) for v in y],
                            "theta": [str(v) for v in theta], "detJx": str(dx), "detJy": str(dy)}
    return None

if __name__ == "__main__":
    nets = json.load(open("catalog/networks.json"))
    rng = random.Random(20261128)
    out, tally = [], {}
    for idx, net in enumerate(nets):
        if jacobian_criterion(net):
            status, wit = "injective", None
        else:
            wit = find_witness(net, rng)
            status = "multistationary" if wit else "undecided"
        tally[status] = tally.get(status, 0) + 1
        out.append({"id": idx, **net, "status": status, "witness": wit})
        if idx % 50 == 0:
            print(idx, tally, flush=True)
    json.dump(out, open("catalog/classification.json", "w"), indent=1)
    print("final", tally)
