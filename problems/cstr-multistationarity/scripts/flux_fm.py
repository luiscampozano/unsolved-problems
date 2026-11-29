"""Flux encoding (flux_case.py) with psi eliminated exactly by Fourier-Motzkin.
Every constraint is written as  c_psi * psi + rest > 0  where c_psi is a constant (+-S or +-1)
(the g-sign rows are multiplied out so that all are '> 0'). For c_psi > 0 the row is a lower
bound on psi, for c_psi < 0 an upper bound; psi exists iff every lower bound is below every
upper bound, which is the set of pairwise combinations |c_j| row_i + c_i row_j > 0. Exact.
Usage: flux_fm.py <id> <q> <timeout_s> [elim_phi]"""
import json, re, sys, time, itertools
import sympy as sp
import z3
sys.path.insert(0, "scripts")
import classify as C
import yices_case as Y
from z3_split import patterns

def rows_for(net, pat, q, gsign, extra_side=()):
    n = net["n"]; R = C.directed(net)
    Ys = sp.symbols(f"y0:{n}", positive=True)
    others = [r for r in range(len(R)) if r not in (q, q + 1)]
    K = {r: sp.Symbol(f"k{r}", positive=True) for r in others}
    phi, psi = sp.symbols("phi psi")
    mono = lambda a: sp.Mul(*[Ys[j] ** C.counts(a, n)[j] for j in range(n)])
    a, b = R[q]; g = mono(a) - mono(b)
    rows = []   # expressions that must be > 0
    side = []   # polynomial side conditions (in y only), > 0
    assert all(p != 0 for p in pat), "flux encoding implemented only for patterns without y_i = 1"
    for i, p in enumerate(pat):
        S = [C.counts(bb, n)[i] - C.counts(aa, n)[i] for aa, bb in R]
        Ni = sum(S[r] * K[r] * (mono(R[r][0]) - 1) for r in others) + S[q] * (psi - phi)
        Ui = sum(S[r] * K[r] * (mono(R[r][0]) - Ys[i]) for r in others) + S[q] * (psi - Ys[i] * phi)
        rows += [sp.expand(p * Ni), sp.expand(p * Ui)]
        side.append(sp.expand(p * (Ys[i] - 1)))
    rows += [sp.expand(gsign * (psi - phi * mono(b))), sp.expand(gsign * (psi - phi * mono(a)))]
    side.append(sp.expand(gsign * g))
    side += [sp.sympify(e) for e in extra_side]
    return Ys, K, phi, psi, rows, side

def fm(rows, v):
    keep, lo, hi = [], [], []
    for r in rows:
        c = sp.expand(r).coeff(v, 1); rest = sp.expand(r - c * v)
        if c == 0: keep.append(r)
        elif c.is_number and c > 0: lo.append((c, rest))
        elif c.is_number and c < 0: hi.append((c, rest))
        else: raise ValueError("non-constant coefficient for " + str(v) + ": " + str(c))
    for (ci, ri), (cj, rj) in itertools.product(lo, hi):
        keep.append(sp.expand(-cj * ri + ci * rj))
    return keep

def smt(Ys, K, rows, side, extra_vars=(), eqs=()):
    env = {str(s): z3.Real(str(s)) for s in list(Ys) + list(K.values()) + list(extra_vars)}
    Z = lambda e: eval(str(e).replace("^", "**"), {}, env)
    cons = [env[str(s)] > 0 for s in list(Ys) + list(K.values())] + [env[str(list(K.values())[0])] == 1]
    cons += [Z(e) > 0 for e in side] + [Z(e) == 0 for e in eqs] + [Z(e) > 0 for e in rows]
    s = z3.Solver(); s.add(*cons); txt = s.to_smt2()
    txt = re.sub(r"\(\^ (\S+) (\d+)(?:\.0)?\)", lambda m: "(* " + " ".join([m.group(1)] * int(m.group(2))) + ")", txt)
    return "(set-logic QF_NRA)\n" + txt

if __name__ == "__main__":
    nets = {str(e["id"]): e for e in json.load(open("catalog/classification_r3_n3.json"))}
    i, q, tmo = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
    pats = list(patterns(3))
    if "all" in sys.argv: todo = pats
    else:
        z = json.load(open("catalog/z3_r3_n3.json")); todo = [p for p, v in zip(pats, z[i]["cases"]) if v != "unsat"]
    for pat in todo:
        out = []
        for gs in (1, -1):
            Ys, K, phi, psi, rows, side = rows_for(nets[i], pat, q, gs)
            rows = fm(rows, psi)
            t = time.time(); v = Y.yices(smt(Ys, K, rows, side, (phi,)), tmo)
            out.append(f"g{'>' if gs > 0 else '<'}0:{v}({time.time()-t:.1f}s,{len(rows)} rows)")
        print(i, pat, " ".join(out), flush=True)


def subst_branches(Ys, rows, pos, eqs):
    """Remove equalities e = A*v + B = 0 (linear in some y-variable v) exactly, by branching:
    A != 0: v = -B/A is substituted; every strict inequality c > 0 becomes numer*denom > 0 (same
            sign since denom != 0), the positivity v > 0 is kept the same way, and A^2 > 0 is added;
    A = 0:  then B = 0 too; both are kept as equalities, v is not eliminated.
    Equalities not linear in any variable are kept as they are. Returns a list of branches
    (rows, pos, eqs) whose union is exactly the original set."""
    if not eqs: return [(rows, pos, eqs)]
    e, rest = sp.expand(eqs[0]), list(eqs[1:])
    for v in Ys:
        if sp.degree(e, v) == 1:
            A = sp.expand(e.coeff(v, 1)); B = sp.expand(e - A * v)
            sol = -B / A
            def T(c):
                t = sp.together(sp.sympify(c).subs(v, sol)); return sp.expand(sp.numer(t) * sp.denom(t))
            def Te(c):
                return sp.expand(sp.numer(sp.together(sp.sympify(c).subs(v, sol))))
            out = subst_branches(Ys, [T(r) for r in rows], [T(c) for c in pos] + [T(sol), sp.expand(A ** 2)], [Te(c) for c in rest])
            if not (A.is_number and A != 0):
                out += subst_branches(Ys, rows, pos, rest + [A, B]) if A != 0 else []
            return out
    tail = subst_branches(Ys, rows, pos, rest)
    return [(r, p, [e] + q) for r, p, q in tail]
