"""All-flux encoding + exact Fourier-Motzkin: decides one sign case with no rate constants left.

Every reversible pair j (directed reactions 2j: a_j -> b_j and 2j+1: b_j -> a_j) is replaced by its
net fluxes phi_j = J_j(x) = k_{2j} - k_{2j+1} (x = (1,...,1)) and psi_j = J_j(y). With
g_j = y^a_j - y^b_j: k_{2j} = (psi_j - phi_j y^b_j)/g_j, k_{2j+1} = (psi_j - phi_j y^a_j)/g_j, so the
positivity of the pair's constants is, by the sign s_j of g_j:
  s_j = +1: psi_j - phi_j y^b_j > 0, psi_j - phi_j y^a_j > 0;  s_j = -1: both < 0;
  s_j = 0: psi_j = phi_j y^b_j (and every phi_j is attainable).
Steady-state conditions (z3_unique3.py, after eliminating u and d):
  p_i * sum_j S_ij (psi_j - phi_j) > 0,   p_i * sum_j S_ij (psi_j - y_i phi_j) > 0.
All conditions are homogeneous linear strict inequalities in the free variables (phi, psi), with
coefficients polynomial in y. Fourier-Motzkin eliminates the variables; when a coefficient's sign is
not determined by the side conditions on y it splits the case (Z3 decides signs: questions in y
only). A branch is impossible iff a row with all coefficients zero remains (it reads 0 > 0) or its
side conditions on y are unsatisfiable. Usage: allflux.py <classification.json> <id> [pattern|all]"""
import itertools, json, sys, time
import sympy as sp
import z3
sys.path.insert(0, "scripts")
import classify as C
from z3_split import patterns

class Ctx:
    def __init__(self, Ys):
        self.Ys = Ys; self.env = {str(s): z3.Real(str(s)) for s in Ys}; self.cache = {}
    def Z(self, e): return eval(str(e).replace("^", "**"), {}, self.env)
    def sat(self, pos, eqs, tmo=20000):
        s = z3.SolverFor("QF_NRA"); s.set("timeout", tmo)
        s.add(*[v > 0 for v in self.env.values()], *[self.Z(e) > 0 for e in pos], *[self.Z(e) == 0 for e in eqs])
        return s.check()
    def signs(self, c, pos, eqs):
        key = (str(c), tuple(map(str, pos)), tuple(map(str, eqs)))
        if key not in self.cache:
            out = []
            for name, extra_pos, extra_eq in (("pos", [c], []), ("neg", [-c], []), ("zero", [], [c])):
                r = self.sat(pos + extra_pos, eqs + extra_eq)
                if r != z3.unsat: out.append(name)
            self.cache[key] = out
        return self.cache[key]

def fm_all(rows, vars_, ctx, pos, eqs, stats):
    """Yield the side conditions (pos, eqs) of every branch that is NOT refuted."""
    if not vars_:
        if any(sp.expand(r) == 0 or (sp.expand(r).is_number and sp.expand(r) <= 0) for r in rows):
            stats["refuted_row"] += 1; return
        if ctx.sat(pos, eqs, 60000) == z3.unsat: stats["refuted_side"] += 1; return
        yield pos, eqs, rows; return
    v = vars_[0]
    coefs = [sp.expand(sp.expand(r).coeff(v, 1)) for r in rows]
    for c in coefs:
        if c == 0 or c.is_number: continue
        sg = ctx.signs(c, pos, eqs)
        if len(sg) > 1:
            for s in sg:
                p2, e2 = (pos + [c], eqs) if s == "pos" else (pos + [-c], eqs) if s == "neg" else (pos, eqs + [c])
                yield from fm_all(rows, vars_, ctx, p2, e2, stats)
            return
        if not sg:
            stats["refuted_side"] += 1; return
    lo, hi, keep = [], [], []
    for r, c in zip(rows, coefs):
        rest = sp.expand(r - c * v)
        if c == 0: keep.append(r); continue
        s = ("pos" if c > 0 else "neg") if c.is_number else ctx.signs(c, pos, eqs)[0]
        if s == "zero": keep.append(rest)
        elif s == "pos": lo.append((c, rest))
        else: hi.append((c, rest))
    for (ci, ri), (cj, rj) in itertools.product(lo, hi):
        keep.append(sp.expand(-cj * ri + ci * rj))
    keep = list(dict.fromkeys(k for k in keep))
    yield from fm_all(keep, vars_[1:], ctx, pos, eqs, stats)

def decide(net, pat):
    n = net["n"]; R = C.directed(net); npair = len(R) // 2
    assert all(R[2 * j] == R[2 * j + 1][::-1] for j in range(npair))
    Ys = sp.symbols(f"y0:{n}", positive=True); ctx = Ctx(Ys)
    mono = lambda a: sp.Mul(*[Ys[j] ** C.counts(a, n)[j] for j in range(n)])
    PH = sp.symbols(f"phi0:{npair}"); PS = sp.symbols(f"psi0:{npair}")
    stats = {"refuted_row": 0, "refuted_side": 0, "branches_open": 0}
    survivors = []
    for gs in itertools.product((1, -1, 0), repeat=npair):
        rows = []; pos = []; eqs = []
        sub = {}
        for j in range(npair):
            a, b = R[2 * j]; g = mono(a) - mono(b)
            if gs[j] == 0:
                eqs.append(sp.expand(g)); sub[PS[j]] = PH[j] * mono(b)
            else:
                pos.append(sp.expand(gs[j] * g))
                rows += [gs[j] * (PS[j] - PH[j] * mono(b)), gs[j] * (PS[j] - PH[j] * mono(a))]
        for i, p in enumerate(pat):
            S = [C.counts(R[2 * j][1], n)[i] - C.counts(R[2 * j][0], n)[i] for j in range(npair)]
            Ni = sum(S[j] * (PS[j] - PH[j]) for j in range(npair))
            Ui = sum(S[j] * (PS[j] - Ys[i] * PH[j]) for j in range(npair))
            if p == 0:
                eqs.append(sp.expand(Ys[i] - 1)); rows_eq = [Ni]  # N_i = 0: handled as two inequalities is not exact; use substitution below
                raise NotImplementedError("zero sign pattern entries not needed for the hard cases")
            pos.append(sp.expand(p * (Ys[i] - 1)))
            rows += [sp.expand(p * Ni), sp.expand(p * Ui)]
        rows = [sp.expand(sp.sympify(r).subs(sub)) for r in rows]
        if ctx.sat(pos, eqs) == z3.unsat: stats["refuted_side"] += 1; continue
        vars_ = [v for v in list(PS) + list(PH) if any(sp.expand(r).coeff(v, 1) != 0 for r in rows)]
        before = dict(stats); t0 = time.time()
        for out in fm_all(rows, vars_, ctx, pos, eqs, stats):
            stats["branches_open"] += 1; survivors.append((gs, out))
        print("   g-signs", gs, "rows", len(rows), "->", {k: stats[k] - before[k] for k in stats}, f"{time.time()-t0:.0f}s", flush=True)
    return ("unsat" if not survivors else "OPEN"), stats, survivors

if __name__ == "__main__":
    nets = {str(e["id"]): e for e in json.load(open(sys.argv[1]))}
    i = sys.argv[2]
    pats = list(patterns(nets[i]["n"]))
    if len(sys.argv) > 3 and sys.argv[3] == "all": todo = [p for p in pats if 0 not in p]
    elif len(sys.argv) > 3: todo = [tuple(int(t) for t in sys.argv[3].split(","))]
    else:
        z = json.load(open("catalog/z3_r3_n3.json")); todo = [p for p, v in zip(pats, z[i]["cases"]) if v != "unsat"]
    for pat in todo:
        t = time.time(); v, st, surv = decide(nets[i], pat)
        print(i, pat, v, st, f"{time.time()-t:.0f}s", flush=True)
        for gs, (pos, eqs, rows) in surv[:3]: print("   open branch g-signs", gs, "side", [str(c) for c in pos], [str(c) for c in eqs], "rows", len(rows))
