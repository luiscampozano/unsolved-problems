"""Decide one hard sign case by recursive box splitting (aux-variable encoding of z3_aux).
Boxes are products of intervals for y (and k_1..). A box is split in its widest log-interval when
Z3 returns unknown, up to a depth limit. The case is unsat iff every leaf box is unsat.
Usage: z3_boxes.py <classification.json> <id> <ms_per_box> <max_depth>"""
import json, math, sys, time
import sympy as sp
import z3
sys.path.insert(0, "scripts")
import classify as C
from z3_split import patterns
from fractions import Fraction as F

def setup(net):
    n = net["n"]; R = C.directed(net)
    Y = sp.symbols(f"y0:{n}", positive=True); K = sp.symbols(f"k0:{len(R)}", positive=True)
    env = {str(s): z3.Real(str(s)) for s in list(Y) + list(K)}
    Z = lambda e: eval(str(sp.expand(e)).replace("^", "**"), {}, env)
    S = sp.Matrix([[C.counts(b, n)[i] - C.counts(a, n)[i] for a, b in R] for i in range(n)])
    nv = [z3.Real(f"n{i}") for i in range(n)]; sv = [z3.Real(f"s{i}") for i in range(n)]
    base = [env[str(s)] > 0 for s in list(Y) + list(K)] + [env["k0"] == 1]
    for i in range(n):
        Ni = sum(S[i, r] * K[r] * (sp.Mul(*[Y[j] ** C.counts(R[r][0], n)[j] for j in range(n)]) - 1) for r in range(len(R)))
        Si = sum(S[i, r] * K[r] for r in range(len(R)))
        base += [nv[i] == Z(Ni), sv[i] == Z(Si)]
    for w in S.T.nullspace():
        w = w * sp.lcm([t.q for t in w])
        base += [sum(int(w[i]) * nv[i] for i in range(n)) == 0, sum(int(w[i]) * sv[i] for i in range(n)) == 0]
    return env, base, nv, sv, len(R)

def case_cons(env, nv, sv, pat):
    cons = []
    for i, p in enumerate(pat):
        yi = env[f"y{i}"]
        if p == 0: cons += [yi == 1, nv[i] == 0]
        elif p < 0: cons += [yi < 1, nv[i] < 0, nv[i] - sv[i] * (yi - 1) < 0]
        else: cons += [yi > 1, nv[i] > 0, nv[i] - sv[i] * (yi - 1) > 0]
    return cons

INF = None
def run(net, pat, ms, maxd):
    env, base, nv, sv, r = setup(net)
    cc = case_cons(env, nv, sv, pat)
    # variables to split: y_i with p_i != 0 (interval in (0,1) or (1,inf)), and k_1..k_{r-1} in (0,inf)
    names = [f"y{i}" for i, p in enumerate(pat) if p != 0] + [f"k{j}" for j in range(1, r)]
    init = {f"y{i}": ((F(0), F(1)) if p < 0 else (F(1), INF)) for i, p in enumerate(pat) if p != 0}
    init.update({f"k{j}": (F(0), INF) for j in range(1, r)})
    stack = [(init, 0)]; leaves = {"unsat": 0, "unknown": 0}; t0 = time.time()
    def split(lo, hi):
        if hi is INF: return (lo * 2 if lo > 0 else F(1))
        if lo == 0: return hi / 2
        return F(math.sqrt(float(lo * hi))).limit_denominator(1000)
    def width(lo, hi):
        if hi is INF or lo == 0: return float("inf")
        return math.log(float(hi / lo))
    while stack:
        box, depth = stack.pop()
        extra = []
        for v, (lo, hi) in box.items():
            if lo > 0: extra.append(env[v] >= z3.RealVal(str(lo)))
            if hi is not INF: extra.append(env[v] <= z3.RealVal(str(hi)))
        s = z3.SolverFor("QF_NRA"); s.set("timeout", ms); s.add(*base, *cc, *extra)
        v = s.check()
        if v == z3.sat:
            m = s.model(); return "sat", {str(x): str(m[x]) for x in m}, leaves
        if v == z3.unsat: leaves["unsat"] += 1; continue
        if depth >= maxd: leaves["unknown"] += 1; continue
        var = max(box, key=lambda k: width(*box[k]))
        lo, hi = box[var]; mid = split(lo, hi)
        for part in ((lo, mid), (mid, hi)):
            b2 = dict(box); b2[var] = part; stack.append((b2, depth + 1))
    return ("unsat" if leaves["unknown"] == 0 else "unknown"), None, leaves

if __name__ == "__main__":
    nets = {str(e["id"]): e for e in json.load(open(sys.argv[1]))}
    i, ms, maxd = sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    z = json.load(open("catalog/z3_r3_n3.json"))
    hard = [p for p, v in zip(patterns(3), z[i]["cases"]) if v != "unsat"]
    for pat in hard:
        t = time.time(); res, m, leaves = run(nets[i], pat, ms, maxd)
        print(i, pat, res, leaves, f"{time.time()-t:.0f}s", flush=True)
