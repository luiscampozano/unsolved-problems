"""z3_unique3 encoding with auxiliary variables n_i = N_i and s_i = (S k)_i, plus the redundant
linear identities sum_i w_i n_i = 0 and sum_i w_i s_i = 0 for every w in the left kernel of the
(non-flow) stoichiometric matrix. The identities hold identically, so the answer is unchanged; they
let the solver reason linearly. Usage: z3_aux.py <classification.json> <ms> <id>..."""
import itertools, json, sys, time
import sympy as sp
import cvc5.pythonic as z3
sys.path.insert(0, "scripts")
import classify as C
from z3_split import patterns

def query(net, ms):
    n = net["n"]; R = C.directed(net)
    Y = sp.symbols(f"y0:{n}", positive=True); K = sp.symbols(f"k0:{len(R)}", positive=True)
    env = {str(s): z3.Real(str(s)) for s in list(Y) + list(K)}
    Z = lambda e: eval(str(sp.expand(e)).replace("^", "**"), {}, env)
    S = sp.Matrix([[C.counts(b, n)[i] - C.counts(a, n)[i] for a, b in R] for i in range(n)])
    nv = [z3.Real(f"n{i}") for i in range(n)]; sv = [z3.Real(f"s{i}") for i in range(n)]
    defs = []
    for i in range(n):
        Ni = sum(S[i, r] * K[r] * (sp.Mul(*[Y[j] ** C.counts(R[r][0], n)[j] for j in range(n)]) - 1) for r in range(len(R)))
        Si = sum(S[i, r] * K[r] for r in range(len(R)))
        defs += [nv[i] == Z(Ni), sv[i] == Z(Si)]
    lem = []
    for w in S.T.nullspace():
        w = w * sp.lcm([t.q for t in w])
        lem += [sum(int(w[i]) * nv[i] for i in range(n)) == 0, sum(int(w[i]) * sv[i] for i in range(n)) == 0]
    base = [env[str(s)] > 0 for s in list(Y) + list(K)] + [env["k0"] == 1] + defs + lem
    verdicts = []
    for pat in patterns(n):
        cons = []
        for i, p in enumerate(pat):
            yi = env[f"y{i}"]
            if p == 0: cons += [yi == 1, nv[i] == 0]
            else:
                cons += [yi < 1, nv[i] < 0, nv[i] - sv[i] * (yi - 1) < 0] if p < 0 else [yi > 1, nv[i] > 0, nv[i] - sv[i] * (yi - 1) > 0]
        s = z3.SolverFor("QF_NRA"); s.set("tlimit-per", ms); s.add(*base, *cons)
        v = s.check(); verdicts.append(str(v))
        if v == z3.sat:
            m = s.model(); return "multistationary", verdicts, {str(x): str(m[x]) for x in m}
    return ("unique" if all(v == "unsat" for v in verdicts) else "unknown"), verdicts, None

if __name__ == "__main__":
    nets = {str(e["id"]): e for e in json.load(open(sys.argv[1]))}
    for i in sys.argv[3:]:
        t = time.time(); v, ver, m = query(nets[i], int(sys.argv[2]))
        print(i, v, ver.count("unsat"), "/", len(ver), f"{time.time()-t:.0f}s", flush=True)
