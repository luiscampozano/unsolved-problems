"""Usage: z3_unique2.py <classification.json> <out.json> [timeout_ms]

Cross-check of z3_unique2.py with cvc5 (independent solver, same encoding).

Query: do two distinct positive steady states x != y exist for some positive parameters
(k, u, d)? Symmetries used to shrink the query, each exact:
- scaling each species' concentration (absorbed into k, u, d): take x = (1, ..., 1);
- scaling time (all of k, u, d by one positive factor): take d_0 = 1;
- x != y split lexicographically: y_0 != 1, or y_0 = 1 and y_1 != 1, and so on.
'unsat' for every case means: at most one positive steady state, for all parameters."""
import json, sys, time
import sympy as sp
import cvc5.pythonic as z3
sys.path.insert(0, "scripts")
import classify as C

def to_z3(e, env):
    return eval(str(sp.expand(e)).replace("^", "**"), {}, env)

def query(net, timeout_ms=120000):
    x, k, u, d, f = C.rhs_symbolic(net)
    n = net["n"]
    Y = sp.symbols(f"y0:{n}", positive=True)
    zs = {str(s): z3.Real(str(s)) for s in list(k) + list(u) + list(d) + list(Y)}
    pos = [zs[str(s)] > 0 for s in list(k) + list(u) + list(d) + list(Y)]
    fx = [to_z3(g.subs({x[i]: 1 for i in range(n)}), zs) for g in f]
    fy = [to_z3(g.subs({x[i]: Y[i] for i in range(n)}), zs) for g in f]
    base = pos + [zs["d0"] == 1] + [g == 0 for g in fx + fy]
    ys = [zs[f"y{i}"] for i in range(n)]
    cases = []
    for j in range(n):
        eq = [ys[i] == 1 for i in range(j)]
        cases += [eq + [ys[j] < 1], eq + [ys[j] > 1]]
    verdicts = []
    for case in cases:
        s = z3.SolverFor("QF_NRA"); s.set("tlimit-per", timeout_ms)
        s.add(*base, *case)
        r = s.check()
        verdicts.append(str(r))
        if r == z3.sat:
            m = s.model()
            return "multistationary", verdicts, {str(v): str(m[v]) for v in m}
    return ("unique" if all(v == "unsat" for v in verdicts) else "unknown"), verdicts, None

if __name__ == "__main__":
    src, dst = sys.argv[1], sys.argv[2]
    tmo = int(sys.argv[3]) if len(sys.argv) > 3 else 120000
    nets = {str(e["id"]): e for e in json.load(open(src))}
    todo = [i for i, e in nets.items() if e["status"] == "undecided"]
    out = {}
    for i in todo:
        t = time.time(); v, ver, model = query(nets[i], tmo); out[i] = {"z3": v, "cases": ver, "model": model}
        print(i, v, ver, f"{time.time()-t:.1f}s", flush=True)
        json.dump(out, open(dst, "w"), indent=1)
    from collections import Counter
    print("final", Counter(v["z3"] for v in out.values()))
