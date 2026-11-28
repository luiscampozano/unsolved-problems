"""Split the undecided sign cases of z3_unique3 into smaller boxes and decide each.
For a hard case (pattern p), each y_i with p_i != 0 is split at 1/2 (if y_i < 1) or 2 (if y_i > 1),
and each k_r (r >= 1) at 1. A case is unsat iff all its boxes are unsat (the boxes cover it).
Usage: z3_split.py <id> ...  (reads catalog/z3_r3_n3.json; writes catalog/z3_split.json)"""
import itertools, json, sys, time
import sympy as sp
import z3
sys.path.insert(0, "scripts")
import classify as C

def build(net):
    n = net["n"]; R = C.directed(net)
    Y = sp.symbols(f"y0:{n}", positive=True); K = sp.symbols(f"k0:{len(R)}", positive=True)
    env = {str(s): z3.Real(str(s)) for s in list(Y) + list(K)}
    Z = lambda e: eval(str(sp.expand(e)).replace("^", "**"), {}, env)
    N, Sk = [], []
    for i in range(n):
        Ni = 0; Si = 0
        for r, (a, b) in enumerate(R):
            ca, cb = C.counts(a, n), C.counts(b, n); s = cb[i] - ca[i]
            if s:
                Ni += s * K[r] * (sp.Mul(*[Y[j] ** ca[j] for j in range(n)]) - 1); Si += s * K[r]
        N.append(Ni); Sk.append(Si)
    base = [env[str(s)] > 0 for s in list(Y) + list(K)] + [env["k0"] == 1]
    def case(pat):
        cons = []
        for i, p in enumerate(pat):
            yi = env[f"y{i}"]
            if p == 0: cons += [yi == 1, Z(N[i]) == 0]
            else:
                cons += [yi < 1] if p < 0 else [yi > 1]
                cons += [Z(N[i] * (Y[i] - 1)) > 0, Z((N[i] - Sk[i] * (Y[i] - 1)) * (Y[i] - 1)) > 0]
        return cons
    return env, base, case, len(R)

def patterns(n):
    for pat in itertools.product((-1, 0, 1), repeat=n):
        if all(p == 0 for p in pat): continue
        if next(p for p in pat if p != 0) > 0: continue
        yield pat

def decide_split(net, pat, ms):
    env, base, case, r = build(net)
    n = net["n"]
    ysplit = []
    for i, p in enumerate(pat):
        y = env[f"y{i}"]
        if p < 0: ysplit.append([[y <= z3.RealVal("1/2")], [y >= z3.RealVal("1/2")]])
        elif p > 0: ysplit.append([[y <= 2], [y >= 2]])
    ksplit = [[[env[f"k{j}"] <= 1], [env[f"k{j}"] >= 1]] for j in range(1, r)]
    verdicts = []
    for box in itertools.product(*(ysplit + ksplit)):
        extra = [c for part in box for c in part]
        s = z3.SolverFor("QF_NRA"); s.set("timeout", ms); s.add(*base, *case(pat), *extra)
        v = s.check(); verdicts.append(str(v))
        if v == z3.sat:
            m = s.model(); return "sat", verdicts, {str(x): str(m[x]) for x in m}
    return ("unsat" if all(v == "unsat" for v in verdicts) else "unknown"), verdicts, None

if __name__ == "__main__":
    nets = {str(e["id"]): e for e in json.load(open("catalog/classification_r3_n3.json"))}
    d = json.load(open("catalog/z3_r3_n3.json"))
    try: out = json.load(open("catalog/z3_split.json"))
    except FileNotFoundError: out = {}
    ms = int(sys.argv[1])
    for i in sys.argv[2:]:
        net = nets[i]; pats = list(patterns(3)); res = {}
        for pat, v in zip(pats, d[i]["cases"]):
            if v == "unsat": continue
            t = time.time(); r, ver, m = decide_split(net, pat, ms)
            res[str(pat)] = {"result": r, "boxes": ver, "model": m}
            print(i, pat, r, f"{ver.count('unsat')}/{len(ver)} boxes unsat", f"{time.time()-t:.0f}s", flush=True)
        out[i] = res; json.dump(out, open("catalog/z3_split.json", "w"), indent=1)
