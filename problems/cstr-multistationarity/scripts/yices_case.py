"""Export one sign case of the auxiliary-variable encoding (z3_aux.py) to SMT-LIB and decide it
with Yices (MCSAT, a complete procedure for nonlinear real arithmetic, independent of Z3).
Usage: yices_case.py <classification.json> <id> <timeout_s> [all]   (default: only the cases
Z3 left undecided, from catalog/z3_r3_n3.json)."""
import json, subprocess, sys, tempfile, time
import sympy as sp
import z3
sys.path.insert(0, "scripts")
import classify as C
from z3_split import patterns

def formula(net, pat, aux=True, ybox=None):
    n = net["n"]; R = C.directed(net)
    Y = sp.symbols(f"y0:{n}", positive=True); K = sp.symbols(f"k0:{len(R)}", positive=True)
    env = {str(s): z3.Real(str(s)) for s in list(Y) + list(K)}
    Z = lambda e: eval(str(sp.expand(e)).replace("^", "**"), {}, env)
    S = sp.Matrix([[C.counts(b, n)[i] - C.counts(a, n)[i] for a, b in R] for i in range(n)])
    cons = [env[str(s)] > 0 for s in list(Y) + list(K)] + [env["k0"] == 1]
    if ybox:
        for i, (a, b) in enumerate(ybox):
            if a is not None: cons.append(env[f"y{i}"] >= z3.RealVal(str(a)))
            if b is not None: cons.append(env[f"y{i}"] <= z3.RealVal(str(b)))
    Nexp = [sum(S[i, r] * K[r] * (sp.Mul(*[Y[j] ** C.counts(R[r][0], n)[j] for j in range(n)]) - 1) for r in range(len(R))) for i in range(n)]
    Sexp = [sum(S[i, r] * K[r] for r in range(len(R))) for i in range(n)]
    if aux:
        nv = [z3.Real(f"n{i}") for i in range(n)]; sv = [z3.Real(f"s{i}") for i in range(n)]
        for i in range(n): cons += [nv[i] == Z(Nexp[i]), sv[i] == Z(Sexp[i])]
    else:
        nv = [Z(Nexp[i]) for i in range(n)]; sv = [Z(Sexp[i]) for i in range(n)]
    for w in (S.T.nullspace() if aux else []):
        w = w * sp.lcm([t.q for t in w])
        cons += [sum(int(w[i]) * nv[i] for i in range(n)) == 0, sum(int(w[i]) * sv[i] for i in range(n)) == 0]
    for i, p in enumerate(pat):
        yi = env[f"y{i}"]
        if p == 0: cons += [yi == 1, nv[i] == 0]
        elif p < 0: cons += [yi < 1, nv[i] < 0, nv[i] - sv[i] * (yi - 1) < 0]
        else: cons += [yi > 1, nv[i] > 0, nv[i] - sv[i] * (yi - 1) > 0]
    s = z3.Solver(); s.add(*cons)
    import re
    txt = s.to_smt2()
    txt = re.sub(r"\(\^ (\S+) (\d+)(?:\.0)?\)", lambda m: "(* " + " ".join([m.group(1)] * int(m.group(2))) + ")", txt)
    return "(set-logic QF_NRA)\n" + txt

def yices(smt, timeout):
    with tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False) as fh:
        fh.write(smt); path = fh.name
    try:
        r = subprocess.run(["yices-smt2", path], capture_output=True, text=True, timeout=timeout)
        return r.stdout.strip().split("\n")[0] if r.stdout.strip() else "error: " + r.stderr.strip()[:200]
    except subprocess.TimeoutExpired:
        return "timeout"

if __name__ == "__main__":
    nets = {str(e["id"]): e for e in json.load(open(sys.argv[1]))}
    i, tmo = sys.argv[2], float(sys.argv[3])
    pats = list(patterns(nets[i]["n"]))
    if len(sys.argv) > 4 and sys.argv[4] == "all": todo = pats
    else:
        z = json.load(open("catalog/z3_r3_n3.json"))
        todo = [p for p, v in zip(pats, z[i]["cases"]) if v != "unsat"]
    aux = "noaux" not in sys.argv
    for pat in todo:
        t = time.time(); v = yices(formula(nets[i], pat, aux), tmo)
        print(i, pat, v, f"{time.time()-t:.1f}s", flush=True)
