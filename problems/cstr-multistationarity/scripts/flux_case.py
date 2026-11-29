"""Flux encoding of one sign case, regular near the equilibrium curve of a dominant reversible pair.

Pair (reactions q: a -> b and q+1: b -> a). With x = (1,...,1) and second state y, replace k_q, k_{q+1}
by the pair's net fluxes phi = J(x) = k_q - k_{q+1} and psi = J(y) = k_q y^a - k_{q+1} y^b.
With g = y^a - y^b:  k_q = (psi - phi y^b)/g,  k_{q+1} = (psi - phi y^a)/g  (g != 0), so
  g > 0: psi - phi y^b > 0 and psi - phi y^a > 0;   g < 0: both < 0;
  g = 0: psi = phi y^b (then any k_q, k_{q+1} > 0 with k_q - k_{q+1} = phi exist).
The pair contributes S_iq (psi - phi) to N_i and S_iq (psi - y_i phi) to U_i (see z3_unique3.py for
N_i, U_i). Everything is polynomial; the three g-cases cover the original case exactly.
Usage: flux_case.py <classification.json> <id> <pair_index q> <timeout_s> [all]"""
import json, re, sys, time
import sympy as sp
import z3
sys.path.insert(0, "scripts")
import classify as C
import yices_case as Y
from z3_split import patterns

def formula(net, pat, q, gsign):
    n = net["n"]; R = C.directed(net)
    Ys = sp.symbols(f"y0:{n}", positive=True)
    others = [r for r in range(len(R)) if r not in (q, q + 1)]
    K = {r: sp.Symbol(f"k{r}", positive=True) for r in others}
    phi, psi = sp.symbols("phi psi")
    env = {str(s): z3.Real(str(s)) for s in list(Ys) + list(K.values()) + [phi, psi]}
    Z = lambda e: eval(str(sp.expand(e)).replace("^", "**"), {}, env)
    mono = lambda a: sp.Mul(*[Ys[j] ** C.counts(a, n)[j] for j in range(n)])
    a, b = R[q]
    g = mono(a) - mono(b)
    cons = [env[str(s)] > 0 for s in list(Ys) + list(K.values())]
    cons.append(env[f"k{others[0]}"] == 1)
    for i, p in enumerate(pat):
        S = [C.counts(bb, n)[i] - C.counts(aa, n)[i] for aa, bb in R]
        Ni = sum(S[r] * K[r] * (mono(R[r][0]) - 1) for r in others) + S[q] * (psi - phi)
        Ui = sum(S[r] * K[r] * (mono(R[r][0]) - Ys[i]) for r in others) + S[q] * (psi - Ys[i] * phi)
        yi = env[f"y{i}"]
        if p == 0: cons += [yi == 1, Z(Ni) == 0]
        elif p < 0: cons += [yi < 1, Z(Ni) < 0, Z(Ui) < 0]
        else: cons += [yi > 1, Z(Ni) > 0, Z(Ui) > 0]
    if gsign > 0: cons += [Z(g) > 0, Z(psi - phi * mono(b)) > 0, Z(psi - phi * mono(a)) > 0]
    elif gsign < 0: cons += [Z(g) < 0, Z(psi - phi * mono(b)) < 0, Z(psi - phi * mono(a)) < 0]
    else: cons += [Z(g) == 0, Z(psi - phi * mono(b)) == 0]
    s = z3.Solver(); s.add(*cons)
    txt = s.to_smt2()
    txt = re.sub(r"\(\^ (\S+) (\d+)(?:\.0)?\)", lambda m: "(* " + " ".join([m.group(1)] * int(m.group(2))) + ")", txt)
    return "(set-logic QF_NRA)\n" + txt, cons

if __name__ == "__main__":
    nets = {str(e["id"]): e for e in json.load(open(sys.argv[1]))}
    i, q, tmo = sys.argv[2], int(sys.argv[3]), float(sys.argv[4])
    pats = list(patterns(nets[i]["n"]))
    if len(sys.argv) > 5 and sys.argv[5] == "all": todo = pats
    else:
        z = json.load(open("catalog/z3_r3_n3.json")); todo = [p for p, v in zip(pats, z[i]["cases"]) if v != "unsat"]
    for pat in todo:
        res = []
        for gs in (1, -1, 0):
            smt, _ = formula(nets[i], pat, q, gs)
            t = time.time(); v = Y.yices(smt, tmo); res.append(f"g{'>' if gs > 0 else '<' if gs < 0 else '='}0:{v}({time.time()-t:.1f}s)")
        print(i, pat, " ".join(res), flush=True)
