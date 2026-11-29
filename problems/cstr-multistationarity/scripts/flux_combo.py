"""Combine flux formulations: the open leaves of the formulation for pair q1 (each a region of y
given by side conditions) are decided with the formulation for pair q2 restricted to that region.
Both formulations are exact on any region of y, so a leaf of q1 is closed when every branch of q2
inside it (g_q2 > 0, < 0, = 0, and all their Fourier-Motzkin leaves) is unsat.
Usage: flux_combo.py <id> <q1> <q2> <timeout_s>"""
import json, sys, time
import sympy as sp
import z3
sys.path.insert(0, "scripts")
import yices_case as Y, flux_case as FC
import flux_fm2 as F2
from flux_fm import rows_for, fm, smt

PATS = {'1550': (-1, -1, -1), '323': (-1, 1, -1), '933': (-1, -1, 1), '657': (-1, -1, 1), '1568': (-1, -1, -1)}

def subst_eqs(Ys, r2, pos, eqs):
    pos, eqs = list(pos), list(eqs)
    for e in list(eqs):
        for v in Ys:
            if sp.degree(e, v) == 1:
                sol = sp.solve(e, v)
                if len(sol) == 1:
                    T = lambda c: sp.expand(sp.numer(sp.together(c.subs(v, sol[0]))) * sp.denom(sp.together(c.subs(v, sol[0]))))
                    pos = [T(c) for c in pos + [sp.together(sol[0])]]; r2 = [T(r) for r in r2]
                    eqs = [sp.expand(sp.numer(sp.together(c.subs(v, sol[0])))) for c in eqs if c is not e]
                    break
    return r2, pos, eqs

def leaves_of(net, pat, q, gs, extra_pos, extra_eq):
    Ys, K, phi, psi, rows, side = rows_for(net, pat, q, gs, extra_pos)
    rows = fm(rows, psi)
    for r2, sd in F2.leaves(rows, phi, Ys, (side, list(extra_eq))):
        yield Ys, K, r2, sd

CROSS = {"agree": 0, "z3_unknown": 0, "DISAGREE": 0}
def crosscheck(txt, v):
    if v != "unsat" or "--cross" not in sys.argv: return v
    s = z3.SolverFor("QF_NRA"); s.set("timeout", 60000); s.from_string(txt.replace("(set-logic QF_NRA)", "")); r = str(s.check())
    CROSS["agree" if r == "unsat" else "z3_unknown" if r == "unknown" else "DISAGREE"] += 1
    return v

def run_leaf(Ys, K, r2, sd, tmo):
    r2, pos, eqs = subst_eqs(Ys, r2, sd[0], sd[1])
    txt = smt(Ys, K, r2, pos, (), eqs)
    return crosscheck(txt, Y.yices(txt, tmo))

def g0(net, pat, q, extra_pos, extra_eq, tmo):
    smt0, cons = FC.formula(net, pat, q, 0)
    env = {f"y{i}": z3.Real(f"y{i}") for i in range(net["n"])}
    Z = lambda e: eval(str(e).replace("^", "**"), {}, env)
    s = z3.Solver(); s.add(*cons, *[Z(e) > 0 for e in extra_pos], *[Z(e) == 0 for e in extra_eq])
    import re
    txt = re.sub(r"\(\^ (\S+) (\d+)(?:\.0)?\)", lambda m: "(* " + " ".join([m.group(1)] * int(m.group(2))) + ")", s.to_smt2())
    txt = "(set-logic QF_NRA)\n" + txt
    return crosscheck(txt, Y.yices(txt, tmo))

if __name__ == "__main__":
    nets = {str(e["id"]): e for e in json.load(open("catalog/classification_r3_n3.json"))}
    i, q1, q2, tmo = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
    net = nets[i]
    pat = tuple(int(t) for t in sys.argv[5].split(",")) if len(sys.argv) > 5 and not sys.argv[5].startswith("--") else PATS[i]
    allok = True
    for gs1 in (1, -1, 0):
        if gs1 == 0:
            v = g0(net, pat, q1, [], [], tmo); print(i, f"q1={q1} g=0", v, flush=True); allok &= v == "unsat"; continue
        for lv, (Ys, K, r2, sd) in enumerate(leaves_of(net, pat, q1, gs1, [], [])):
            v = run_leaf(Ys, K, r2, sd, min(tmo, 20))
            if v == "unsat": continue
            # open leaf of q1: region given by sd; decide it with q2
            pos1, eq1 = sd[0], sd[1]
            sub_ok = True
            for gs2 in (1, -1, 0):
                if gs2 == 0:
                    w = g0(net, pat, q2, pos1, eq1, tmo); sub_ok &= w == "unsat"
                    print(i, f"q1={q1} g{gs1} leaf{lv} -> q2={q2} g=0", w, flush=True); continue
                for lv2, (Ys2, K2, r22, sd2) in enumerate(leaves_of(net, pat, q2, gs2, pos1, eq1)):
                    w = run_leaf(Ys2, K2, r22, sd2, tmo); sub_ok &= w == "unsat"
                    print(i, f"q1={q1} g{gs1} leaf{lv} -> q2={q2} g{gs2} leaf{lv2}", w, flush=True)
            allok &= sub_ok
    print(i, pat, "RESULT", "unsat (case impossible)" if allok else "OPEN", "| Z3 cross-check of unsat leaves:", CROSS, flush=True)
