"""Flux encoding with both free fluxes eliminated exactly by Fourier-Motzkin.
After eliminating psi (flux_fm.py), the coefficient of phi in each row is a polynomial in y. Its
sign is decided from the side conditions (sign pattern, sign of g) with Z3; when it is not
determined, the case is split on that sign (>0, <0, =0), which covers it. Then phi is eliminated
like psi. What remains is: exists y with the side conditions and k > 0 with rows(y, k) > 0, rows
linear in k. Each leaf is decided by Yices. Usage: flux_fm2.py <id> <q> <timeout_s> [all]"""
import json, sys, time, itertools
import sympy as sp
import z3
sys.path.insert(0, "scripts")
import yices_case as Y
from z3_split import patterns
from flux_fm import rows_for, fm, smt

def zsign(expr, side, Ys):
    env = {str(s): z3.Real(str(s)) for s in Ys}
    Z = lambda e: eval(str(e).replace("^", "**"), {}, env)
    base = [env[str(s)] > 0 for s in Ys] + [Z(e) > 0 for e in side[0]] + [Z(e) == 0 for e in side[1]]
    res = {}
    for name, c in (("pos", Z(expr) > 0), ("neg", Z(expr) < 0), ("zero", Z(expr) == 0)):
        s = z3.SolverFor("QF_NRA"); s.set("timeout", 10000); s.add(*base, c); res[name] = s.check()
    poss = [k for k, v in res.items() if v != z3.unsat]
    return poss

def leaves(rows, phi, Ys, side):
    """Yield (rows_without_phi, side) for every consistent sign assignment of the phi-coefficients."""
    coefs = [sp.expand(sp.expand(r).coeff(phi, 1)) for r in rows]
    for idx, c in enumerate(coefs):
        if c == 0 or c.is_number: continue
        poss = zsign(c, side, Ys)
        if len(poss) == 1:
            sgn = poss[0]
            if sgn == "zero": rows = [sp.expand(r - c * phi) if j == idx else r for j, r in enumerate(rows)]; coefs[idx] = 0
            continue
        for sgn in poss:
            if sgn == "pos": s2 = (side[0] + [c], side[1])
            elif sgn == "neg": s2 = (side[0] + [-c], side[1])
            else: s2 = (side[0], side[1] + [c])
            yield from leaves(rows, phi, Ys, s2)
        return
    # all phi coefficients have known sign (or are numbers); substitute signs as symbolic constants
    keep, lo, hi = [], [], []
    for r, c in zip(rows, coefs):
        rest = sp.expand(r - c * phi)
        if c == 0: keep.append(r); continue
        poss = ["pos"] if c.is_number and c > 0 else ["neg"] if c.is_number and c < 0 else zsign(c, side, Ys)
        (lo if poss == ["pos"] else hi).append((c, rest))
    for (ci, ri), (cj, rj) in itertools.product(lo, hi):
        keep.append(sp.expand(-cj * ri + ci * rj))
    yield keep, side

if __name__ == "__main__":
    nets = {str(e["id"]): e for e in json.load(open("catalog/classification_r3_n3.json"))}
    i, q, tmo = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
    pats = list(patterns(3))
    if "all" in sys.argv: todo = pats
    else:
        z = json.load(open("catalog/z3_r3_n3.json")); todo = [p for p, v in zip(pats, z[i]["cases"]) if v != "unsat"]
    for pat in todo:
        for gs in (1, -1):
            Ys, K, phi, psi, rows, side = rows_for(nets[i], pat, q, gs)
            rows = fm(rows, psi)
            for lv, (r2, sd) in enumerate(leaves(rows, phi, Ys, (side, []))):
                pos_side, eqs = list(sd[0]), list(sd[1])
                # substitute equalities that are linear in some y (exact; the dropped variable is
                # recovered from the equation, and its positivity is kept as a side condition)
                for e in list(eqs):
                    for v in Ys:
                        if sp.degree(e, v) == 1:
                            sol = sp.solve(e, v)
                            if len(sol) == 1:
                                pos_side.append(sp.together(sol[0]))
                                r2 = [sp.expand(sp.numer(sp.together(r.subs(v, sol[0]))) * sp.denom(sp.together(r.subs(v, sol[0])))) for r in r2]
                                pos_side = [sp.expand(sp.numer(sp.together(c.subs(v, sol[0]))) * sp.denom(sp.together(c.subs(v, sol[0])))) for c in pos_side]
                                eqs = [sp.expand(sp.numer(sp.together(c.subs(v, sol[0])))) for c in eqs if c is not e]
                                break
                txt = smt(Ys, K, r2, pos_side, (), eqs)
                t = time.time(); v = Y.yices(txt, tmo)
                print(i, pat, f"g{'>' if gs > 0 else '<'}0 leaf {lv}", "eq-sides" if sd[1] else "", v, f"{time.time()-t:.1f}s", len(r2), "rows", flush=True)
