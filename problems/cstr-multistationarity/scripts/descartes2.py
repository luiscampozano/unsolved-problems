"""Uniqueness for the undecided two-species three-reaction networks by elimination + Descartes.

Steady states solve f1(x0, x1) = f2(x0, x1) = 0 (polynomials, degree <= 2 in each variable).
Any common positive solution has x0 among the positive roots of R0 = Res_{x1}(f1, f2) and x1
among the positive roots of R1 = Res_{x0}(f1, f2). If, as polynomials in one variable whose
coefficients are polynomials in the (positive) parameters, every coefficient has all its
monomials of one sign and the sign sequence changes exactly once, then by Descartes' rule each
resultant has exactly one positive root for every choice of parameters. So x0 and x1 are both
determined: at most one positive steady state (and at least one exists for fully open networks
by a standard degree argument; the witness-free statement proved here is 'at most one')."""
import json, sys
import sympy as sp
sys.path.insert(0, "scripts")
import classify as C

def coeff_sign(c):
    c = sp.expand(c)
    if c == 0: return 0
    signs = {t.as_coeff_Mul()[0] > 0 for t in sp.Add.make_args(c)}
    return (1 if True in signs else -1) if len(signs) == 1 else None

def one_positive_root(R, v):
    """Largest number of sign changes over every possible sign of the coefficients whose sign
    is not fixed by the parameters (each such coefficient may be +, - or 0). Descartes: the
    number of positive roots is at most this. Returns None if no coefficient has a fixed
    nonzero sign (then R could vanish identically for some parameters)."""
    import itertools
    signs = [coeff_sign(c) for c in sp.Poly(R, v).all_coeffs()]
    if not any(s in (1, -1) for s in signs): return None
    unknown = [i for i, s in enumerate(signs) if s is None]
    worst = 0
    for choice in itertools.product((1, -1, 0), repeat=len(unknown)):
        seq = list(signs)
        for i, c in zip(unknown, choice): seq[i] = c
        seq = [t for t in seq if t]
        worst = max(worst, sum(1 for a, b in zip(seq, seq[1:]) if a != b))
    return worst

def check(net):
    x, k, u, d, f = C.rhs_symbolic(net)
    f1, f2 = [sp.expand(g) for g in f]
    out = {}
    for elim, keep in ((x[1], x[0]), (x[0], x[1])):
        R = sp.expand(sp.resultant(f1, f2, elim))
        if R == 0: return {"ok": False, "why": "zero resultant"}
        # factor; positive roots of R are positive roots of some factor
        total = 0
        for fac, mult in sp.factor_list(R)[1]:
            if not fac.has(keep):
                if coeff_sign(fac) in (1, -1): continue
                total = None; break
            w = one_positive_root(fac, keep)
            if w is None: total = None; break
            total += w
        if total is None:
            total = one_positive_root(R, keep)
        out[str(keep)] = total
    good = lambda v: v is not None and v <= 1
    ok = all(good(v) for v in out.values())
    how = "both resultants" if ok else None
    if not ok:
        # one coordinate fixed by its resultant; the other is then a positive root of f1 or f2
        # in one variable (the fixed coordinate is a positive parameter)
        for fixed, other in ((x[0], x[1]), (x[1], x[0])):
            if good(out[str(fixed)]):
                combos = [(f1, "f1"), (f2, "f2")] + [(sp.expand(f1 + l * f2), f"f1+({l})f2") for l in (1, -1, 2, -2, sp.Rational(1, 2), sp.Rational(-1, 2))]
                for g, name in combos:
                    if good(one_positive_root(g, other)):
                        ok, how = True, f"Res fixes {fixed}; {name} fixes {other}"
                        break
            if ok: break
    return {"ok": ok, "sign_changes": out, "how": how}

if __name__ == "__main__":
    nets = [e for e in json.load(open("catalog/classification_r3_n2.json")) if e["status"] == "undecided"]
    res = {}; ok = 0
    for e in nets:
        r = check(e); res[e["id"]] = r; ok += r["ok"]
        print(e["id"], e["reactions"], r, flush=True)
    json.dump(res, open("catalog/descartes_r3_n2.json", "w"), indent=1)
    print("unique by elimination + Descartes:", ok, "of", len(nets))
