"""Continue Fourier-Motzkin on a leaf of flux_fm2.py: eliminate the rate constants k one by one
(positivity rows k > 0 included), splitting on the sign of y-polynomial coefficients when it is
not determined by the side conditions (decided by Z3). The normalised constant (= 1) is kept.
At the end every leaf is a system in y only (3 variables), decided by Yices.
Usage: flux_fm3.py <id> <leaf> <timeout_s>"""
import json, sys, time, itertools
import sympy as sp
sys.path.insert(0, "scripts")
import yices_case as Y
import flux_fm2 as F2
from flux_fm import rows_for, fm, smt

def elim(rows, v, Ys, side, depth=0):
    coefs = [sp.expand(sp.expand(r).coeff(v, 1)) for r in rows]
    for idx, c in enumerate(coefs):
        if c == 0 or c.is_number: continue
        poss = F2.zsign(c, side, Ys)
        if len(poss) == 1:
            if poss[0] == "zero":
                rows = [sp.expand(r - c * v) if j == idx else r for j, r in enumerate(rows)]; coefs[idx] = 0
            continue
        for sgn in poss:
            s2 = (side[0] + [c], side[1]) if sgn == "pos" else (side[0] + [-c], side[1]) if sgn == "neg" else (side[0], side[1] + [c])
            yield from elim(rows, v, Ys, s2, depth + 1)
        return
    keep, lo, hi = [], [], []
    for r, c in zip(rows, coefs):
        if c == 0: keep.append(r); continue
        poss = ["pos"] if c.is_number and c > 0 else ["neg"] if c.is_number and c < 0 else F2.zsign(c, side, Ys)
        (lo if poss == ["pos"] else hi).append((c, sp.expand(r - c * v)))
    for (ci, ri), (cj, rj) in itertools.product(lo, hi):
        keep.append(sp.expand(-cj * ri + ci * rj))
    # drop duplicate rows and rows that are positive multiples of others is skipped (exactness kept)
    yield list(dict.fromkeys(keep)), side

if __name__ == "__main__":
    nets = {str(e["id"]): e for e in json.load(open("catalog/classification_r3_n3.json"))}
    pats = {'1550': (-1, -1, -1), '323': (-1, 1, -1), '933': (-1, -1, 1), '657': (-1, -1, 1)}
    i, want, tmo = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
    Ys, K, phi, psi, rows, side = rows_for(nets[i], pats[i], 2, -1)
    rows = fm(rows, psi)
    for lv, (r2, sd) in enumerate(F2.leaves(rows, phi, Ys, (side, []))):
        if lv != want: continue
        ks = list(K.values()); norm = ks[0]
        r2 = [sp.expand(r.subs(norm, 1)) for r in r2] + [k for k in ks[1:]]
        work = [(r2, sd)]
        for v in ks[1:]:
            nxt = []
            for rr, ss in work:
                for out in elim(rr, v, Ys, ss): nxt.append(out)
            work = nxt
            print(i, lv, "eliminated", v, "->", len(work), "branches, rows", [len(w[0]) for w in work], flush=True)
        res = []
        for rr, ss in work:
            t = time.time()
            v = Y.yices(smt(Ys, {}, rr, ss[0], (), ss[1]) if False else smt(Ys, {sp.Symbol('kdummy'): sp.Symbol('kdummy')}, rr, ss[0], (), ss[1]), tmo)
            res.append(v); print(i, lv, "branch", v, f"{time.time()-t:.1f}s", flush=True)
        print(i, lv, "RESULT", "unsat" if all(r == "unsat" for r in res) else res)
