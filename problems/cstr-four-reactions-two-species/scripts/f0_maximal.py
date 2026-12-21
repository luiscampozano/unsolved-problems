"""F0 (exploratory): atoms with directed reactions on two species, all sizes.
Every sub-CFSTR of the 26 directed non-flow reactions either contains a known atom (the 16 two-species atoms of
catalog/atoms_complete.json of the previous paper) or lies in a maximal atom-free set. For each maximal atom-free set Z3
decides, with k >= 0 (zero allowed, so all subsets are covered at once) and without the normalization k_0 = 1, whether
two positive steady states exist. unsat for all = the 16 atoms are the complete list.
A sat answer is a possible new atom (printed). Output: catalog/f0_maximal.json"""
import itertools, json, sys, time
from multiprocessing import Pool
import sympy as sp, z3
sys.path.insert(0, "scripts")
import classify as C
from z3_split import patterns
from enumerate import complexes, is_flow, relabel

NAME = {(): "0", (0,): "A", (1,): "B", (0, 0): "2A", (0, 1): "A+B", (1, 1): "2B"}
VAL = {"0": (), "A": (0,), "B": (1,), "2A": (0, 0), "A + B": (0, 1), "2B": (1, 1), "B + A": (0, 1)}
DR = [p for p in itertools.permutations(complexes(2), 2) if not is_flow(*p)]
show = lambda s: " ; ".join(f"{NAME[a]} → {NAME[b]}" for a, b in s)
SW = lambda r: tuple(tuple(sorted(1 - i for i in y)) for y in r)

def z3nonneg(R, ms=60000):
    """two steady states with k >= 0?  returns list of verdicts and a model"""
    y = z3.Reals("y0 y1"); k = z3.Reals(" ".join(f"k{i}" for i in range(len(R)))) if len(R) > 1 else [z3.Real("k0")]
    mono = lambda a: y[0] ** a.count(0) * y[1] ** a.count(1) if a else z3.RealVal(1)
    N = []; Sk = []
    for i in range(2):
        t = [(b.count(i) - a.count(i), k[r], mono(a)) for r, (a, b) in enumerate(R) if b.count(i) != a.count(i)]
        N.append(sum((s * kk * (m - 1) for s, kk, m in t), z3.RealVal(0))); Sk.append(sum((s * kk for s, kk, m in t), z3.RealVal(0)))
    out = []
    for pat in patterns(2):
        s = z3.SolverFor("QF_NRA"); s.set("timeout", ms); s.add(*[v > 0 for v in y], *[v >= 0 for v in k])
        for i, p in enumerate(pat):
            if p == 0: s.add(y[i] == 1, N[i] == 0)
            else: s.add(p * (y[i] - 1) > 0, p * N[i] > 0, p * (N[i] - Sk[i] * (y[i] - 1)) > 0)
        v = s.check(); out.append(str(v))
        if v == z3.sat: m = s.model(); return out, {str(x): str(m[x]) for x in m}
    return out, None

def job(R): t = time.time(); v, m = z3nonneg(R); return R, v, m, round(time.time() - t, 2)

if __name__ == "__main__":
    atoms = []
    for a in json.load(open("../cstr-multistationarity/catalog/atoms_complete.json"))["atoms"]:
        rs = [tuple(VAL.get(c.strip()) if c.strip() in VAL else None for c in r.split("→")) for r in a.split(";")]
        if all(None not in r for r in rs): atoms.append(tuple(rs))
    print("two-species atoms", len(atoms))
    for a in atoms: print("  ", show(a))
    edges = {frozenset(a) for a in atoms} | {frozenset(map(SW, a)) for a in atoms}
    hit = {frozenset()}                      # minimal hitting sets (Berge)
    for e in edges:
        new = {h if h & e else h | {x} for h in hit for x in ([None] if h & e else e)}
        new = sorted(new, key=len); keep = []
        for h in new:
            if not any(g <= h for g in keep): keep.append(h)
        hit = set(keep)
    maxi = {min(tuple(sorted(set(DR) - h)), tuple(sorted(map(SW, set(DR) - h)))) for h in hit}
    print("maximal atom-free directed sets (up to swap):", len(maxi))
    res = []
    with Pool(4) as p:
        for R, v, m, t in p.imap_unordered(job, sorted(maxi, key=len)):
            res.append({"reactions": show(R), "size": len(R), "z3": v, "model": m, "s": t})
            print(len(R), show(R), v, m or "", t, flush=True)
    print("ALL UNSAT" if all(r["z3"] == ["unsat"] * 4 for r in res) else "NOT ALL UNSAT", len(res))
    json.dump({"atoms": [show(a) for a in atoms], "maximal": res}, open("catalog/f0_maximal.json", "w"), indent=1, ensure_ascii=False)
    print("the 7 maximal reversible sets, k >= 0:")
    P = lambda *n: [d for q in n for a, b in [q.split("-")] for d in ((V[a], V[b]), (V[b], V[a]))]
    V = {v: k for k, v in NAME.items()}
    for n in ("0-2A 0-A+B 0-2B A-B 2A-A+B 2A-2B A+B-2B", "0-2A 0-2B A-2A 2A-A+B 2A-2B A+B-2B B-2B", "0-2A 0-A+B 0-2B A-A+B A-B 2A-B",
              "0-2A 0-A+B 0-2B A-A+B A-B A+B-B", "0-2A 0-A+B 0-2B A-B A-2B 2A-B", "0-2A 0-2B A-2A A-A+B A-B 2A-B", "0-2A 0-2B A-2A A-A+B A-B B-2B"):
        print("  ", n, z3nonneg(P(*n.split())), flush=True)
