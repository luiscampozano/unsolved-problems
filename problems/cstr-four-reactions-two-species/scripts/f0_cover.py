"""Which of the atom-free reversible networks (sizes 1..7) are really covered by the certificates of the 7 maximal ones.
A certificate restricted to a subnetwork (the missing k set to 0) stays valid iff some row term has only k multipliers
that are present.  A subnetwork is covered iff one maximal network containing it (up to swap) covers its 4 sign cases.
Usage: f0_cover.py"""
import itertools, json, sys
sys.path.insert(0, "scripts")
from f0_certs7 import V, NETS, OUT
from enumerate import relabel
from f0_classify import canon, show
out = json.load(open(OUT)); cov, allf = {}, set(); per = {}
for n in NETS:
    prs = [tuple(sorted((V[u], V[v]))) for u, v in (q.split("-") for q in n.split())]
    for s in range(1, len(prs) + 1):
        for S in itertools.combinations(range(len(prs)), s):
            c = canon(tuple(prs[i] for i in S)); allf.add(c)
            T = {2 * i for i in S} | {2 * i + 1 for i in S}
            good = [p for p, ce in out[n].items() if ce and any(t[0] == "row" and (len(t) == 4 or set(t[3]) <= T) for t in ce["terms"])]
            per.setdefault(c, []).append((n, 4 - len(good)))
            if len(good) == 4: cov.setdefault(c, n)
for k in range(1, 8):
    f = [c for c in allf if len(c) == k]; print("size", k, "atom-free", len(f), "covered", sum(c in cov for c in f))
for c in sorted(allf - set(cov), key=lambda c: (len(c), c)):
    if len(c) == 4: print("  not covered:", show(c), min(m for _, m in per[c]), "case(s) missing")
