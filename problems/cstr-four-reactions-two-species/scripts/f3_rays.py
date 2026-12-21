"""F3: exact extreme-ray weights for the maximal sets that the F2b pool does not cover in l > 1 > m."""
import sys, sympy as sp, numpy as np
sys.path.insert(0, "scripts")
from f2b_rays import cons, rays
from f3_plan import MAX, good, LL, MM, REG
i = int(sys.argv[1]); rs = MAX[i - 1]; cs, _ = cons(rs); R = rays(cs)
c = [(g, p) for r in R for p in (r, tuple(-x for x in r)) for g in [good(rs, p)]]
for n in ("lm>=1>m", "lm<1,m<1"):
    s = REG[n]; full = [p for g, p in c if g[s].all()]
    print(i, n, "rays", len(R), "full", len(full), sorted((tuple(map(str, p)) for p in full), key=lambda t: len("".join(t)))[:3], flush=True)
    if not full:
        left = s.copy(); k = 0
        while left.any() and k < 5:
            g, p = max(c, key=lambda t: ((t[0] & left).sum(), -len(str(t[1])))); 
            if not (g & left).any(): break
            pts = [(round(float(a), 3), round(float(b), 3)) for a, b in zip(LL[g & left], MM[g & left])]; print("    ", len(pts), "of", s.sum(), tuple(map(str, p)), pts[:6]); left &= ~g; k += 1
        print("     uncovered", left.sum())
