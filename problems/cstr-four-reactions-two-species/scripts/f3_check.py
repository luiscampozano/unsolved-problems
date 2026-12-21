"""F3: read the data of lean/CSTR/DirTables.lean as text (without the generator) and test the theorems by other means:
 1. dirs, the 16 atoms and the 32 masks agree with the catalog;
 2. the maximal sets without an atom are recomputed from scratch, as complements of minimal hitting sets: they must be the 36;
 3. 40 000 random sets: contains an atom <=> lies in none of the 36;
 4. inheritance: for 300 random sets with an atom, the two steady states are built exactly over Q with the 2 x 2 system;
 5. in the 36 maximal sets, 216 000 sampled steady states have det J > 0 (a second state would need det J <= 0 somewhere)."""
import ast, json, random, re
from fractions import Fraction as Q
import numpy as np
t = open("lean/CSTR/DirTables.lean").read(); c = open("lean/CSTR/Coverage.lean").read()
pairs = ast.literal_eval(re.search(r"def pairs.*?:=\n(.*?\])\n\n", c, re.S).group(1)); T = lambda e: (tuple(e[0]), tuple(e[1]))
dirs = [T(x) for p in pairs for x in (p, p[::-1])]; get = lambda n: ast.literal_eval(re.search(rf"def {n} .*?:=\n(.*?)\n\n", t, re.S).group(1))
atoms = [[T(e) for e in a] for a in get("atoms16")]; a32 = get("atoms32"); m36 = get("max36"); sw = lambda e: (e[0][::-1], e[1][::-1])
mask = lambda s: sum(1 << dirs.index(e) for e in s)
cx = [(i, j) for i in range(3) for j in range(3 - i)]; assert set(dirs) == {(a, b) for a in cx for b in cx if a != b and not ((0, 0) in (a, b) and sum(a) + sum(b) == 1)}
vec = lambda y: (y.count(0), y.count(1)); W = [e for e in json.load(open("catalog/f1_witnesses.json")) if e["kind"] == "atom"]
print("26 directed reactions:", len(set(dirs)) == 26, "| atoms = catalog:", atoms == [[(vec(a), vec(b)) for a, b in e["directed"]] for e in W],
      "| 32 masks:", {a for a, _ in a32} == {mask(x) for a in atoms for x in (a, map(sw, a))} and all(a == sum(1 << i for i in b) for a, b in a32))
hs = [0]                                    # minimal hitting sets (Berge)
for a, b in a32:
    new = {h if h & a else None for h in hs} - {None} | {h | 1 << i for h in hs if not h & a for i in b}
    new = sorted(new, key=lambda x: bin(x).count("1")); keep = []
    for x in new:
        if not any(k & x == k for k in keep): keep.append(x)
    hs = keep
full = (1 << 26) - 1; print("maximal sets recomputed:", len(hs), "equal to max36:", {full ^ h for h in hs} == set(m36))
R = random.Random(7); has = lambda s: any(a & s == a for a, _ in a32); bad = 0
for _ in range(40000):
    s = sum(1 << i for i in range(26) if R.random() < R.choice((.1, .3, .6))); bad += has(s) == any(s & M == s for M in m36)
print("random sets that disagree:", bad)
def f(rs, k, z, i): return sum(q * z[0] ** a[0] * z[1] ** a[1] * (b[i] - a[i]) for (a, b), q in zip(rs, k))
ok = tot = 0
while tot < 300:
    s = R.getrandbits(26) & R.getrandbits(26); 
    if not has(s): continue
    tot += 1; j, sg = next((j, g) for j, a in enumerate(atoms) for g in (0, 1) if mask(map(sw, a) if g else a) & s == mask(map(sw, a) if g else a))
    w = W[j]["witness"]; at = [sw(e) if sg else e for e in atoms[j]]; k0 = dict(zip(at, map(Q, w["theta"]))); x, y = ([Q(v) for v in w[n]][::-1 if sg else 1] for n in "xy")
    rs = [e for i, e in enumerate(dirs) if s >> i & 1]; eps = Q(1)
    for _ in range(60):
        k = [k0.get(e, eps) for e in rs]; d = [(f(rs, k, x, i) - f(rs, k, y, i)) / (x[i] - y[i]) for i in (0, 1)]; u = [d[i] * x[i] - f(rs, k, x, i) for i in (0, 1)]
        if min(d + u) > 0: break
        eps /= 4
    ok += min(d + u) > 0 and all(u[i] - d[i] * z[i] + f(rs, k, z, i) == 0 for z in (x, y) for i in (0, 1))
print(f"inheritance, exact over Q: {ok} of {tot} random sets with an atom")
g = np.random.default_rng(3); neg = n = 0; J = np.zeros(1)
for M in m36:                               
    rs = [e for i, e in enumerate(dirs) if M >> i & 1]; N = 6000; k = 10 ** g.uniform(-3, 3, (len(rs), N)); x = 10 ** g.uniform(-2, 2, (2, N)); F = np.zeros((2, N)); D = np.zeros((2, 2, N))
    for (a, b), q in zip(rs, k):
        r = q * x[0] ** a[0] * x[1] ** a[1]
        for i in (0, 1):
            F[i] += r * (b[i] - a[i])
            for h in (0, 1): D[i, h] += r * a[h] / x[h] * (b[i] - a[i])
    d = np.maximum(F / x, 0) + 10 ** g.uniform(-3, 1, (2, N))   # u = d x - F > 0
    det = (D[0, 0] - d[0]) * (D[1, 1] - d[1]) - D[0, 1] * D[1, 0]; neg += (det < 0).sum(); n += N
print("maximal sets: steady states sampled", n, "with negative determinant", neg)
