"""F5: reads the tables of the paper (LaTeX text) and compares them with the Lean files and with exact arithmetic. No generator is used."""
import re, random, sys
from fractions import Fraction as Q
V = {"0": (0, 0), "A": (1, 0), "2A": (2, 0), "A+B": (1, 1), "B": (0, 1), "2B": (0, 2)}
C = r"(0|2A|2B|A\+B|A|B)"
R = lambda s: [(V[a], V[b]) for a, b in re.findall(C + r" \\to " + C + r"(?![+])", s)]
def REV(s): return [e for a, b in re.findall(C + r" \\rightleftharpoons " + C + r"(?![+])", s) for e in ((V[a], V[b]), (V[b], V[a]))]
sw = lambda n: frozenset((a[::-1], b[::-1]) for a, b in n)
canon = lambda n: min(tuple(sorted(n)), tuple(sorted(sw(n))))
lean = open("lean/CSTR/DirTables.lean").read()
lw = open("lean/CSTR/DirWitnesses.lean").read()
def lists(name):  # list of lists of ([a,b],[c,d]) in a Lean definition
    body = lean[lean.index("def " + name):]; body = body[:body.index("\n\n")]
    return [[((int(a), int(b)), (int(c), int(d))) for a, b, c, d in re.findall(r"\(\[(\d), (\d)\], \[(\d), (\d)\]\)", row)] for row in body.split("\n")[1:] if "([" in row]
W = {"$P_A$": lambda l, m: (l, 0, 1, 0), "$P_B$": lambda l, m: (0, m, 0, 1), "$P_B^-$": lambda l, m: (0, -m, 0, -1),
     "$P_+$": lambda l, m: (min(l, m), min(l, m), 1, 1), "$P_{A+2B}$": lambda l, m: (l, 2*l, 1, 2), "$P_{2A+B}$": lambda l, m: (2*m, m, 2, 1),
     "$P_*$": lambda l, m: (l*m*(l-1), l*m*(m-1), m*(l-1), l*(m-1)), "$P_{AB}$": lambda l, m: (l*m, 0, 1, 0) if l*m >= 1 else (0, -l*m, 0, -1)}
rnd = random.Random(5); r = lambda a, b: a + (b - a) * Q(rnd.randint(1, 999), 1000)
def region(i):
    if i == 2: return r(Q(1), Q(6)), r(Q(0), Q(1))
    a, b = sorted((r(Q(1), Q(6)), r(Q(1), Q(6)))); p = [(b, a), (b, b), (b, Q(1))][rnd.randint(0, 2)]
    return p if i == 0 else p[::-1]
def good(net, w, l, m):
    p1, p2, q1, q2 = w(l, m); g = (p1-q1, p2-q2, l*q1-p1, m*q2-p2)
    return min(g) >= 0 and max(g) > 0 and all((b[0]-a[0])*(p1-q1*l**a[0]*m**a[1]) + (b[1]-a[1])*(p2-q2*l**a[0]*m**a[1]) >= 0 for a, b in net)
bad = 0
def say(t, ok):
    global bad; bad += not ok; print(t, ok)
atoms = {canon(a) for a in lists("atoms16")}; say("Lean atoms read: 16", len(atoms) == 16)
all26 = [(a, b) for a in V.values() for b in V.values() if a != b and {a, b} not in ({(0, 0), (1, 0)}, {(0, 0), (0, 1)})]
has = lambda n: any(set(a) <= set(n) or sw(a) <= set(n) for a in atoms)
for f, suf in (("main_es", "_es"), ("main", "")):
    t = open(f"paper/{f}.tex").read()
    tab = t[t.index("\\midrule"):t.index("\\label{tab:atoms}")]
    cells = [c for c in re.findall(r"\$([^$]*\\to[^$]*)\$", tab)]
    say(f"{f}: Table 1 = atoms of Lean", len(cells) == 16 and {canon(R(c)) for c in cells} == atoms)
    g = t[t.index("\\begin{gather*}"):t.index("\\end{gather*}")]; mins = [REV(c) for c in re.split(r"\\qquad|,\\\\", g)]; mins = [n for n in mins if n]
    pairs = [e for e in all26 if e[0] < e[1]]; revs = [[e for e in all26 if tuple(sorted(e)) in s] for s in ([pairs[i] for i in range(13) if k >> i & 1] for k in range(8192))]
    M = [frozenset(n) for n in revs if has(n)]; Mset = set(M)
    mm = {canon(n) for n in M if not any(n - {e, e[::-1]} in Mset for e in n)}
    say(f"{f}: 13 minimal reversible networks, recomputed from the atoms", len(mins) == 13 and {canon(n) for n in mins} == mm)
    cnt = {}
    for n in {canon(n) for n in revs if any(x[0] for e in n for x in e) and any(x[1] for e in n for x in e)}:
        c = cnt.setdefault(len(n)//2, [0, 0, 0]); c[0] += 1; c[1 if has(n) else 2] += 1
    tab = t[:t.index("\\label{tab:sizes}")]; rows = [[int(x) for x in re.findall(r"\d+", re.sub(r"^[^&]*&", "", l))] for l in tab.split("\n") if l.count("&") == 13][-3:]
    say(f"{f}: Table 2 recounted", rows == [[cnt[k][i] for k in range(1, 14)] for i in range(3)])
    fam = t[t.index("\\label{tab:weights}"):t.index("\\label{tab:families}")]; F = []
    for l in fam.split("\n"):
        c = l.split(" & ")
        if len(c) == 5 and "rightleftharpoons" in l: F.append((REV(c[1]), [re.search(r"\$P[^$]*\$", x).group(0) for x in c[2:]]))
    A = [(R(c[1]), [re.search(r"\$P[^$]*\$", x).group(0) for x in c[2:]]) for c in (l.split(" & ") for l in open(f"paper/app_maximal{suf}.tex")) if len(c) == 5 and "\\to" in c[1]]
    say(f"{f}: Table 4, weights work at 7 x 3 x 300 random ratios", len(F) == 7 and all(good(n, W[w[i]], *region(i)) for n, w in F for i in range(3) for _ in range(300)))
    say(f"{f}: Table 4 families have no atom and are maximal", all(not has(n) and all(has(n + [e, e[::-1]]) for e in all26 if e not in n) for n, _ in F))
    say(f"{f}: Appendix B, weights work at 20 x 3 x 300 random ratios", len(A) == 20 and all(good(n, W[w[i]], *region(i)) for n, w in A for i in range(3) for _ in range(300)))
    say(f"{f}: Appendix B sets have no atom, are maximal, all different", len({canon(n) for n, _ in A}) == 20 and all(not has(n) and all(has(n + [e]) for e in all26 if e not in n) for n, _ in A))
    D = [l.split(" & ") for l in open(f"paper/app_atoms{suf}.tex") if " \\to " in l]; ok = len(D) == 16
    num = lambda s: [Q(int(a), int(b)) if a else Q(int(c)) for a, b, c in re.findall(r"\\tfrac\{(\d+)\}\{(\d+)\}|(\d+)", s)]
    for c in D:  # constants read from the Lean witness named in the row
        th = lw[lw.index(f"theorem {re.search(r'w[0-9]+', c[4]).group(0)} :"):]; th = th[:th.index("?_,")]
        head, body = th.split(":= by"); n = [((int(p), int(q)), (int(v), int(z))) for p, q, v, z in re.findall(r"\(\[(\d), (\d)\], \[(\d), (\d)\]\)", head)]
        ks = [Q(v) for v in re.findall(r"(?:then|else) (?!if)([\d/]+)", body)]; u, d, lx, ly = ([Q(z) for z in v.split(", ")] for v in re.findall(r"!\[([^]]*)\]", body))
        ok &= sorted(R(c[1])) == sorted(n) and num(c[2]) == lx and num(c[3]) == ly and lx[0] != ly[0] and lx[1] != ly[1] and len(ks) == len(n) and canon(n) in atoms
        for z in (lx, ly): ok &= min(ks + u + d + z) > 0 and all(u[i] - d[i]*z[i] + sum(kk*z[0]**a[0]*z[1]**a[1]*(b[i]-a[i]) for kk, (a, b) in zip(ks, n)) == 0 for i in (0, 1))
    say(f"{f}: Appendix A, both states are exact steady states", ok)
print("paper tables: all correct" if not bad else f"{bad} problems"); sys.exit(bool(bad))
