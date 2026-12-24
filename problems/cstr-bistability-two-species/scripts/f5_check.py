"""Reads the lists written in the Lean files as plain text (without the generator), compares them with the catalog, and
checks the 162 witnesses written in Lean again with exact fractions.  Standard library only."""
import json, re, os, sys
from fractions import Fraction as F
here = os.path.dirname(os.path.abspath(__file__)); L = lambda n: open(f"{here}/../lean/Bistab/{n}.lean", encoding="utf8").read()
C = lambda n: json.load(open(f"{here}/../catalog/{n}.json"))
nocom = lambda t: re.sub(r"/-.*?-/", " ", t, flags=re.S)
size = {"0": (0, 0), "A": (1, 0), "B": (0, 1), "2A": (2, 0), "A+B": (1, 1), "2B": (0, 2)}
net = lambda s: frozenset(tuple(size[c.strip()] for c in r.split("->")) for r in s.split(";"))
sw = lambda s: frozenset((a[::-1], b[::-1]) for a, b in s)
flow = {((0, 0), (1, 0)), ((0, 0), (0, 1)), ((1, 0), (0, 0)), ((0, 1), (0, 0))}


def body(t, name):
    t = nocom(t); t = t[t.index(f"def {name}"):]; return re.split(r"\n(?=def|theorem|end)", t[t.index(":=") + 2:])[0].strip()


def tab(name): return [[tuple(r) for r in n] for n in eval(re.sub(r"\s+", " ", body(L("Tables"), name)))]


def state(n, k, u, d, x, y):
    """Exact residuals, trace and determinant, from the equations written again here."""
    r1, r2, a, b, c, e = u[0] - d * x, u[1] - d * y, -d, F(0), F(0), -d
    for ((p, q), (P, Q)), kk in zip(n, k):
        m, mx, my = x**p * y**q, (p * x**(p - 1) if p else 0) * y**q, x**p * (q * y**(q - 1) if q else 0)
        r1 += kk * m * (P - p); r2 += kk * m * (Q - q)
        a += kk * mx * (P - p); b += kk * my * (P - p); c += kk * mx * (Q - q); e += kk * my * (Q - q)
    return x > 0 and y > 0 and r1 == 0 and r2 == 0 and a + e < 0 and a * e - b * c > 0


m, M = tab("minimal162"), tab("maximal33"); bad = []
ok = lambda name, v: (print(name + ":", v), bad.append(name) if not v else None)
ok("162 minimal networks in Lean = catalog", len(m) == 162 and [frozenset(a) for a in m] == [net(a["network"]) for a in C("minimal")])
Mc = [net(a["network"]) for a in C("maximal")]
strip = lambda s: frozenset(r for r in s if r[0] != (0, 0))
ok("33 maximal sets in Lean = catalog (with the reactions 0 -> C, always allowed)", len(M) == 33 and [strip(a) for a in M] == Mc and
   all(sum(r[0] == (0, 0) for r in a) == 3 for a in M))
ok("no flow reaction, no repetition", all(len(set(a)) == len(a) and not flow & set(a) for a in m + M))
ok("different up to A<->B", len({min(sorted(a), sorted(sw(a)), key=str).__str__() for a in map(frozenset, m)}) == 162)
q = lambda s: F(s.strip())
W = [(list(map(q, a.split(","))), list(map(q, b.split(",")))) for a, b in re.findall(r"⟨\[([^\]]*)\],([^⟩]*)⟩", body(L("Witness"), "data162"))]
good = len(W) == 162 and all(len(k) == len(n) and min(k) > 0 and min(v[:3]) > 0 and v[3] != v[5] and
                             state(n, k, v[:2], v[2], v[3], v[4]) and state(n, k, v[:2], v[2], v[5], v[6]) for n, (k, v) in zip(m, W))
ok("162 witnesses in Lean verified again, equal outflow", good)
p27 = {frozenset(tuple(map(tuple, r)) for r in a) for a in C("peng27")}
three = {frozenset(a) for a in m if len(a) == 3 and all((0, 0) not in r for r in a)}
ok("the 27 networks of Peng = the minimal ones with three reactions and without 0", len(p27) == len(three) == 27 and all(a in p27 or sw(a) in p27 for a in three))
sys.exit(bool(bad))
