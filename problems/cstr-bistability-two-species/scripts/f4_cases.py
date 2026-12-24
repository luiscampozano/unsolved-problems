"""Phase 4. Every maximal set of catalog/maximal.json that contains a multistationarity atom belongs to one of the families
K1..K7 of PRUEBA.md, directly or after A<->B.  Each hypothesis is linear in the constants, so it is checked reaction by
reaction (standard library only).  Writes catalog/families.json."""
import json
from crn import *


def co(i):
    """Contribution of reaction i (constant 1) to A,B,C,S,E,L,G,H,I,Q."""
    (p, q), (r, s) = DIRS[i]; c = dict.fromkeys("ABCSELGHIQ", 0); f, g = r - p, s - q
    if (p, q) == (1, 0): c["A"], c["L"] = f, g
    if (p, q) == (0, 1): c["B"], c["G"] = f, g
    if (p, q) == (2, 0): c["C"], c["H"] = -f, g
    if (p, q) == (1, 1): c["S"], c["I"] = -f, g
    if (p, q) == (0, 2): c["E"], c["Q"] = f, -g
    return c


def family(M):
    c = [co(i) for i in M]; al = lambda fn: all(fn(**t) for t in c)
    normal = al(lambda E, Q, **_: E == 0 == Q)
    H0 = al(lambda H, **_: H == 0); An = al(lambda A, **_: A <= 0); IS = al(lambda I, S, **_: I <= S); I0 = al(lambda I, **_: I >= 0)
    eq = al(lambda I, S, **_: I == S); HC = al(lambda H, C, **_: H <= C); L0 = al(lambda L, **_: L == 0); Gn = al(lambda G, **_: G <= 0)
    SL = al(lambda S, **_: S >= 0) or al(lambda A, L, **_: L <= -A)
    BH = Gn and (HC and al(lambda B, G, **_: B <= -G) or al(lambda H, C, **_: 2 * H <= C) and al(lambda B, G, **_: B <= -2 * G))
    out = []
    if normal:
        if eq and I0 and HC or H0 and I0 or H0 and al(lambda C, **_: C == 0): out.append("K1")
        if H0 and An and IS and SL: out.append("K2")
        if H0 and L0 and eq: out.append("K3")
        if An and IS and SL and (BH or HC and al(lambda B, **_: B == 0)): out.append("K4")
        if I0 and IS and BH: out.append("K5")
        if L0 and eq and HC and BH: out.append("K6")
    if al(lambda C, H, S, I, E, Q, **_: C == H and S == I and E == Q): out.append("K7")
    return out


if __name__ == "__main__":
    X = json.load(open("../catalog/maximal.json")); res = []
    for m in X:
        if not m["atom"]: continue
        a, b = family(m["set"]), family(swset(m["set"]))
        res.append(dict(id=m["id"], direct=a, exchanged=b)); print(m["id"], "direct", a, "| exchanged", b)
    print("maximal sets with an atom", len(res), "| undecided", [r["id"] for r in res if not (r["direct"] or r["exchanged"])])
    json.dump(res, open("../catalog/families.json", "w"))
