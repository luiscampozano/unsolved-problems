"""Independent check of the catalogue: standard library only, reads the network from its text (not from the index), builds
the polynomials from scratch and checks steady states, trace and determinant exactly.  Does not import the other scripts."""
import json, itertools
from fractions import Fraction as F
CX = {"0": (0, 0), "A": (1, 0), "B": (0, 1), "2A": (2, 0), "A+B": (1, 1), "2B": (0, 2)}


def parse(t): return [tuple(CX[c.strip()] for c in r.split("->")) for r in t.split(";")]


def poly(rx, k, u, d):
    """dict exponent -> coefficient for both species"""
    P = [{(0, 0): u[0], (1, 0): -d[0]}, {(0, 0): u[1], (0, 1): -d[1]}]
    for (a, b), c in zip(rx, k):
        for i in (0, 1): P[i][a] = P[i].get(a, F(0)) + c * (b[i] - a[i])
    return P


def ev(p, x, y): return sum(c * x ** e[0] * y ** e[1] for e, c in p.items())
def dx(p): return {(e[0] - 1, e[1]): c * e[0] for e, c in p.items() if e[0]}
def dy(p): return {(e[0], e[1] - 1): c * e[1] for e, c in p.items() if e[1]}


def good(rx, w):
    k, u, d = [[F(a) for a in w[c]] for c in ("k", "u", "d")]; st = [tuple(F(a) for a in p) for p in w["states"]]
    if not (len(k) == len(rx) and len(st) == 2 and st[0] != st[1] and min(k + u + d + [a for p in st for a in p]) > 0): return False
    f, g = poly(rx, k, u, d)
    for x, y in st:
        J = [ev(dx(f), x, y), ev(dy(f), x, y), ev(dx(g), x, y), ev(dy(g), x, y)]
        if ev(f, x, y) != 0 or ev(g, x, y) != 0 or not J[0] + J[3] < 0 or not J[0] * J[3] - J[1] * J[2] > 0: return False
    return True


M = json.load(open("../catalog/minimal.json")); E = json.load(open("../catalog/equal.json")); X = json.load(open("../catalog/maximal.json"))
nets = [parse(m["network"]) for m in M]
print("witnesses verified", sum(good(r, m) for r, m in zip(nets, M)), "of", len(M))
eq = {e["id"]: e for e in E}
print("equal-removal witnesses verified", sum(m["id"] in eq and good(r, eq[m["id"]]) and eq[m["id"]]["d"][0] == eq[m["id"]]["d"][1] for r, m in zip(nets, M)), "of", len(M))
sw = lambda r: tuple((a[::-1], b[::-1]) for a, b in r)
S = [frozenset(r) for r in nets]; T = [frozenset(sw(r)) for r in nets]
print("different up to A<->B", len({min(tuple(sorted(a)), tuple(sorted(b))) for a, b in zip(S, T)}), "| antichain", not any(b < a or c < a for a in S for b, c in zip(S, T)))
mx = [frozenset(parse(m["network"])) for m in X]; mx += [frozenset(sw(m)) for m in mx]
print("maximal sets free of minimal networks", not any(a <= m for m in mx for a in S + T))
full = {(a, b) for a in CX.values() for b in CX.values() if a != b and a != (0, 0)} - {((1, 0), (0, 0)), ((0, 1), (0, 0))}
print("reactions with source other than 0:", len(full), "| adding any reaction to a maximal set gives a minimal network", all(any(a <= m | {r} for a in S + T) for m in mx for r in full - m))
print("every network minus one reaction lies in a maximal set", all(any(a - {r} <= m for m in mx) for a in S for r in a))


def cover(X):      # every subset of X free of minimal networks lies in a maximal set (branching)
    if any(X <= m for m in mx): return 1
    a = next(a for a in S + T if a <= X)
    n = 1
    for r in a:
        c = memo.get(X - {r})
        if c is None: c = memo[X - {r}] = cover(X - {r})
        n += c
    return n


memo = {}; n = cover(frozenset(full)); print("cover complete: every set contains a minimal network or lies in a maximal set; branches", n, "distinct", len(memo))
