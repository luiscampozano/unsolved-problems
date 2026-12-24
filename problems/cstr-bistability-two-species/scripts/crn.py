"""Fully open two-species bimolecular networks: reactions, exact field, exact equilibrium checks (stdlib only).

Reaction i of DIRS is a pair (source, target) of complexes (exponents of A, exponents of B). Order: as printed by `table()`.
"""
from fractions import Fraction as Q
from itertools import combinations

CX = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
NAME = {(0, 0): "0", (1, 0): "A", (0, 1): "B", (2, 0): "2A", (1, 1): "A+B", (0, 2): "2B"}
FLOW = {((0, 0), (1, 0)), ((0, 0), (0, 1)), ((1, 0), (0, 0)), ((0, 1), (0, 0))}
DIRS = [(a, b) for a in CX for b in CX if a != b and (a, b) not in FLOW]
IDX = {r: i for i, r in enumerate(DIRS)}
N = len(DIRS)
assert N == 26


def sw(r):
    (a, b), (c, d) = r
    return ((b, a), (d, c))


SW = [IDX[sw(r)] for r in DIRS]


def swset(s):
    return tuple(sorted(SW[i] for i in s))


def canon(s):
    s = tuple(sorted(s))
    return min(s, swset(s))


def rname(i):
    a, b = DIRS[i]
    return f"{NAME[a]}->{NAME[b]}"


def sname(s):
    return " ; ".join(rname(i) for i in s)


def mono(m, x, y):
    return x ** m[0] * y ** m[1]


def field(s, k, u, d, x, y):
    f, g = u[0] - d[0] * x, u[1] - d[1] * y
    for i, ki in zip(s, k):
        a, b = DIRS[i]
        v = ki * mono(a, x, y)
        f += (b[0] - a[0]) * v
        g += (b[1] - a[1]) * v
    return f, g


def jac(s, k, d, x, y):
    J = [[-d[0], 0], [0, -d[1]]]
    for i, ki in zip(s, k):
        a, b = DIRS[i]
        dx = ki * a[0] * (x ** (a[0] - 1) if a[0] else 0) * y ** a[1]
        dy = ki * a[1] * (y ** (a[1] - 1) if a[1] else 0) * x ** a[0]
        for r in (0, 1):
            c = b[r] - a[r]
            J[r][0] += c * dx
            J[r][1] += c * dy
    return J


def det_tr(J):
    return J[0][0] * J[1][1] - J[0][1] * J[1][0], J[0][0] + J[1][1]


if __name__ == "__main__":
    for i in range(N):
        print(i, rname(i))
