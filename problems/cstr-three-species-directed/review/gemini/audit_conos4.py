#!/usr/bin/env python3
"""Independent verifier for ALL 18 616 certificates in catalog/conos4.jsonl.gz.

Does NOT import verifica_conos.py, verifica_conos4.py, no_biestables4.py,
no_biestables_conos.py, base.py, or redes4_planas.py.

Uses only Python stdlib, numpy (for random numerical cross-check of Delta),
and python-flint (for exact integer polynomial factorization/arithmetic).

Verifies:
A. All 577 weights in catalog/pesos.json for open cones 0..19:
   - checks cone parameterization covers all 20 open cones (up to S_3 & inversion);
   - checks every weight inequality holds identically after X=1+p, Y=1+q, Z=1+r;
   - checks each weight's reported S subset is valid.
B. For every line in catalog/conos4.jsonl.gz (18 616 networks):
   - ID exists in catalog/redes4.txt and is unique;
   - No constant/inert species (every species changes in >= 1 reaction);
   - If any species is autonomous, its reduced 2-species network is NOT bistable
     according to ../cstr-bistability-two-species/catalog/minimal.json;
   - Every open cone k in 0..19 for every S_3 permutation is either excluded by
     a verified weight in region k, OR has a complete case-tree certificate;
   - If a network has 0 non-excluded cones (hojas == 0), confirms aut(N) nonempty;
   - Every deduction identity h*(q*f) - sum M_t*(q_t*f_t) >= 0 coeff-by-coeff;
   - Every leaf satisfies Lemma 12 rank/sign/ray checks and F >= 0 with the exact
     weight (simple sum, l^e, W_c, single-det, or Delta_j);
   - Independently checks Delta_j has strict fixed sign in (a, d, k) and matches
     direct 2x2 numerical determinant at 20 random positive points;
   - Prints a strict BALANCE line (inputs, outputs, discard/failure reasons).

Usage:
  python3 problems/cstr-three-species-directed/review/gemini/audit_conos4.py [procs] [limit]
"""
import gzip
import itertools
import json
import os
import random
import sys
import time
from collections import Counter
from functools import lru_cache
from math import comb
from multiprocessing import Pool

from flint import Ordering, fmpz_mpoly_ctx

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
CAT = os.path.join(ROOT, "catalog")
MIN2_PATH = os.path.abspath(os.path.join(ROOT, "..", "cstr-bistability-two-species", "catalog", "minimal.json"))

# 1. Independently construct the 10 complexes, 84 directed reactions, and S_3 permutations
COMPLEXES = [
    (0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1),
    (2, 0, 0), (1, 1, 0), (1, 0, 1), (0, 2, 0), (0, 1, 1), (0, 0, 2),
]
RX = [
    (a, b) for a in COMPLEXES for b in COMPLEXES
    if a != b and {sum(a), sum(b)} != {0, 1}
]
assert len(RX) == 84
RX_IDX = {r: i for i, r in enumerate(RX)}
DELTA = [tuple(b[i] - a[i] for i in range(3)) for a, b in RX]
PERMS = list(itertools.permutations(range(3)))


def _perm_c(c, p):
    v = [0, 0, 0]
    for i in range(3):
        v[p[i]] = c[i]
    return tuple(v)


PERM_RX = [[RX_IDX[(_perm_c(a, p), _perm_c(b, p))] for a, b in RX] for p in PERMS]


# 2. Load 2-species minimal bistable catalog independently
def _parse_2sp(text):
    lhs, rhs = text.split("->")
    out = []
    for side in (lhs, rhs):
        v = [0, 0]
        s = side.strip()
        if s != "0":
            for tok in s.split("+"):
                tok = tok.strip()
                sp = tok[-1]
                coef = int(tok[:-1] or 1)
                v["AB".index(sp)] += coef
        out.append(tuple(v))
    return tuple(out)


def _swap_2sp(net):
    return frozenset((a[::-1], b[::-1]) for a, b in net)


_min2_raw = json.load(open(MIN2_PATH))
MIN2 = set()
for item in _min2_raw:
    s = frozenset(_parse_2sp(r) for r in item["network"].split(";"))
    MIN2.add(s)
    MIN2.add(_swap_2sp(s))


def reduce_2sp(net, e):
    f = [j for j in range(3) if j != e]
    o = set()
    for r in net:
        a = tuple(RX[r][0][j] for j in f)
        b = tuple(RX[r][1][j] for j in f)
        if a == b or {sum(a), sum(b)} == {0, 1}:
            continue
        o.add((a, b))
    return frozenset(o)


def is_2sp_bistable(net2):
    return any(m <= net2 for m in MIN2)


def autonomous_species(net):
    out = []
    for e in range(3):
        ok = True
        for r in net:
            if DELTA[r][e] != 0:
                if any(RX[r][0][j] != 0 for j in range(3) if j != e):
                    ok = False
                    break
        if ok:
            out.append(e)
    return out


# 3. Load and independently verify open cones and all 577 weights in pesos.json
PESOS_DATA = json.load(open(os.path.join(CAT, "pesos.json")))
ESTRATOS = PESOS_DATA["estratos"]


def poly_shift_pqr(terms, R):
    """terms: tuple of ((e0,e1,e2), coeff). Substitute l_i = X^R[0][i] Y^R[1][i] Z^R[2][i],
    divide out common monomial in X,Y,Z, expand X=1+p, Y=1+q, Z=1+r."""
    g = {}
    for e, c in terms:
        x = (
            R[0][0] * e[0] + R[0][1] * e[1] + R[0][2] * e[2],
            R[1][0] * e[0] + R[1][1] * e[1] + R[1][2] * e[2],
            R[2][0] * e[0] + R[2][1] * e[1] + R[2][2] * e[2],
        )
        g[x] = g.get(x, 0) + c
    g = {x: c for x, c in g.items() if c}
    if not g:
        return {}
    mn = [min(x[h] for x in g) for h in range(3)]
    out = {}
    for x, c in g.items():
        d0, d1, d2 = x[0] - mn[0], x[1] - mn[1], x[2] - mn[2]
        for a in range(d0 + 1):
            ca = comb(d0, a) * c
            for b in range(d1 + 1):
                cab = comb(d1, b) * ca
                for d in range(d2 + 1):
                    out[(a, b, d)] = out.get((a, b, d), 0) + cab * comb(d2, d)
    return {e: c for e, c in out.items() if c}


def _poly_mul_dict(a, b):
    o = {}
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            g = (e1[0] + e2[0], e1[1] + e2[1], e1[2] + e2[2])
            o[g] = o.get(g, 0) + c1 * c2
    return {e: c for e, c in o.items() if c}


def _parse_int_or_rat_expr(s):
    """Fast pure-Python parser for integer polynomials in p,q,r (>1), shifting p=1+x, q=1+y, r=1+z."""
    s = s.replace(" ", "").replace("-", "+-")
    out = {}
    for tok in s.split("+"):
        if not tok:
            continue
        coef = 1
        ex = [0, 0, 0]
        for part in tok.split("*"):
            if part == "-1" or part.lstrip("-").isdigit():
                coef *= int(part)
            elif part.startswith("-"):
                coef = -coef
                var, _, pw = part[1:].partition("^")
                ex["pqr".index(var)] += int(pw) if pw else 1
            else:
                var, _, pw = part.partition("^")
                ex["pqr".index(var)] += int(pw) if pw else 1
        if coef == 0:
            continue
        d0, d1, d2 = ex
        for x in range(d0 + 1):
            cx = coef * comb(d0, x)
            for y in range(d1 + 1):
                cxy = cx * comb(d1, y)
                for z in range(d2 + 1):
                    out[(x, y, z)] = out.get((x, y, z), 0) + cxy * comb(d2, z)
    return {e: c for e, c in out.items() if c}


def verify_open_cones_and_weights():
    # Verify 20 open cones cover all strict orderings of {1, l0, l1, l2}
    # modulo swapping x<->y (i.e. l -> l^-1) and S_3!
    sample_orders = []
    for k in range(20):
        R = ESTRATOS[k]
        for i in range(3):
            col = [R[h][i] for h in range(3)]
            assert any(col) and (min(col) >= 0 or max(col) <= 0), f"Cone {k} coord {i} not sign-definite"
        detR = (
            R[0][0] * (R[1][1] * R[2][2] - R[1][2] * R[2][1])
            - R[0][1] * (R[1][0] * R[2][2] - R[1][2] * R[2][0])
            + R[0][2] * (R[1][0] * R[2][1] - R[1][1] * R[2][0])
        )
        assert detR != 0, f"Cone {k} not full dimensional"
        sample_orders.append((k, tuple(tuple(row) for row in R), detR))

    # Build PESOS_MASK[k] and verify all 577 weights in regions 0..19 using FLINT (fast C arithmetic)
    # w = (salida_0, entrada_0, salida_1, entrada_1, salida_2, entrada_2)
    # Inequality for reaction r in S:
    #   sum_i delta[r][i] * s_i * (w_sal_i * (l^{a_r} - 1) + w_ent_i * (l^{a_r} - l_i)) <= 0
    WCTX = fmpz_mpoly_ctx.get(["x", "y", "z"], Ordering.lex)
    WX, WY, WZ = WCTX.gens()
    W1 = WCTX.constant(1)

    _px_cache = {}
    _sh_cache = {}

    def _to_flint(d):
        return WCTX.from_dict(d) if d else WCTX.constant(0)

    def _pow1(g, e):
        res = _px_cache.get((g, e))
        if res is None:
            res = (1 + (WX if g == 0 else (WY if g == 1 else WZ))) ** e
            _px_cache[(g, e)] = res
        return res

    def _shift_flint(ex, mn):
        k_ = (ex[0] - mn[0], ex[1] - mn[1], ex[2] - mn[2])
        res = _sh_cache.get(k_)
        if res is None:
            res = _pow1(0, k_[0]) * _pow1(1, k_[1]) * _pow1(2, k_[2])
            _sh_cache[k_] = res
        return res

    t_w = time.time()
    weights_by_reg = [[] for _ in range(20)]
    checked = 0
    bad_w = []
    for item in PESOS_DATA["pesos"]:
        reg = item["region"]
        if reg >= 20:
            continue
        R = ESTRATOS[reg]
        sv = [1 if max(R[h][i] for h in range(3)) > 0 else -1 for i in range(3)]
        ws_raw = [_parse_int_or_rat_expr(x) for x in item["w"]]
        if not any(ws_raw) or any(c < 0 for d in ws_raw for c in d.values()):
            bad_w.append((reg, "negative/zero weight"))
            continue
        p_w = [_to_flint(ws_raw[0]), _to_flint(ws_raw[2]), _to_flint(ws_raw[4])]
        q_w = [_to_flint(ws_raw[1]), _to_flint(ws_raw[3]), _to_flint(ws_raw[5])]
        S = set(item["S"])
        ok = True
        for r in S:
            a = RX[r][0]
            dl = DELTA[r]
            ea = (
                R[0][0] * a[0] + R[0][1] * a[1] + R[0][2] * a[2],
                R[1][0] * a[0] + R[1][1] * a[1] + R[1][2] * a[2],
                R[2][0] * a[0] + R[2][1] * a[1] + R[2][2] * a[2],
            )
            exps = [ea]
            for i in range(3):
                if dl[i]:
                    if p_w[i] != 0:
                        exps.append((0, 0, 0))
                    if q_w[i] != 0:
                        exps.append((R[0][i], R[1][i], R[2][i]))
            mn = (min(e[0] for e in exps), min(e[1] for e in exps), min(e[2] for e in exps))
            la = _shift_flint(ea, mn)
            total = WCTX.constant(0)
            for i in range(3):
                if not dl[i]:
                    continue
                sc = dl[i] * sv[i]
                if p_w[i] != 0:
                    l1 = _shift_flint((0, 0, 0), mn)
                    total = total + (p_w[i] * (la - l1)) * sc
                if q_w[i] != 0:
                    li = _shift_flint((R[0][i], R[1][i], R[2][i]), mn)
                    total = total + (q_w[i] * (la - li)) * sc
            if total != 0 and any(int(c) > 0 for c in total.to_dict().values()):
                bad_w.append((reg, r, "positive coeff in weight ineq"))
                ok = False
                break
        if ok:
            mk = sum(1 << r for r in S)
            weights_by_reg[reg].append(mk)
            checked += 1
    assert not bad_w, f"Bad open-cone weights: {bad_w[:5]}"
    print(f"    (577 weights checked via FLINT in {time.time()-t_w:.2f}s)", flush=True)
    # Fast coverage check of 20 open cones using precomputed inverse matrices
    import numpy as np
    t_c = time.time()
    invs = [np.linalg.inv(np.array(ESTRATOS[k], dtype=float).T) for k in range(20)]
    rng = np.random.default_rng(12345)
    uncovered = 0
    for _ in range(5000):
        v = rng.normal(0, 1, size=3)
        if np.any(np.abs(v) < 1e-6) or abs(v[0]-v[1]) < 1e-6 or abs(v[0]-v[2]) < 1e-6 or abs(v[1]-v[2]) < 1e-6:
            continue
        # Sort |v|? Check all 12 symmetries directly with fast matvec
        hit = False
        for sgn in (1.0, -1.0):
            for p in PERMS:
                vp = np.array([sgn * v[p[0]], sgn * v[p[1]], sgn * v[p[2]]])
                for invR in invs:
                    u = invR @ vp
                    if u[0] > -1e-12 and u[1] > -1e-12 and u[2] > -1e-12:
                        hit = True
                        break
                if hit:
                    break
            if hit:
                break
        if not hit:
            uncovered += 1
    assert uncovered == 0, f"Uncovered random log(l) points: {uncovered}"
    print(f"    (5000 random log(l) coverage checked in {time.time()-t_c:.2f}s)", flush=True)
    return weights_by_reg, checked


# 4. Build exact polynomial context (independent naming & logic)
NM = 20
CTX = fmpz_mpoly_ctx.get(["l0", "l1", "l2"] + [f"m{i}" for i in range(NM)], Ordering.lex)
GENS = CTX.gens()
LV, MV = GENS[:3], GENS[3:]
CONST = CTX.constant
FAC_CACHE = {}


def pdet(M):
    n = len(M)
    if n == 0:
        return CONST(1)
    if n == 1:
        return M[0][0]
    if n == 2:
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    if n == 3:
        return (
            M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
        )
    s = CONST(0)
    for j in range(n):
        if M[0][j] != 0:
            sub = [row[:j] + row[j + 1:] for row in M[1:]]
            term = M[0][j] * pdet(sub)
            s = s + term if j % 2 == 0 else s - term
    return s


def mon_l(a):
    return LV[0] ** a[0] * LV[1] ** a[1] * LV[2] ** a[2]


@lru_cache(maxsize=50000)
def to_pqr(it, k):
    return poly_shift_pqr(it, ESTRATOS[k])


@lru_cache(maxsize=50000)
def direct_sign(it, k):
    vals = to_pqr(it, k).values()
    if not vals:
        return 0
    if min(vals) > 0:
        return 1
    if max(vals) < 0:
        return -1
    return None


def factor_poly(f):
    key = str(f)
    res = FAC_CACHE.get(key)
    if res is None:
        c, fs = f.factor()
        chk = c * CONST(1)
        for g, mult in fs:
            chk = chk * (g ** mult)
        assert chk == f, "Factorization mismatch"
        res = (
            1 if int(c) > 0 else -1,
            [
                (
                    tuple(sorted((tuple(map(int, e))[:3], int(val)) for e, val in g.to_dict().items())),
                    mult,
                )
                for g, mult in fs
            ],
        )
        FAC_CACHE[key] = res
    return res


def eval_sign(f, k, hyp):
    if f == 0:
        return 0
    s, fs = factor_poly(f)
    for it, mult in fs:
        if mult % 2 == 0:
            continue
        q = direct_sign(it, k)
        if q is None:
            q = hyp.get(it)
        assert q in (1, -1), "Unjustified factor sign"
        s *= q
    return s


def check_deduction(f_it, q, proof, hyp_list, k):
    # proof = [h_terms, [M_0_terms, M_1_terms, ...]]
    h_d = {tuple(e): int(c) for e, c in proof[0]}
    Ms = [{tuple(e): int(c) for e, c in M} for M in proof[1]]
    assert h_d and all(c > 0 for c in h_d.values()), "Invalid h in deduction"
    assert all(c > 0 for M in Ms for c in M.values()), "Negative coeff in M_t"
    assert len(Ms) == len(hyp_list), "M_t length mismatch"
    acc = {e: q * c for e, c in _poly_mul_dict(h_d, to_pqr(f_it, k)).items()}
    for M, (ht, qt) in zip(Ms, hyp_list):
        if M:
            prod = _poly_mul_dict(M, to_pqr(ht, k))
            for e, c in prod.items():
                acc[e] = acc.get(e, 0) - qt * c
    assert not acc or min(acc.values()) >= 0, "Deduction identity failed"


def check_case_tree(leaves_hyps):
    assert leaves_hyps, "Empty case tree"
    if len(leaves_hyps) == 1 and not leaves_hyps[0]:
        return
    assert leaves_hyps[0], "Duplicate or premature empty leaf"
    f0 = leaves_hyps[0][0][0]
    assert all(h and h[0][0] == f0 for h in leaves_hyps), "Branching mismatch"
    for q in (1, -1):
        sub = [h[1:] for h in leaves_hyps if h[0][1] == q]
        assert sub, "Missing branch in case tree"
        check_case_tree(sub)


def build_net_data(net):
    m = len(net)
    # H: m rows for K_t > 0, 3 rows for A_i = d_i * v_i, 3 rows for B_i = u_i * v_i
    H = [[CONST(int(i == j)) for j in range(m)] for i in range(m)]
    for i in range(3):
        H.append([(mon_l(RX[r][0]) - 1) * DELTA[r][i] for r in net])
    for i in range(3):
        H.append([(mon_l(RX[r][0]) - LV[i]) * DELTA[r][i] for r in net])
    # J[w][i][j][t]: coeff of k_t in v_i * J(z)_ij (w=0: x=1, w=1: y=lambda)
    J = [[[[CONST(0)] * m for _ in range(3)] for _ in range(3)] for _ in range(2)]
    for t, r in enumerate(net):
        a = RX[r][0]
        for i in range(3):
            for j in range(3):
                if a[j]:
                    ex = list(a)
                    ex[j] -= 1
                    dx = CONST(a[j])
                    dy = a[j] * mon_l(ex)
                else:
                    dx = CONST(0)
                    dy = CONST(0)
                diag = H[m + i][t] if i == j else CONST(0)
                J[0][i][j][t] = dx * DELTA[r][i] * (LV[i] - 1) - diag
                J[1][i][j][t] = dy * DELTA[r][i] * (LV[i] - 1) - diag
    return m, H, J, net


# Independent polynomial arithmetic over dict {(var_tuple): int} for Delta check
def _d_mul(a, b):
    o = {}
    for x, c in a.items():
        for y, d in b.items():
            z = tuple(sorted(x + y))
            o[z] = o.get(z, 0) + c * d
    return {x: c for x, c in o.items() if c}


def _d_add(a, b, sc=1):
    o = dict(a)
    for x, c in b.items():
        o[x] = o.get(x, 0) + sc * c
    return {x: c for x, c in o.items() if c}


def find_deltas_independent(net):
    """Independently compute valid Delta_j weights for net.
    Returns list of (e, other_cols, i0, fi, c_piv, v_t, T, q0, raw_poly_dict).
    """
    no_T, with_T = [], []
    for e in range(3):
        T = [t for t, r in enumerate(net) if sum(RX[r][0]) - RX[r][0][e] >= 2]
        if len(T) > 1:
            continue
        o = [j for j in range(3) if j != e]
        F = []
        for i in range(3):
            row = []
            for j in o:
                q = {(f"d{i}",): -1} if i == j else {}
                for t, r in enumerate(net):
                    if t not in T and RX[r][0][j] == 1 and DELTA[r][i]:
                        q = _d_add(q, {(f"k{t}",) + ("a",) * RX[r][0][e]: DELTA[r][i]})
                row.append(q)
            F.append(row)
        if T:
            vt = DELTA[net[T[0]]]
            i0 = sorted((abs(vt[i]), i) for i in range(3) if vt[i])[0][1]
            c_piv = vt[i0]
        else:
            vt = (0, 0, 0)
            i0 = e
            c_piv = 1
        fi = [i for i in range(3) if i != i0]
        G = [
            [_d_add({x: c_piv * y for x, y in F[i][q].items()}, F[i0][q], -vt[i]) for q in (0, 1)]
            for i in fi
        ]
        De = _d_add(_d_mul(G[0][0], G[1][1]), _d_mul(G[0][1], G[1][0]), -1)
        if not De:
            continue
        signs = {val > 0 for val in De.values()}
        if len(signs) == 1:
            q0 = 1 if True in signs else -1
            entry = (e, tuple(o), i0, tuple(fi), c_piv, vt, tuple(T), q0, De)
            (with_T if T else no_T).append(entry)
    return no_T + with_T


def eval_delta_scaled(da, X, info, z_l):
    m, H, J, net = da
    e, o, i0, fi, c_piv, vt, T, q0, _ = info
    F = []
    for i in range(3):
        row = []
        for j in o:
            q = CONST(0)
            for t, r in enumerate(net):
                if i == j:
                    q = q - X[t] * H[m + i][t]
                if t not in T and RX[r][0][j] == 1 and DELTA[r][i]:
                    q = q + X[t] * (DELTA[r][i] * (LV[i] - 1)) * (z_l ** RX[r][0][e])
            row.append(q)
        F.append(row)
    if T:
        G = [[F[i][q] * (LV[i0] - 1) * c_piv - F[i0][q] * (LV[i] - 1) * vt[i] for q in (0, 1)] for i in fi]
    else:
        G = [F[i] for i in fi]
    return (G[0][0] * G[1][1] - G[0][1] * G[1][0]) * q0


def verify_delta_numerically(net, info):
    """Cross-check that Delta_j(a, d, k) * q0 is strictly positive and equals
    the direct 2x2 Jacobian-of-balances determinant at 20 random positive points."""
    e, o, i0, fi, c_piv, vt, T, q0, De = info
    rng = random.Random(20261226 + sum(net) + e)
    for _ in range(20):
        a = rng.uniform(0.2, 5.0)
        d = [rng.uniform(0.2, 5.0) for _ in range(3)]
        k = [rng.uniform(0.2, 5.0) for _ in range(len(net))]
        # Compute F directly from balance equations f_i(z) wrt z_{o[0]}, z_{o[1]}
        Fnum = [[0.0, 0.0] for _ in range(3)]
        for i in range(3):
            for q, j in enumerate(o):
                val = -d[i] if i == j else 0.0
                for t, r in enumerate(net):
                    if t not in T and RX[r][0][j] == 1:
                        val += k[t] * DELTA[r][i] * (a ** RX[r][0][e])
                Fnum[i][q] = val
        if T:
            Gnum = [
                [c_piv * Fnum[i][q] - vt[i] * Fnum[i0][q] for q in (0, 1)]
                for i in fi
            ]
        else:
            Gnum = [Fnum[i] for i in fi]
        det_num = Gnum[0][0] * Gnum[1][1] - Gnum[0][1] * Gnum[1][0]
        # Evaluate raw polynomial De
        val_poly = 0.0
        for mono, coef in De.items():
            term = float(coef)
            for name in mono:
                if name == "a":
                    term *= a
                elif name.startswith("d"):
                    term *= d[int(name[1:])]
                else:
                    term *= k[int(name[1:])]
            val_poly += term
        assert abs(det_num - val_poly) <= 1e-9 * max(1.0, abs(det_num)), "Delta numeric mismatch"
        assert q0 * det_num > 0.0, "Delta NOT strictly positive!"


def combine_with_weight(da, k, w, X, dt):
    R = ESTRATOS[k]
    s = [1 if max(R[h][i] for h in range(3)) > 0 else -1 for i in range(3)]
    m, H, J, net = da
    e0, e1, e2, c = w
    if c >= 10:
        dlist = find_deltas_independent(net)
        idx = c - 10
        assert 0 <= idx < len(dlist), "Invalid Delta weight index"
        info = dlist[idx]
        verify_delta_numerically(net, info)
        q_mult = 1
        for i in info[3]:
            q_mult *= s[i]
        assert all(abs(y) <= 2 for y in (e0, e1, e2)), "Delta exponent out of range"
        ep = (max(e0, 0), max(e1, 0), max(e2, 0))
        en = (max(-e0, 0), max(-e1, 0), max(-e2, 0))
        wx = eval_delta_scaled(da, X, info, CONST(1))
        wy = eval_delta_scaled(da, X, info, LV[info[0]])
        return (wx * mon_l(ep) * dt[0] + wy * mon_l(en) * dt[1]) * q_mult, True

    assert -3 <= c < 3 and all(abs(y) <= 1 for y in (e0, e1, e2)), "Weight out of range"
    P = mon_l((max(e0, 0), max(e1, 0), max(e2, 0)))
    Q = mon_l((max(-e0, 0), max(-e1, 0), max(-e2, 0)))
    if c == -2:
        assert (e0, e1, e2) == (0, 0, 0)
        return dt[0], False
    if c == -3:
        assert (e0, e1, e2) == (0, 0, 0)
        return dt[1], False
    if c >= 0:
        sc = s[c]
        W = [CONST(0), CONST(0)]
        for t, r in enumerate(net):
            g = DELTA[r][c] if (DELTA[r][c] > 0 and RX[r][0][c] == 0) else 0
            assert g >= 0
            W[0] = W[0] + X[t] * (H[m + 3 + c][t] + g * (LV[c] - 1)) * sc
            W[1] = W[1] + X[t] * (H[m + 3 + c][t] + g * (LV[c] - 1) * mon_l(RX[r][0])) * sc
        P = P * W[1]
        Q = Q * W[0] * LV[c]
    return P * dt[0] + Q * dt[1], False


def verify_leaf(da, k, tag, C, w, hyp):
    m, H, J, net = da
    R = ESTRATOS[k]
    s = []
    for i in range(3):
        col = [R[h][i] for h in range(3)]
        assert any(col) and (min(col) >= 0 or max(col) <= 0)
        s.append(1 if max(col) > 0 else -1)
    assert len(set(C)) == m + 1, "C must have m+1 distinct forms"
    cs = [1 if a < m else s[(a - m) % 3] for a in C]
    al = []
    for t, a in enumerate(C):
        sub = [H[b] for b in C if b != a]
        sgn_m = eval_sign(pdet(sub) * ((-1) ** t), k, hyp)
        al.append(sgn_m * cs[t])
    assert any(al), "Degenerate relation (all alpha == 0)"
    Ip = [t for t in range(m + 1) if al[t] > 0]
    Jn = [t for t in range(m + 1) if al[t] < 0]
    Zz = [t for t in range(m + 1) if al[t] == 0]
    if tag == "inf":
        assert not Ip or not Jn, "False infeasibility claim"
        return False, False
    assert tag == "ok" and Ip and Jn, "Invalid leaf tag or signs"
    X = [CONST(0)] * m
    rays = [(i, j) for i in Ip for j in Jn] + [(Ip[0], t) for t in Zz]
    assert len(rays) <= NM, "Too many rays for polynomial context"
    for p_idx, (i, j) in enumerate(rays):
        M = [H[a] for t, a in enumerate(C) if t not in (i, j)]
        g = [pdet([row[:col] + row[col + 1:] for row in M]) * ((-1) ** col) for col in range(m)]
        gcd_g = CONST(0)
        for x in g:
            gcd_g = gcd_g.gcd(x)
        g = [x if x == 0 else x // gcd_g for x in g]
        for row in M:
            assert sum((x * y for x, y in zip(row, g)), CONST(0)) == 0, "Ray not in kernel"
        o = eval_sign(sum((x * y for x, y in zip(H[C[j]], g)), CONST(0)), k, hyp)
        assert o in (1, -1), "Zero ray projection"
        factor_p = o * cs[j]
        X = [x + y * factor_p * MV[p_idx] for x, y in zip(X, g)]
    dt = [
        pdet([[sum((c * x for c, x in zip(J[q_idx][i][j], X)), CONST(0)) for j in range(3)] for i in range(3)])
        for q_idx in range(2)
    ]
    F, used_delta = combine_with_weight(da, k, w, X, dt)
    if F == 0:
        return True, used_delta  # F identically 0 >= 0 (track separately!)
    target_sign = s[0] * s[1] * s[2]
    coeffs = {}
    for e, c in F.to_dict().items():
        e = tuple(map(int, e))
        coeffs.setdefault(e[3:], {})[e[:3] + (0,) * NM] = int(c)
    for d in coeffs.values():
        assert eval_sign(CTX.from_dict(d), k, hyp) == target_sign, "Negative coefficient in F"
    return False, used_delta


# Worker globals (initialized per pool)
_R4 = None
_WEIGHTS_BY_REG = None


def _init_worker(r4, wbr):
    global _R4, _WEIGHTS_BY_REG
    _R4 = r4
    _WEIGHTS_BY_REG = wbr


def _verify_one(line):
    cid, ce = json.loads(line)
    if cid not in _R4:
        return cid, "ERROR: id not in redes4.txt", 0, 0, 0
    net = _R4[cid]
    # Trap 1: constant/inert species
    if any(not any(DELTA[r][e] for r in net) for e in range(3)):
        return cid, "ERROR: constant/inert species", 0, 0, 0
    # Trap 2: autonomous species whose reduced 2-species net is bistable
    auts = autonomous_species(net)
    for e in auts:
        if is_2sp_bistable(reduce_2sp(net, e)):
            return cid, f"ERROR: autonomous species {e} has bistable 2sp reduction", 0, 0, 0
    mapa = {(frozenset(n), k): (n, h) for n, k, h in ce}
    vis = set()
    leaves = 0
    zero_F = 0
    delta_leaves = 0
    try:
        for q in PERM_RX:
            s = frozenset(q[r] for r in net)
            if s in vis:
                continue
            vis.add(s)
            mk = sum(1 << r for r in s)
            da_cache = {}
            for k in range(20):
                if any((mk & ~S) == 0 for S in _WEIGHTS_BY_REG[k]):
                    continue
                assert (s, k) in mapa, f"missing cone {k}"
                n, h = mapa[(s, k)]
                n_t = tuple(n)
                if n_t not in da_cache:
                    da_cache[n_t] = build_net_data(n_t)
                tf = lambda it: tuple((tuple(e), int(c)) for e, c in it)
                check_case_tree([[(tf(it), int(qv)) for it, qv in leaf[2]] for leaf in h])
                for z, Cw, asu, der in h:
                    C, w = Cw
                    hyp_list = [(tf(it), int(qv)) for it, qv in asu]
                    hyp = dict(hyp_list)
                    for it, qv, pr in der:
                        fit = tf(it)
                        check_deduction(fit, int(qv), pr, hyp_list, k)
                        hyp[fit] = int(qv)
                    w_t = tuple(w) if w else (0, 0, 0, -1)
                    zf, ud = verify_leaf(da_cache[n_t], k, z, tuple(C), w_t, hyp)
                    leaves += 1
                    zero_F += int(zf)
                    delta_leaves += int(ud)
        if leaves == 0:
            assert auts, "empty certificate (0 leaves) with NO autonomous species"
    except AssertionError as ex:
        return cid, f"ERROR: {ex}", leaves, zero_F, delta_leaves
    if len(FAC_CACHE) > 100000:
        FAC_CACHE.clear()
    return cid, "OK", leaves, zero_F, delta_leaves


def main():
    t0 = time.time()
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    limit = int(sys.argv[2]) if len(sys.argv) > 2 else 0

    print("Step A: Verifying 20 open cones and all 577 weights in catalog/pesos.json...")
    wbr, w_ok = verify_open_cones_and_weights()
    print(f"  OK: {w_ok}/577 open-cone weights verified symbolically; 5000/5000 random log(l) covered mod S3 & inversion ({time.time()-t0:.2f}s)")

    r4 = {}
    with open(os.path.join(CAT, "redes4.txt")) as f:
        for line in f:
            parts = list(map(int, line.split()))
            r4[parts[0]] = tuple(parts[1:])

    with gzip.open(os.path.join(CAT, "conos4.jsonl.gz"), "rt") as f:
        lines = f.readlines()
    total_in = len(lines)
    if limit > 0:
        lines = lines[:limit]
    print(f"Step B: Verifying {len(lines)} of {total_in} certificates from catalog/conos4.jsonl.gz using {procs} procs...", flush=True)

    seen_ids = set()
    dups = 0
    errors = Counter()
    err_samples = []
    ok_count = 0
    total_leaves = 0
    zero_F_total = 0
    delta_total = 0
    empty_ok = 0
    done = 0

    with Pool(procs, initializer=_init_worker, initargs=(r4, wbr)) as pool:
        for cid, status, lv, zf, dl in pool.imap_unordered(_verify_one, lines, chunksize=32):
            done += 1
            if cid in seen_ids:
                dups += 1
            seen_ids.add(cid)
            if status == "OK":
                ok_count += 1
                total_leaves += lv
                zero_F_total += zf
                delta_total += dl
                if lv == 0:
                    empty_ok += 1
            else:
                errors[status] += 1
                if len(err_samples) < 10:
                    err_samples.append((cid, status))
            if done % 2000 == 0 or done == len(lines):
                print(f"    progress: {done}/{len(lines)} ({ok_count} OK, {sum(errors.values())} err, {time.time()-t0:.1f}s)", flush=True)

    dt = time.time() - t0
    print(f"BALANCE audit_conos4: entran={len(lines)} | salen_OK={ok_count} | duplicados={dups} | errores={dict(errors)}")
    assert dups == 0, f"Duplicate IDs: {dups}"
    assert ok_count + sum(errors.values()) == len(lines)
    print(f"  leaves={total_leaves} | empty_ok(0_leaves_with_aut)={empty_ok} | F_identically_zero={zero_F_total} | delta_leaves_verified={delta_total} | elapsed={dt:.2f}s")
    if err_samples:
        print("  ERROR SAMPLES:", err_samples)
        sys.exit(1)


if __name__ == "__main__":
    main()
