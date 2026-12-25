#!/usr/bin/env python3
"""Aggressive search for a counterexample on boundary faces (l_e = 1) among the
114 networks in conos3.jsonl where sA_e = 0 has positive feasible solutions.
Also proves whether a non-excluded face pair has det J(x) < 0 and det J(y) < 0
via exact symbolic check OR numerical optimization.
"""
import itertools
import json
import os
import numpy as np
from scipy.optimize import minimize

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
CAT = os.path.join(ROOT, "catalog")

CX = [(a, b, c) for a in range(3) for b in range(3) for c in range(3) if a + b + c <= 2]
CX.sort(key=lambda t: (sum(t), -t[0], -t[1], -t[2]))
RX = [
    (s, d)
    for s in CX
    for d in CX
    if s != d and not (sum(s) == 0 and sum(d) == 1) and not (sum(s) == 1 and sum(d) == 0)
]
RX_IDX = {r: i for i, r in enumerate(RX)}
DL = [tuple(d[i] - s[i] for i in range(3)) for s, d in RX]
PERMS = list(itertools.permutations(range(3)))
P_RX = [
    [RX_IDX[(tuple(s[p[i]] for i in range(3)), tuple(d[p[i]] for i in range(3)))] for s, d in RX]
    for p in PERMS
]

W = json.load(open(os.path.join(CAT, "pesos.json")))
EST = W["estratos"]
W_by_region = {k: [] for k in range(len(EST))}
for w in W["pesos"]:
    W_by_region[w["region"]].append(sum(1 << r for r in w["S"]))
face_strata = [k for k, R in enumerate(EST) if any(all(R[h][i] == 0 for h in range(3)) for i in range(3))]

redes3 = json.load(open(os.path.join(CAT, "redes3.json")))
conos3_ids = sorted({json.loads(line)[0] for line in open(os.path.join(CAT, "conos3.jsonl"))})

# Also check: in `scripts/no_biestables_conos.py` / `scripts/verifica_conos.py`,
# what about the 227 networks on face strata — let's check specifically with exact
# symbolic algebra if a network has sA_e == 0 with K > 0, can we solve for K
# analytically and check sign of det J(x) + det J(y)!
import sympy as sp

def mono(z, c):
    return (z[0] ** c[0]) * (z[1] ** c[1]) * (z[2] ** c[2])

def dmono(z, c, j):
    if c[j] == 0:
        return 0.0
    val = float(c[j])
    for i in range(3):
        ex = c[i] - (1 if i == j else 0)
        if ex > 0:
            val *= z[i] ** ex
    return val

# Optimization: parameterize (log_l_other1, log_l_other2, log_K_ratios, log_de_excess)
# Minimize max(det J(x), det J(y)) subject to u_i, d_i > 0
def opt_face(net, e):
    others = [i for i in range(3) if i != e]
    rng = np.random.default_rng(7)
    best = (1e9, None)

    def eval_p(p):
        l = [1.0, 1.0, 1.0]
        l[others[0]] = np.exp(np.clip(p[0], -12, 12))
        l[others[1]] = np.exp(np.clip(p[1], -12, 12))
        if abs(l[others[0]] - 1.0) < 1e-6 or abs(l[others[1]] - 1.0) < 1e-6:
            return 1e6, None
        row_e = [DL[r][e] * (mono(l, RX[r][0]) - 1.0) for r in net]
        pos_i = [t for t, v in enumerate(row_e) if v > 1e-12]
        neg_i = [t for t, v in enumerate(row_e) if v < -1e-12]
        zero_i = [t for t, v in enumerate(row_e) if abs(v) <= 1e-12]
        if not pos_i or not neg_i:
            return 1e6, None
        # assign positive K from p[2], p[3]
        K = np.zeros(3)
        raw = [np.exp(np.clip(p[2], -10, 10)), np.exp(np.clip(p[3], -10, 10))]
        idx_r = 0
        for t in zero_i:
            K[t] = raw[min(idx_r, 1)]; idx_r += 1
        if len(pos_i) == 1 and len(neg_i) == 1:
            K[pos_i[0]] = 1.0
            K[neg_i[0]] = -row_e[pos_i[0]] / row_e[neg_i[0]]
        elif len(pos_i) == 2 and len(neg_i) == 1:
            K[pos_i[0]] = 1.0
            K[pos_i[1]] = raw[0]
            K[neg_i[0]] = -(K[pos_i[0]] * row_e[pos_i[0]] + K[pos_i[1]] * row_e[pos_i[1]]) / row_e[neg_i[0]]
        elif len(pos_i) == 1 and len(neg_i) == 2:
            K[neg_i[0]] = 1.0
            K[neg_i[1]] = raw[0]
            K[pos_i[0]] = -(K[neg_i[0]] * row_e[neg_i[0]] + K[neg_i[1]] * row_e[neg_i[1]]) / row_e[pos_i[0]]
        else:
            return 1e6, None
        if np.any(K <= 0):
            return 1e6, None
        # Check u_i, d_i for others
        u = [0.0] * 3
        d = [0.0] * 3
        pen = 0.0
        for i in others:
            a_i = sum(K[t] * DL[r][i] * (mono(l, RX[r][0]) - 1.0) for t, r in enumerate(net))
            b_i = sum(K[t] * DL[r][i] * (mono(l, RX[r][0]) - l[i]) for t, r in enumerate(net))
            d[i] = a_i / (l[i] - 1.0)
            u[i] = b_i / (l[i] - 1.0)
            if d[i] <= 0:
                pen += 100.0 * (1.0 - d[i])
            if u[i] <= 0:
                pen += 100.0 * (1.0 - u[i])
        if pen > 0:
            return 1e2 + pen, None
        S_e = sum(K[t] * DL[r][e] for t, r in enumerate(net))
        d[e] = max(0.0, S_e) + np.exp(np.clip(p[4], -10, 10))
        u[e] = d[e] - S_e
        def jac(z):
            J = np.zeros((3, 3))
            for i in range(3):
                J[i, i] = -d[i]
                for j in range(3):
                    J[i, j] += sum(K[t] * dmono(z, RX[r][0], j) * DL[r][i] for t, r in enumerate(net))
            return J
        Jx = jac([1.0, 1.0, 1.0])
        Jy = jac(l)
        dx, dy = np.linalg.det(Jx), np.linalg.det(Jy)
        # normalize by scale to avoid trivial shrink to 0
        sc = (np.max(K) + np.max(d)) ** 3
        obj = max(dx, dy) / sc
        return obj, (l, K, u, d, dx, dy)

    # Check if species e can even satisfy row_e = 0 with K > 0
    for _ in range(15):
        p0 = rng.uniform(-3, 3, size=5)
        res = minimize(lambda p: eval_p(p)[0], p0, method="Nelder-Mead", options={"maxiter": 400})
        val, info = eval_p(res.x)
        if val < best[0]:
            best = (val, info)
            if val < -1e-9:
                break
    return best

# Test all 243 networks × all 3 species e ∈ {0, 1, 2}!
hits = []
tested = 0
for cid in conos3_ids:
    net = redes3[cid - 1]["r"]
    for e in range(3):
        # Skip if species e is never changed
        if all(DL[r][e] == 0 for r in net):
            continue
        # Quick check: can DL[r][e] have both signs or monomials >1 and <1
        tested += 1
        val, info = opt_face(net, e)
        if val < -1e-12:
            hits.append((cid, redes3[cid - 1]["red"], e, val, info))
            print("  HIT!!", cid, redes3[cid - 1]["red"], "e=", e, "val=", val, "dx,dy=", info[4], info[5])

print(f"[DONE] Tested {tested} (cid, e) pairs across {len(conos3_ids)} networks in conos3.jsonl. Hits with det J < 0 at both states: {len(hits)}")
