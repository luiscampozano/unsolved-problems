#!/usr/bin/env python3
"""Independent audit of the 227 networks in conos3.jsonl NOT covered by weights
on the 9 boundary face strata where some lambda_i == 1.
Also checks whether the paper's proof/scripts justify excluding lambda_i == 1.
"""
import itertools
import json
import os
import numpy as np
from scipy.optimize import linprog, minimize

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


def feasible_K(net, l, tol=1e-12):
    """Check if there exists K > 0 with sA_i = d_i(l_i-1), sB_i = u_i(l_i-1) for u,d > 0.
    If l_i == 1, requires sA_i == 0 and sB_i == 0."""
    m = len(net)
    def mono(z, c):
        return (z[0] ** c[0]) * (z[1] ** c[1]) * (z[2] ** c[2])
    A_eq = []
    b_eq = []
    A_ub = []
    b_ub = []
    for i in range(3):
        a_row = [DL[r][i] * (mono(l, RX[r][0]) - 1.0) for r in net]
        b_row = [DL[r][i] * (mono(l, RX[r][0]) - l[i]) for r in net]
        if abs(l[i] - 1.0) < 1e-12:
            A_eq.append(a_row); b_eq.append(0.0)
            A_eq.append(b_row); b_eq.append(0.0)
        else:
            sg = 1.0 if l[i] > 1.0 else -1.0
            A_ub.append([-sg * v for v in a_row]); b_ub.append(-1.0)
            A_ub.append([-sg * v for v in b_row]); b_ub.append(-1.0)
    # K_r >= 1 (by scaling homogeneity, K > 0 iff K >= 1)
    bounds = [(1.0, None)] * m
    res = linprog(
        c=[0.0] * m,
        A_ub=A_ub if A_ub else None,
        b_ub=b_ub if b_ub else None,
        A_eq=A_eq if A_eq else None,
        b_eq=b_eq if b_eq else None,
        bounds=bounds,
        method="highs",
    )
    return res.success, res.x


def eval_bads(net, l, K):
    def mono(z, c):
        return (z[0] ** c[0]) * (z[1] ** c[1]) * (z[2] ** c[2])
    def dmono(z, c, j):
        if c[j] == 0:
            return 0.0
        val = float(c[j])
        for i in range(3):
            e = c[i] - (1 if i == j else 0)
            if e > 0:
                val *= z[i] ** e
        return val
    # solve d_i for l_i != 1; for l_i == 1 pick large d_i
    S = [sum(K[t] * DL[r][i] for t, r in enumerate(net)) for i in range(3)]
    d = [0.0] * 3
    u = [0.0] * 3
    for i in range(3):
        if abs(l[i] - 1.0) < 1e-12:
            d[i] = abs(S[i]) + 10.0
            u[i] = d[i] - S[i]
        else:
            a_i = sum(K[t] * DL[r][i] * (mono(l, RX[r][0]) - 1.0) for t, r in enumerate(net))
            b_i = sum(K[t] * DL[r][i] * (mono(l, RX[r][0]) - l[i]) for t, r in enumerate(net))
            d[i] = a_i / (l[i] - 1.0)
            u[i] = b_i / (l[i] - 1.0)
    def jac(z):
        J = np.zeros((3, 3))
        for i in range(3):
            J[i, i] = -d[i]
            for j in range(3):
                J[i, j] += sum(K[t] * dmono(z, RX[r][0], j) * DL[r][i] for t, r in enumerate(net))
        return J
    Jx = jac([1.0, 1.0, 1.0])
    Jy = jac(l)
    return u, d, np.linalg.det(Jx), np.linalg.det(Jy), Jx, Jy


def hurwitz_3x3(J):
    a1 = -np.trace(J)
    a2 = (
        (J[0, 0] * J[1, 1] - J[0, 1] * J[1, 0])
        + (J[0, 0] * J[2, 2] - J[0, 2] * J[2, 0])
        + (J[1, 1] * J[2, 2] - J[1, 2] * J[2, 1])
    )
    a3 = -np.linalg.det(J)
    return min(a1, a2, a3, a1 * a2 - a3)


def active_rays(R):
    return [row for row in R if any(x != 0 for x in row)]


# Classify each uncovered (cid, net_perm, k) on the 9 face strata:
# Can sA_e=0, sB_e=0 have a solution with K>0 and s_i A_i > 0, s_i B_i > 0?
feasible_face_pairs = []
bistable_hits = []
neg_det_hits = []
rng = np.random.default_rng(12345)
seen_pairs = set()

for cid in conos3_ids:
    net0 = redes3[cid - 1]["r"]
    for p in P_RX:
        net = tuple(sorted(p[r] for r in net0))
        mk = sum(1 << r for r in net)
        for k in face_strata:
            if any((mk & ~S) == 0 for S in W_by_region[k]):
                continue
            if (cid, net, k) in seen_pairs:
                continue
            seen_pairs.add((cid, net, k))
            R = EST[k]
            ar = active_rays(R)
            # Sample random positive coefficients for active rays
            found_feas = False
            found_neg = False
            found_bist = False
            for trial in range(15):
                cs = np.exp(rng.uniform(-2.0, 2.0, size=len(ar)))
                l = [np.exp(sum(cs[h] * ar[h][i] for h in range(len(ar)))) for i in range(3)]
                # snap exact 1s
                for i in range(3):
                    if all(ar[h][i] == 0 for h in range(len(ar))):
                        l[i] = 1.0
                ok, K = feasible_K(net, l)
                if ok:
                    found_feas = True
                    # Check if det J(x) < 0 and det J(y) < 0 is achievable
                    # For K on the face, also test with huge d_e and with small d_e
                    u, d, dx, dy, Jx, Jy = eval_bads(net, l, K)
                    if dx < 0 and dy < 0:
                        found_neg = True
                        if hurwitz_3x3(Jx) > 0 and hurwitz_3x3(Jy) > 0:
                            found_bist = True
                    break
            if found_feas:
                # Find which species has l_i == 1
                eq_sp = [i for i in range(3) if all(ar[h][i] == 0 for h in range(len(ar)))]
                feasible_face_pairs.append((cid, redes3[cid - 1]["red"], k, eq_sp, net, found_neg, found_bist))
                if found_neg:
                    neg_det_hits.append((cid, redes3[cid - 1]["red"], k, eq_sp, net))
                if found_bist:
                    bistable_hits.append((cid, redes3[cid - 1]["red"], k, eq_sp, net))

print(f"[INFO] Total uncovered (cid, perm, face) checked: {len(seen_pairs)}")
print(f"[INFO] Feasible (sA_e=sB_e=0 has K>0, u>0, d>0) pairs: {len(feasible_face_pairs)}")
print(f"[INFO] Of those, distinct cid: {len({x[0] for x in feasible_face_pairs})}")
print(f"[INFO] Random trial hit det<0 & det<0: {len(neg_det_hits)}, full Hurwitz: {len(bistable_hits)}")
for row in feasible_face_pairs[:15]:
    print("  FEAS:", row[:4], "neg=", row[5], "bist=", row[6])

# Check specifically: for the feasible_face_pairs, is species e non-autonomous AND
# can we perturb l_e off 1 (wait: Bad.push)? Check if (J(x)^-1)_ee == (J(y)^-1)_ee!
# More importantly, search with random K in the feasible subspace for neg_det_hits!
print("\n[SEARCH] Trying random K in the exact feasible subspace (up to 40 trials per distinct cid/face)...")
uniq_feas = {}
for row in feasible_face_pairs:
    key = (row[0], row[2], tuple(row[3]))
    if key not in uniq_feas:
        uniq_feas[key] = row

def find_extreme_ray_neg_det(net, eq_sp, ar):
    """For a 3-reaction network with one eq species e, sA_e=0 and sB_e=0 are 2 equations in 3 unknowns K!
    So K is UNIQUE up to scaling! Check its sign and det J(x), det J(y) for arbitrary large d_e!"""
    if len(eq_sp) != 1 or len(net) != 3:
        return None
    e = eq_sp[0]
    for _ in range(30):
        cs = np.exp(rng.uniform(-2.5, 2.5, size=len(ar)))
        l = [np.exp(sum(cs[h] * ar[h][i] for h in range(len(ar)))) for i in range(3)]
        l[e] = 1.0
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
        M = np.array([
            [DL[r][e] * (mono(l, RX[r][0]) - 1.0) for r in net],
            [DL[r][e] * (mono(l, RX[r][0]) - 1.0) for r in net],  # wait: sB_e == sA_e when l[e]==1!!
        ])
        # WAIT: when l[e] == 1, sB_e == sA_e! So it's only ONE equation in 3 unknowns!
        row_e = M[0]
        if np.max(np.abs(row_e)) < 1e-12:
            continue
        # Sample random positive K on the hyperplane row_e · K = 0
        pos_idx = [t for t, v in enumerate(row_e) if v > 1e-12]
        neg_idx = [t for t, v in enumerate(row_e) if v < -1e-12]
        zero_idx = [t for t, v in enumerate(row_e) if abs(v) <= 1e-12]
        if not pos_idx or not neg_idx:
            continue
        for _ in range(20):
            K = np.zeros(3)
            for t in zero_idx:
                K[t] = np.exp(rng.uniform(-2, 2))
            for t in pos_idx:
                K[t] = np.exp(rng.uniform(-2, 2))
            s_pos = sum(K[t] * row_e[t] for t in pos_idx)
            wts = rng.uniform(0.1, 1.0, size=len(neg_idx))
            wts /= wts.sum()
            for idx_j, t in enumerate(neg_idx):
                K[t] = (s_pos * wts[idx_j]) / (-row_e[t])
            # Check other 2 species u, d > 0
            u = [0.0] * 3
            d = [0.0] * 3
            ok = True
            for i in range(3):
                if i == e:
                    continue
                a_i = sum(K[t] * DL[r][i] * (mono(l, RX[r][0]) - 1.0) for t, r in enumerate(net))
                b_i = sum(K[t] * DL[r][i] * (mono(l, RX[r][0]) - l[i]) for t, r in enumerate(net))
                d[i] = a_i / (l[i] - 1.0)
                u[i] = b_i / (l[i] - 1.0)
                if d[i] <= 0 or u[i] <= 0:
                    ok = False
                    break
            if not ok:
                continue
            S_e = sum(K[t] * DL[r][e] for t, r in enumerate(net))
            # Check for several values of d_e > max(0, S_e)
            for extra in (0.01, 0.5, 5.0, 100.0):
                d[e] = max(0.0, S_e) + extra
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
                if dx < 0 and dy < 0:
                    hx, hy = hurwitz_3x3(Jx), hurwitz_3x3(Jy)
                    return (l, K, u, d, dx, dy, hx, hy)
    return None

found_neg_face = []
found_bist_face = []
for key, row in sorted(uniq_feas.items()):
    cid, red, k, eq_sp, net, _, _ = row
    ar = active_rays(EST[k])
    hit = find_extreme_ray_neg_det(net, eq_sp, ar)
    if hit is not None:
        l, K, u, d, dx, dy, hx, hy = hit
        found_neg_face.append((cid, red, k, eq_sp, dx, dy, hx, hy))
        if hx > 0 and hy > 0:
            found_bist_face.append((cid, red, k, eq_sp, l, K, u, d))

print(f"[RESULT] On boundary faces (l_e=1): found det<0 & det<0 in {len(found_neg_face)} distinct (cid, face) pairs!")
print(f"[RESULT] Full Hurwitz bistable found on face l_e=1: {len(found_bist_face)}!")
for row in found_neg_face[:10]:
    print("  NEG DET:", row[:4], f"dx={row[4]:.3g} dy={row[5]:.3g} hx={row[6]:.3g} hy={row[7]:.3g}")
for row in found_bist_face[:10]:
    print("  BISTABLE ON FACE!!:", row[:4], "l=", row[4], "K=", row[5], "u=", row[6], "d=", row[7])
