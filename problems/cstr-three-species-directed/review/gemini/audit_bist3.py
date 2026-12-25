#!/usr/bin/env python3
"""Independent audit of Claim E (minimal bistable 3-reaction networks).
Imports NOTHING from scripts/. Uses only stdlib + sympy + python-flint.
"""
import itertools
import json
import os
from collections import Counter
from fractions import Fraction as F
from math import comb

import sympy as sp
from flint import Ordering, fmpz_mpoly_ctx

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
CAT = os.path.join(ROOT, "catalog")

# ---------------------------------------------------------------------------
# 1. Independent definition of complexes, 84 reactions, S3 permutations
# ---------------------------------------------------------------------------
CX = [(a, b, c) for a in range(3) for b in range(3) for c in range(3) if a + b + c <= 2]
assert len(CX) == 10
# Match canonical Lean/Table order by sorting by (size, -a, -b, -c)
CX.sort(key=lambda t: (sum(t), -t[0], -t[1], -t[2]))
RX = []
for src in CX:
    for dst in CX:
        if src == dst:
            continue
        if (sum(src) == 0 and sum(dst) == 1) or (sum(src) == 1 and sum(dst) == 0):
            continue
        RX.append((src, dst))
assert len(RX) == 84, len(RX)
RX_IDX = {r: i for i, r in enumerate(RX)}
DL = [tuple(dst[i] - src[i] for i in range(3)) for src, dst in RX]

PERMS = list(itertools.permutations(range(3)))
P_RX = []
for p in PERMS:
    mp = []
    for src, dst in RX:
        s2 = tuple(src[p[i]] for i in range(3))
        d2 = tuple(dst[p[i]] for i in range(3))
        mp.append(RX_IDX[(s2, d2)])
    P_RX.append(mp)


def canon(net):
    return min(tuple(sorted(mp[r] for r in net)) for mp in P_RX)


def orbit(net):
    return {frozenset(mp[r] for r in net) for mp in P_RX}


def fmt_cx(c):
    names = ["A", "B", "C"]
    parts = []
    for n, k in zip(names, c):
        if k == 1:
            parts.append(n)
        elif k > 1:
            parts.append(f"{k}{n}")
    return "+".join(parts) if parts else "0"


def fmt_rx(r):
    a, b = RX[r]
    return f"{fmt_cx(a)} -> {fmt_cx(b)}"


# ---------------------------------------------------------------------------
# 2. Verify catalog/atomos.json reaction ordering matches our RX
# ---------------------------------------------------------------------------
atoms = json.load(open(os.path.join(CAT, "atomos.json")))
bist_atoms = json.load(open(os.path.join(CAT, "biestables.json")))
bist_atom_ids = {x["id"] for x in bist_atoms}
assert len(atoms) == 1292
assert len(bist_atoms) == 352

# Quick sanity check on atom 1 (id=1) and atom 113 (id=113)
a113 = next(a for a in atoms if a["id"] == 113)
assert sorted(a113["r"]) == [8, 46, 66], a113
assert [fmt_rx(r) for r in a113["r"]] == ["A -> 2A", "A+B -> B+C", "B+C -> 0"], [fmt_rx(r) for r in a113["r"]]
print("[OK] Reaction table matches Lean/Table order (84 reactions, atom 113 verified).")

# ---------------------------------------------------------------------------
# 3. Exact Routh-Hurwitz & steady-state checker
# ---------------------------------------------------------------------------
def mono_val(z, c):
    return (z[0] ** c[0]) * (z[1] ** c[1]) * (z[2] ** c[2])


def dmono_val(z, c, j):
    if c[j] == 0:
        return F(0)
    res = F(c[j])
    for i in range(3):
        exp = c[i] - (1 if i == j else 0)
        if exp > 0:
            res *= z[i] ** exp
    return res


def check_hurwitz_3x3(J):
    # char poly: w^3 + a1 w^2 + a2 w + a3
    a1 = -(J[0][0] + J[1][1] + J[2][2])
    a2 = (
        (J[0][0] * J[1][1] - J[0][1] * J[1][0])
        + (J[0][0] * J[2][2] - J[0][2] * J[2][0])
        + (J[1][1] * J[2][2] - J[1][2] * J[2][1])
    )
    det = (
        J[0][0] * (J[1][1] * J[2][2] - J[1][2] * J[2][1])
        - J[0][1] * (J[1][0] * J[2][2] - J[1][2] * J[2][0])
        + J[0][2] * (J[1][0] * J[2][1] - J[1][1] * J[2][0])
    )
    a3 = -det
    return a1 > 0 and a2 > 0 and a3 > 0 and a1 * a2 > a3


def check_bist_witness(net, w):
    y = [F(s) for s in w["y"]]
    k = [F(s) for s in w["k"]]
    u = [F(s) for s in w["u"]]
    d = [F(s) for s in w["d"]]
    x = [F(1), F(1), F(1)]
    if any(v <= 0 for v in y + k + u + d):
        return False, "nonpositive param"
    if y == x:
        return False, "y == x"
    if len(k) != len(net):
        return False, "len(k) != len(net)"
    for label, z in [("x", x), ("y", y)]:
        for i in range(3):
            val = u[i] - d[i] * z[i] + sum(kr * mono_val(z, RX[r][0]) * DL[r][i] for kr, r in zip(k, net))
            if val != 0:
                return False, f"balance failed at {label}[{i}] = {val}"
        J = [
            [
                (-d[i] if i == j else F(0)) + sum(kr * dmono_val(z, RX[r][0], j) * DL[r][i] for kr, r in zip(k, net))
                for j in range(3)
            ]
            for i in range(3)
        ]
        if not check_hurwitz_3x3(J):
            return False, f"Hurwitz failed at {label}"
    return True, "ok"


# Check all 352 bistable atom witnesses
bad_atoms = []
for w in bist_atoms:
    net = next(a["r"] for a in atoms if a["id"] == w["id"])
    ok, msg = check_bist_witness(net, w)
    if not ok:
        bad_atoms.append((w["id"], msg))
print(f"[CHECK] 352 bistable atoms exact Routh-Hurwitz: {len(bist_atoms) - len(bad_atoms)}/{len(bist_atoms)} ok, bad={bad_atoms}")

# ---------------------------------------------------------------------------
# 4. Reconstruct all 3-reaction networks containing only non-bistable 2-rx atoms
# ---------------------------------------------------------------------------
two_rx_atoms = [a for a in atoms if len(a["r"]) == 2]
assert len(two_rx_atoms) == 22
bist2_orbits = set().union(*[orbit(a["r"]) for a in two_rx_atoms if a["id"] in bist_atom_ids])
all_atom_canons = {canon(a["r"]) for a in atoms}

cand_set = set()
for a in two_rx_atoms:
    if a["id"] in bist_atom_ids:
        continue
    for r in range(84):
        if r in a["r"]:
            continue
        net = tuple(sorted(a["r"] + [r]))
        cand_set.add(canon(net))

filtered = sorted(n for n in cand_set if not any(b <= set(n) for b in bist2_orbits))
assert not (all_atom_canons & set(filtered))
one_src = [n for n in filtered if len({RX[r][0] for r in n if sum(RX[r][0]) == 2}) <= 1]
multi_src = [n for n in filtered if len({RX[r][0] for r in n if sum(RX[r][0]) == 2}) > 1]
print(f"[CHECK] 3-rx networks w/ only non-bistable 2-rx atoms: total={len(filtered)}, one_src={len(one_src)}, multi_src={len(multi_src)}")

redes3 = json.load(open(os.path.join(CAT, "redes3.json")))
assert len(redes3) == len(multi_src)
for idx, (entry, net) in enumerate(zip(redes3, multi_src), start=1):
    assert entry["id"] == idx and tuple(entry["r"]) == net
print("[OK] catalog/redes3.json matches our independently reconstructed 892 networks 1-to-1.")

# Verify all 173 bistable witnesses in biestables3.json
bist3 = json.load(open(os.path.join(CAT, "biestables3.json")))
bist3_map = {x["id"]: x for x in bist3}
bad_b3 = []
for entry in redes3:
    if entry["id"] in bist3_map:
        ok, msg = check_bist_witness(entry["r"], bist3_map[entry["id"]])
        if not ok:
            bad_b3.append((entry["id"], msg))
print(f"[CHECK] biestables3.json exact Routh-Hurwitz: {len(bist3) - len(bad_b3)}/{len(bist3)} ok, bad={bad_b3}")

# ---------------------------------------------------------------------------
# 5. Independently verify the 75 planar networks (one inert species)
# ---------------------------------------------------------------------------
def inert_species(net):
    absent = [j for j in range(3) if not any(RX[r][0][j] != 0 or RX[r][1][j] != 0 for r in net)]
    return absent


def check_planar_det_nonpos(net, inert_j):
    """For 2-species network, check det(J(y) - J(x)) <= 0 for all k>0 and v in R^2."""
    A, B = [j for j in range(3) if j != inert_j]
    # Collect bimolecular reactions grouped by reactant type: 0 -> 2A, 1 -> A+B, 2 -> 2B
    bim = [r for r in net if sum(RX[r][0]) == 2]
    # Symbolic check over k_r > 0 and vA, vB in R
    k_syms = sp.symbols(f"k0:{len(bim)}", positive=True)
    vA, vB = sp.symbols("vA vB", real=True)
    Q = sp.Matrix([[sp.Integer(0), sp.Integer(0)], [sp.Integer(0), sp.Integer(0)]])
    for kr, r in zip(k_syms, bim):
        src = RX[r][0]
        if src[A] == 2:
            g = (2 * vA, sp.Integer(0))
        elif src[A] == 1 and src[B] == 1:
            g = (vB, vA)
        elif src[B] == 2:
            g = (sp.Integer(0), 2 * vB)
        else:
            raise AssertionError("unexpected reactant")
        for ii, sp_i in enumerate((A, B)):
            for jj in range(2):
                Q[ii, jj] += kr * DL[r][sp_i] * g[jj]
    d = sp.expand(Q.det())
    # Must be <= 0 for all k_r > 0, vA, vB in R.
    # It is a quadratic form in (vA, vB): c11 vA^2 + c12 vA vB + c22 vB^2
    poly = sp.Poly(d, vA, vB)
    c11 = sp.expand(poly.coeff_monomial(vA ** 2))
    c12 = sp.expand(poly.coeff_monomial(vA * vB))
    c22 = sp.expand(poly.coeff_monomial(vB ** 2))
    # c12 must be identically 0, and all coefficients of c11, c22 must be <= 0
    def all_nonpos(expr):
        if expr == 0:
            return True
        p = sp.Poly(expr, *k_syms)
        return all(c <= 0 for c in p.coeffs())
    return (c12 == 0) and all_nonpos(c11) and all_nonpos(c22), d


planas3 = json.load(open(os.path.join(CAT, "planas3.json")))
cubica3 = json.load(open(os.path.join(CAT, "cubica3.json")))
conos3_ids = {json.loads(line)[0] for line in open(os.path.join(CAT, "conos3.jsonl"))}

planar_actual = []
for entry in redes3:
    ab = inert_species(entry["r"])
    if len(ab) == 1:
        planar_actual.append((entry["id"], entry["r"], ab[0]))
    elif len(ab) > 1:
        print("  NOTE: >1 inert species:", entry["id"], entry["red"])

print(f"[CHECK] Planar networks (exactly 1 species absent): {len(planar_actual)} (planas3.json has {len(planas3)})")
assert {str(i) for i, _, _ in planar_actual} == set(planas3.keys())

pl_bist = 0
pl_nonpos_ok = 0
pl_nonpos_fail = []
for eid, net, ej in planar_actual:
    lbl = planas3[str(eid)]
    if lbl == "biestable":
        assert eid in bist3_map
        pl_bist += 1
    elif lbl == "plana":
        ok, d = check_planar_det_nonpos(net, ej)
        if ok:
            pl_nonpos_ok += 1
        else:
            pl_nonpos_fail.append((eid, str(d)))
    elif lbl == "cubica":
        pl_nonpos_fail.append((eid, "labeled cubica"))
    else:
        raise AssertionError(f"unknown label {lbl}")

print(f"[CHECK] Planar labels: biestable={pl_bist}, plana_symbolic_ok={pl_nonpos_ok}, other={pl_nonpos_fail}")

# ---------------------------------------------------------------------------
# 6. Independently verify ALL 36 cubic networks (31 + 5)
#    ALSO check explicitly whether De(b) can vanish for m > 0!
# ---------------------------------------------------------------------------
def check_cubic_independent(net):
    a, b, c = sp.symbols("a b c", positive=True)
    m = sp.symbols("m", real=True)
    k0, k1, k2, dA, dB, dC, uA, uB, uC = sp.symbols("k0 k1 k2 dA dB dC uA uB uC", positive=True)
    ks = (k0, k1, k2)
    us = (uA, uB, uC)
    ds = (dA, dB, dC)
    zs = (a, b, c)
    # Build vector field f
    f = [us[i] - ds[i] * zs[i] for i in range(3)]
    for kr, r in zip(ks, net):
        src = RX[r][0]
        rate = kr * (a ** src[0]) * (b ** src[1]) * (c ** src[2])
        for i in range(3):
            f[i] += DL[r][i] * rate
    # Verify f[0], f[1], f[2] are affine in (a, c)
    for fi in f:
        for var in (a, c):
            if sp.Poly(sp.expand(fi), var).degree() > 1:
                return False, "not linear in (a,c)"
        if sp.diff(fi, a, c) != 0:
            return False, "has a*c term"
    # Substitute k0 = m + dA
    g = [sp.expand(fi.subs(k0, m + dA)) for fi in f]
    # Check which reaction is A->2A, A+B->..., and third
    # Ensure g[0] has form a*(m - k1*b) + h(b,c) with h >= uA > 0
    # Find the index of A -> 2A and A+B -> ...
    idx_A2A = [i for i, r in enumerate(net) if RX[r] == ((1, 0, 0), (2, 0, 0))]
    idx_AB = [i for i, r in enumerate(net) if RX[r][0] == (1, 1, 0)]
    if len(idx_A2A) != 1 or len(idx_AB) != 1:
        return False, "wrong reaction pattern"
    if idx_A2A[0] != 0 or idx_AB[0] != 1:
        return False, "not in expected order"
    h = sp.expand(g[0] - a * (m - k1 * b))
    if h.has(a) or h.has(m):
        return False, "h depends on a or m"
    ph = sp.Poly(h, *sorted(h.free_symbols, key=str))
    if not all(coeff >= 0 for coeff in ph.coeffs()):
        return False, f"h has negative coeff: {h}"
    if sp.expand(h.subs({b: 0, c: 0})) != uA:
        # Check uA term explicitly
        if sp.Poly(h, uA).coeff_monomial(uA) != 1:
            return False, f"h lacks +uA: {h}"
    # Linear system in (a, c): M * [a, c]^T + w = 0
    M = sp.Matrix([[sp.diff(g[0], a), sp.diff(g[0], c)], [sp.diff(g[2], a), sp.diff(g[2], c)]])
    w = sp.Matrix([g[0].subs({a: 0, c: 0}), g[2].subs({a: 0, c: 0})])
    De = sp.expand(M.det())
    s = M.adjugate() * (-w)
    # P(b) = De * g[1](s0/De, b, s1/De)
    P = sp.expand(sp.cancel(De * g[1].subs({a: s[0] / De, c: s[1] / De})))
    PP = sp.Poly(P, b)
    degP = PP.degree()
    if degP > 3:
        return False, f"deg(P)={degP}"
    # Verify det(J) == P'(b) at any steady state (eliminate uA,uB,uC)
    J = sp.Matrix(g).jacobian(zs)
    sol_u = {
        uA: sp.expand(uA - g[0]),
        uB: sp.expand(uB - g[1]),
        uC: sp.expand(uC - g[2]),
    }
    diff_det = sp.expand((J.det() - sp.diff(P, b)).subs(sol_u, simultaneous=True))
    if diff_det != 0:
        return False, f"det(J) != P'(b): diff={diff_det}"
    # Also check identity: at any point where g[0]=g[1]=g[2]=0, P(b) == 0 (even if De(b)=0!)
    # Check m > 0: set m = mp > 0, b = mp/k1, check P(mp/k1) <= 0
    mp = sp.symbols("mp", positive=True)
    q = sp.expand(P.subs(b, mp / k1).subs(m, mp) * k1 ** 3)
    pq = sp.Poly(q, *sorted(q.free_symbols, key=str)) if q != 0 else None
    q_nonpos = (q == 0) or all(coeff <= 0 for coeff in pq.coeffs())
    if not q_nonpos:
        return False, f"P(m/k1) not <= 0: {q}"
    # Check m <= 0: set m = -mu (mu > 0) and m = 0
    mu = sp.symbols("mu", positive=True)
    N = sp.expand(De * sp.diff(P, b) - sp.diff(De, b) * P)
    for mval in (-mu, sp.Integer(0)):
        Dem = sp.expand(De.subs(m, mval))
        if Dem == 0:
            return False, f"De==0 at m={mval}"
        pD = sp.Poly(Dem, *sorted(Dem.free_symbols, key=str))
        if not all(coeff >= 0 for coeff in pD.coeffs()):
            return False, f"De not >= 0 at m={mval}: {Dem}"
        Nm = sp.expand(N.subs(m, mval))
        if Nm != 0:
            pN = sp.Poly(Nm, *sorted(Nm.free_symbols, key=str))
            if not all(coeff <= 0 for coeff in pN.coeffs()):
                return False, f"N not <= 0 at m={mval}: {Nm}"
    # Extra audit check: can De(b) vanish for m > 0, b > m/k1?
    t = sp.symbols("t", positive=True)
    De_shifted = sp.expand(De.subs(b, m / k1 + t).subs(m, mp))
    pDs = sp.Poly(De_shifted, *sorted(De_shifted.free_symbols, key=str))
    de_pos_shifted = all(coeff >= 0 for coeff in pDs.coeffs())
    # Check degree of P and sign of leading coeff L
    L = sp.expand(PP.LC())
    return True, f"deg={degP}, De_pos(b>m/k1)={de_pos_shifted}, P(m/k1)_zero={q==0}"


cubic_all = sorted(cubica3 + [int(k) for k, v in planas3.items() if v == "cubica"])
print(f"[CHECK] Auditing {len(cubic_all)} cubic networks...")
cub_ok = 0
cub_bad = []
cub_de_notes = []
for cid in cubic_all:
    net = redes3[cid - 1]["r"]
    ok, info = check_cubic_independent(net)
    if ok:
        cub_ok += 1
        if "De_pos(b>m/k1)=False" in info or "P(m/k1)_zero=True" in info:
            cub_de_notes.append((cid, info))
    else:
        cub_bad.append((cid, info))
print(f"[CHECK] Cubic networks ok: {cub_ok}/{len(cubic_all)}, bad={cub_bad}")
print(f"[NOTE] Cubic networks with De(b>m/k1) not manifestly >=0 or P(m/k1)==0: {len(cub_de_notes)} -> {cub_de_notes[:10]}")

# Partition check
all_ids = {x["id"] for x in redes3}
covered = set(bist3_map) | conos3_ids | set(cubic_all) | {int(k) for k, v in planas3.items() if v == "plana"}
overlap = (
    (set(bist3_map) & conos3_ids)
    | (set(bist3_map) & set(cubic_all))
    | (conos3_ids & set(cubic_all))
    | (conos3_ids & {int(k) for k, v in planas3.items()})
)
print(f"[CHECK] Partition of 892: bist3={len(bist3_map)}, conos3={len(conos3_ids)}, cubic={len(cubic_all)}, plana_only={sum(1 for v in planas3.values() if v=='plana')}")
print(f"[CHECK] Missing={sorted(all_ids - covered)}, Overlap={sorted(overlap)}")

# ---------------------------------------------------------------------------
# 7. Check whether the 243 redes in conos3.jsonl are covered on the 9 BOUNDARY FACES
#    (where some lambda_i == 1)!
# ---------------------------------------------------------------------------
W = json.load(open(os.path.join(CAT, "pesos.json")))
EST = W["estratos"]
print(f"[INFO] Total strata in pesos.json: {len(EST)}, total weights: {len(W['pesos'])}")

# Identify which strata are boundary faces (some species has rho_h[i] == 0 for all h)
def is_face(R):
    for i in range(3):
        col = [R[h][i] for h in range(3)]
        if all(x == 0 for x in col):
            return True
    return False

face_strata = [k for k, R in enumerate(EST) if is_face(R)]
print(f"[INFO] Strata with some lambda_i == 1 identically: {len(face_strata)} -> {face_strata}")
# Wait: also check non-face strata where some lambda_i can equal 1 on a 1D/2D boundary
W_by_region = {k: [] for k in range(len(EST))}
for w in W["pesos"]:
    W_by_region[w["region"]].append(sum(1 << r for r in w["S"]))

# Check for each of the 243 networks in conos3.jsonl whether ALL 6 permutations are covered
# on ALL face_strata by weights!
uncovered_faces = []
for cid in sorted(conos3_ids):
    net = redes3[cid - 1]["r"]
    miss = []
    for p in P_RX:
        mk = sum(1 << p[r] for r in net)
        for k in face_strata:
            if not any((mk & ~S) == 0 for S in W_by_region[k]):
                miss.append((k, [p[r] for r in net]))
                break
    if miss:
        uncovered_faces.append((cid, redes3[cid - 1]["red"], len(miss), miss[0]))

print(f"[CRITICAL CHECK] Of {len(conos3_ids)} networks in conos3.jsonl, how many are NOT covered by weights on all {len(face_strata)} face strata (some lambda_i=1)? -> {len(uncovered_faces)}")
for row in uncovered_faces[:20]:
    print("  UNCOVERED FACE:", row)
