#!/usr/bin/env python3
"""Independent follow-up checks for commit 61574aa9:
1. Check our own `duplicate_leaf` test bug from round 1: actually duplicate a leaf
   on a multi-leaf cone (both on `0f024612` and on `61574aa9` verifica_conos.py).
2. Test `61574aa9` verifica_conos.py on an empty JSONL file.
3. Independently verify `frontera()` (Lemma 14's autonomous condition) on all 243
   networks of catalog/conos3.jsonl AND check how many of the 44 bistable planar
   networks satisfy/fail it.
4. Construct a concrete numerical test of Lemma 14: find a bistable network with
   non-autonomous species e where x_e = y_e (from a 3-rx bistable network or
   atom 14) and verify numerically that:
   - d(x_e - y_e)/d(u_j) and d(x_e - y_e)/d(d_j) match the Jacobian-inverse formula
     in Lemma 14's proof!
   - A tiny perturbation of (k, u, d) immediately makes x_e != y_e (E = empty) while
     keeping both states distinct and Hurwitz-stable!
"""
import copy
import json
import os
import subprocess
import sys
import tempfile

import numpy as np
from scipy.optimize import root

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
CAT = os.path.join(ROOT, "catalog")

# ---------------------------------------------------------------------------
# 1. Self-audit of round-1 `duplicate_leaf` bug
# ---------------------------------------------------------------------------
print("=== 1. Self-audit of duplicate_leaf ===")
lines3 = open(os.path.join(CAT, "conos3.jsonl")).readlines()
cid0, ce0 = json.loads(lines3[0])
print(f"conos3.jsonl line 0: id={cid0}, cones={len(ce0)}, leaf counts={[len(x[2]) for x in ce0]}")
assert all(len(x[2]) < 2 for x in ce0), "expected single-leaf cones"
print("CONFIRMED: line 0 had NO cone with >= 2 leaves, so round-1 duplicate_leaf modified NOTHING!")

# Find a real multi-leaf cone in conos.jsonl (and check atom 1050 specifically)
multi_entry = None
atom1050 = None
for line in open(os.path.join(CAT, "conos.jsonl")):
    aid, ce = json.loads(line)
    if aid == 1050:
        atom1050 = (aid, ce)
    if multi_entry is None:
        for xi, item in enumerate(ce):
            if len(item[2]) >= 2:
                multi_entry = (aid, ce, xi)
                break

if atom1050:
    aid, ce = atom1050
    xi = next((i for i, item in enumerate(ce) if len(item[2]) >= 2), None)
    print(f"atom 1050 found: cones={len(ce)}, first multi-leaf cone idx={xi}, leaves={len(ce[xi][2]) if xi is not None else None}")

# Test genuine duplicate_leaf against CURRENT (0f024612) verifica_conos.py in working tree
# and against 61574aa9's verifica_conos.py extracted to a temp file!
def run_verif(script_path, jsonl_path, redes_path):
    p = subprocess.run(
        [sys.executable, script_path, "1", jsonl_path, redes_path],
        cwd=ROOT,
        capture_output=True,
        text=True,
        timeout=60,
    )
    tail = (p.stdout + p.stderr).strip().splitlines()[-2:]
    return p.returncode, " // ".join(tail)

with tempfile.TemporaryDirectory() as td:
    # Extract 61574aa9 scripts/verifica_conos.py
    v615 = os.path.join(td, "verifica_conos_61574aa9.py")
    src615 = subprocess.check_output(
        ["git", "show", "61574aa9:problems/cstr-three-species-directed/scripts/verifica_conos.py"],
        cwd=ROOT,
        text=True,
    )
    open(v615, "w").write(src615)

    # Genuine duplicate leaf on multi_entry
    aid, ce, xi = multi_entry
    ce_dup = copy.deepcopy(ce)
    ce_dup[xi][2].append(copy.deepcopy(ce_dup[xi][2][0]))
    fp_dup = os.path.join(td, "dup.jsonl")
    open(fp_dup, "w").write(json.dumps([aid, ce_dup]) + "\n")
    fp_ok = os.path.join(td, "ok.jsonl")
    open(fp_ok, "w").write(json.dumps([aid, ce]) + "\n")
    fp_empty = os.path.join(td, "empty.jsonl")
    open(fp_empty, "w").write("")

    # Also test genuine duplicate leaf on atom 1050 (if it has a multi-leaf cone)
    fp_1050 = None
    if atom1050 and any(len(x[2]) >= 2 for x in atom1050[1]):
        aid2, ce2 = atom1050
        xi2 = next(i for i, x in enumerate(ce2) if len(x[2]) >= 2)
        ce2_dup = copy.deepcopy(ce2)
        ce2_dup[xi2][2].append(copy.deepcopy(ce2_dup[xi2][2][0]))
        fp_1050 = os.path.join(td, "dup1050.jsonl")
        open(fp_1050, "w").write(json.dumps([aid2, ce2_dup]) + "\n")

    # Note: v615 imports `base`, so pass PYTHONPATH=scripts
    def run_v615(jsonl_path, redes_path):
        env = dict(os.environ, PYTHONPATH=os.path.join(ROOT, "scripts"))
        p = subprocess.run(
            [sys.executable, v615, "1", jsonl_path, redes_path],
            cwd=ROOT,
            env=env,
            capture_output=True,
            text=True,
            timeout=60,
        )
        tail = (p.stdout + p.stderr).strip().splitlines()[-2:]
        return p.returncode, " // ".join(tail)

    v0f = os.path.join(ROOT, "scripts", "verifica_conos.py")
    print(f"  [0f024612] valid atom {aid}           : rc={run_verif(v0f, fp_ok, os.path.join(CAT, 'atomos.json'))}")
    print(f"  [0f024612] REAL dup leaf atom {aid}   : rc={run_verif(v0f, fp_dup, os.path.join(CAT, 'atomos.json'))}")
    if fp_1050:
        print(f"  [0f024612] REAL dup leaf atom 1050    : rc={run_verif(v0f, fp_1050, os.path.join(CAT, 'atomos.json'))}")
    print(f"  [61574aa9] valid atom {aid}           : rc={run_v615(fp_ok, os.path.join(CAT, 'atomos.json'))}")
    print(f"  [61574aa9] REAL dup leaf atom {aid}   : rc={run_v615(fp_dup, os.path.join(CAT, 'atomos.json'))}")
    if fp_1050:
        print(f"  [61574aa9] REAL dup leaf atom 1050    : rc={run_v615(fp_1050, os.path.join(CAT, 'atomos.json'))}")
    print(f"  [61574aa9] empty jsonl                : rc={run_v615(fp_empty, os.path.join(CAT, 'atomos.json'))}")

    # Bonus adversarial test on covers(): what about a duplicated leaf where the
    # FIRST leaf is valid and a SECOND leaf is a single-branch leaf with q=0?
    # Already rejected by IndexError/AssertionError. What about a 2-leaf tree turned
    # into a 3-leaf tree with a leaf containing an extra bogus condition?
    ce_sub = copy.deepcopy(ce)
    extra_leaf = copy.deepcopy(ce_sub[xi][2][0])
    extra_leaf[2].append([[[0, 0, 0], 1], 1])  # longer hypothesis path
    ce_sub[xi][2].append(extra_leaf)
    fp_sub = os.path.join(td, "sub.jsonl")
    open(fp_sub, "w").write(json.dumps([aid, ce_sub]) + "\n")
    print(f"  [61574aa9] extra deeper leaf atom {aid}: rc={run_v615(fp_sub, os.path.join(CAT, 'atomos.json'))}")

# ---------------------------------------------------------------------------
# 2. Independently verify Lemma 14's autonomous condition on all 243 redes3
# ---------------------------------------------------------------------------
print("\n=== 2. Independent Lemma 14 condition check on conos3.jsonl (243) ===")
CX = [(a, b, c) for a in range(3) for b in range(3) for c in range(3) if a + b + c <= 2]
CX.sort(key=lambda t: (sum(t), -t[0], -t[1], -t[2]))
RX = [
    (s, d)
    for s in CX
    for d in CX
    if s != d and not (sum(s) == 0 and sum(d) == 1) and not (sum(s) == 1 and sum(d) == 0)
]
DL = [tuple(d[i] - s[i] for i in range(3)) for s, d in RX]

def lemma14_blocks(net):
    """Returns True if NO nonempty proper subset E of {0,1,2} is autonomous with
    >= 2 distinct bimolecular reactants in F after deleting E."""
    for mask in range(1, 7):
        E = [i for i in range(3) if (mask >> i) & 1]
        F = [i for i in range(3) if i not in E]
        # E is autonomous iff every reaction changing any e in E has reactant supported in E
        auton = True
        for r in net:
            if any(DL[r][e] != 0 for e in E):
                if any(RX[r][0][f] != 0 for f in F):
                    auton = False
                    break
        if not auton:
            continue
        # Delete E from reactants of reactions that change some f in F
        bim_F = set()
        for r in net:
            if any(DL[r][f] != 0 for f in F):
                red = tuple(RX[r][0][f] for f in F)
                if sum(red) == 2:
                    bim_F.add(red)
        if len(bim_F) >= 2:
            return False, (E, sorted(bim_F))
    return True, None

redes3 = json.load(open(os.path.join(CAT, "redes3.json")))
conos3_ids = sorted({json.loads(line)[0] for line in lines3})
bad_l14 = []
for cid in conos3_ids:
    ok, info = lemma14_blocks(redes3[cid - 1]["r"])
    if not ok:
        bad_l14.append((cid, redes3[cid - 1]["red"], info))
print(f"conos3.jsonl blocked by Lemma 14: {len(conos3_ids) - len(bad_l14)}/{len(conos3_ids)}, failures={bad_l14}")

# Sanity check: the 44 bistable planar networks should NOT be blocked by Lemma 14!
pl = json.load(open(os.path.join(CAT, "planas3.json")))
bist_pl = [int(k) for k, v in pl.items() if v == "biestable"]
pl_blocked = [cid for cid in bist_pl if lemma14_blocks(redes3[cid - 1]["r"])[0]]
print(f"Sanity check on 44 bistable planar nets: blocked={len(pl_blocked)} (should be 0)")

# Also check: among the 243 redes3, how many HAVE a nonempty autonomous E (with <=1 bim in F)?
auton_in_243 = []
for cid in conos3_ids:
    net = redes3[cid - 1]["r"]
    found = []
    for mask in range(1, 7):
        E = [i for i in range(3) if (mask >> i) & 1]
        F = [i for i in range(3) if i not in E]
        if all(all(RX[r][0][f] == 0 for f in F) for r in net if any(DL[r][e] != 0 for e in E)):
            bim_F = {tuple(RX[r][0][f] for f in F) for r in net if any(DL[r][f] != 0 for f in F) and sum(RX[r][0][f] for f in F) == 2}
            found.append((E, len(bim_F)))
    if found:
        auton_in_243.append((cid, redes3[cid - 1]["red"], found))
print(f"Networks in conos3.jsonl with a nonempty autonomous E (all have <=1 bim reactant in F): {len(auton_in_243)}")
for row in auton_in_243[:10]:
    print("  AUTON:", row)

# ---------------------------------------------------------------------------
# 3. Direct numerical attack on Lemma 14's derivative claim & perturbation
#    Construct a bistable 3-species network with a NON-AUTONOMOUS species e
#    whose two stable steady states satisfy x_e == y_e!
#    Use atom 14 (2A -> A+B; B+C -> 2A), bistable, add a small non-autonomous
#    coupling? Actually even simpler: find (k, u, d) for atom 14 itself where
#    x_e == y_e (wait: C participates in B+C -> 2A, so C is NOT autonomous!).
# ---------------------------------------------------------------------------
print("\n=== 3. Direct numerical attack on Lemma 14 (atom 14, non-autonomous E) ===")
# Atom 14: 2A -> A+B (k0), B+C -> 2A (k1)
# Test if atom 14 can be bistable with x_2 == y_2 (l_2 == 1), OR find a bistable
# 3-rx network with non-autonomous E = {e} and x_e == y_e!
# For atom 14: if c1 == c2 == c, f_C = u_C - d_C c - k1 b c = 0 => b1 == b2 => a1 == a2 (impossible!).
# Use a bistable 3-rx network from biestables.json where ALL 3 species are changed
# and try solving x_e == y_e with Hurwitz stability at both states!
def mono_np(z, c):
    return (z[0] ** c[0]) * (z[1] ** c[1]) * (z[2] ** c[2])

def dmono_np(z, c, j):
    if c[j] == 0:
        return 0.0
    v = float(c[j])
    for i in range(3):
        ex = c[i] - (1 if i == j else 0)
        if ex > 0:
            v *= z[i] ** ex
    return v

def eval_fj(net, k, u, d, z):
    f = np.array([u[i] - d[i] * z[i] for i in range(3)], dtype=float)
    J = np.diag([-float(di) for di in d])
    for kr, r in zip(k, net):
        mv = mono_np(z, RX[r][0])
        for i in range(3):
            if DL[r][i]:
                f[i] += kr * mv * DL[r][i]
                for j in range(3):
                    J[i, j] += kr * dmono_np(z, RX[r][0], j) * DL[r][i]
    return f, J

def hurwitz3(J):
    a1 = -np.trace(J)
    a2 = (
        (J[0, 0] * J[1, 1] - J[0, 1] * J[1, 0])
        + (J[0, 0] * J[2, 2] - J[0, 2] * J[2, 0])
        + (J[1, 1] * J[2, 2] - J[1, 2] * J[2, 1])
    )
    a3 = -np.linalg.det(J)
    return min(a1, a2, a3, a1 * a2 - a3) > 0

# Search biestables3.json for a non-autonomous network that admits a bistable pair with y_e == 1
bist3 = json.load(open(os.path.join(CAT, "biestables3.json")))
rng = np.random.default_rng(42)
found_ex = None
for b in bist3:
    net = redes3[b["id"] - 1]["r"]
    # Pick a species e that is NON-autonomous (some rx changing e uses a species != e)
    for e in range(3):
        if not any(DL[r][e] != 0 and any(RX[r][0][f] != 0 for f in range(3) if f != e) for r in net):
            continue
        others = [i for i in range(3) if i != e]
        for _ in range(40):
            l = [1.0, 1.0, 1.0]
            l[others[0]] = np.exp(rng.uniform(-2.5, 2.5))
            l[others[1]] = np.exp(rng.uniform(-2.5, 2.5))
            if abs(l[others[0]] - 1) < 0.05 or abs(l[others[1]] - 1) < 0.05:
                continue
            row_e = [DL[r][e] * (mono_np(l, RX[r][0]) - 1.0) for r in net]
            pos = [t for t, v in enumerate(row_e) if v > 1e-10]
            neg = [t for t, v in enumerate(row_e) if v < -1e-10]
            zer = [t for t, v in enumerate(row_e) if abs(v) <= 1e-10]
            if not pos or not neg:
                continue
            k = np.zeros(len(net))
            for t in zer:
                k[t] = np.exp(rng.uniform(-1, 1))
            if len(pos) == 1 and len(neg) == 1:
                k[pos[0]] = 1.0
                k[neg[0]] = -row_e[pos[0]] / row_e[neg[0]]
            elif len(pos) == 2 and len(neg) == 1:
                k[pos[0]] = 1.0
                k[pos[1]] = np.exp(rng.uniform(-1, 1))
                k[neg[0]] = -(k[pos[0]] * row_e[pos[0]] + k[pos[1]] * row_e[pos[1]]) / row_e[neg[0]]
            elif len(pos) == 1 and len(neg) == 2:
                k[neg[0]] = 1.0
                k[neg[1]] = np.exp(rng.uniform(-1, 1))
                k[pos[0]] = -(k[neg[0]] * row_e[neg[0]] + k[neg[1]] * row_e[neg[1]]) / row_e[pos[0]]
            else:
                continue
            if np.any(k <= 0):
                continue
            d = [0.0, 0.0, 0.0]
            u = [0.0, 0.0, 0.0]
            ok = True
            for i in others:
                a_i = sum(k[t] * DL[r][i] * (mono_np(l, RX[r][0]) - 1.0) for t, r in enumerate(net))
                b_i = sum(k[t] * DL[r][i] * (mono_np(l, RX[r][0]) - l[i]) for t, r in enumerate(net))
                d[i] = a_i / (l[i] - 1.0)
                u[i] = b_i / (l[i] - 1.0)
                if d[i] <= 0 or u[i] <= 0:
                    ok = False; break
            if not ok:
                continue
            S_e = sum(k[t] * DL[r][e] for t, r in enumerate(net))
            for extra in (0.1, 1.0, 10.0):
                d[e] = max(0.0, S_e) + extra
                u[e] = d[e] - S_e
                fx, Jx = eval_fj(net, k, u, d, np.ones(3))
                fy, Jy = eval_fj(net, k, u, d, np.array(l))
                assert np.max(np.abs(fx)) < 1e-10 and np.max(np.abs(fy)) < 1e-10
                if hurwitz3(Jx) and hurwitz3(Jy):
                    found_ex = (b["id"], b["red"], net, e, k, np.array(u), np.array(d), np.ones(3), np.array(l), Jx, Jy)
                    break
            if found_ex:
                break
        if found_ex:
            break
    if found_ex:
        break

if found_ex:
    bid, red, net, e, k, u, d, x, y, Jx, Jy = found_ex
    print(f"Found bistable non-autonomous example with x_{e} == y_{e} == 1:")
    print(f"  id={bid}: {red}")
    print(f"  y={y}, k={k}, u={u}, d={d}")
    wx = np.linalg.inv(Jx)[e, :]
    wy = np.linalg.inv(Jy)[e, :]
    print(f"  row {e} of J(x)^-1 = {wx}")
    print(f"  row {e} of J(y)^-1 = {wy}")
    print(f"  ||wx - wy|| = {np.linalg.norm(wx - wy):.6g}")
    # Check finite-difference derivative of x_e - y_e w.r.t. u_j and d_j
    eps = 1e-7
    for j in range(3):
        u2 = u.copy(); u2[j] += eps
        x2 = root(lambda z: eval_fj(net, k, u2, d, z)[0], x, tol=1e-14).x
        y2 = root(lambda z: eval_fj(net, k, u2, d, z)[0], y, tol=1e-14).x
        fd_u = ((x2[e] - y2[e]) - (x[e] - y[e])) / eps
        th_u = -(wx[j] - wy[j])
        d2 = d.copy(); d2[j] += eps
        x3 = root(lambda z: eval_fj(net, k, u, d2, z)[0], x, tol=1e-14).x
        y3 = root(lambda z: eval_fj(net, k, u, d2, z)[0], y, tol=1e-14).x
        fd_d = ((x3[e] - y3[e]) - (x[e] - y[e])) / eps
        th_d = x[j] * wx[j] - y[j] * wy[j]
        print(f"  j={j}: d(x_e-y_e)/du_j fd={fd_u:.6g} vs theory={th_u:.6g} | d(x_e-y_e)/dd_j fd={fd_d:.6g} vs theory={th_d:.6g}")
else:
    print("No non-autonomous bistable example with x_e==y_e found in biestables3 sampling.")
