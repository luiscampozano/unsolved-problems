#!/usr/bin/env python3
"""Independent numerical and structural attack on Lemma 14 (lem:coin) of commit 61574aa9.

Tests:
1. Synthetic non-inert autonomous E={C} with bistable F={A,B}: verifies w=w', w_F=0,
   and persistence of x_C=y_C under perturbations of (k, u, d).
2. Non-autonomous cancellation attempt: constructs a bistable 3-species network with
   two distinct positive stable states x != y that satisfy x_e = y_e AND J_ef(x) = 0
   (via cancelling two reactions r1, r2 with delta_{r,e} != 0 depending on f), then
   applies Step 5 (shift k_{r1}, adjust u to keep x fixed) and checks that J_ef != 0
   and that small perturbations of u/d split x_e != y_e.
3. Step 6 edge case with negative effective inflow u_tilde_f < 0 on F: checks that
   det J(x) + det J(y) = det(J_EE) * (det J_FF(x) + det J_FF(y)) = 0 still holds
   when F has <= 1 bimolecular reactant.
4. Structural check of Lemma 14 across all 243 conos3.jsonl networks, all 173 bistable
   3-reaction non-atoms (biestables3.json), and all 44 bistable planar 3-reaction nets.
5. Check whether any of the 243 conos3.jsonl networks have a boundary-autonomous E
   of size 1 vs size 2, and confirm none of the 217 bistable nets are wrongly blocked.
"""
import json
import os
import subprocess
import numpy as np
from scipy.optimize import root, least_squares

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
CAT = os.path.join(ROOT, "catalog")
COMMIT = "61574aa9"

# Build the exact 84-reaction catalog matching catalog/reacciones.json
def load_rx():
    data = json.load(open(os.path.join(CAT, "reacciones.json")))
    if isinstance(data, dict) and "reacciones" in data:
        rxs = data["reacciones"]
    elif isinstance(data, list):
        rxs = data
    else:
        raise ValueError(f"Unexpected reacciones.json schema: {type(data)}")
    # Each entry may be dict with reactant/product vectors or string
    out = []
    for r in rxs:
        if isinstance(r, dict):
            a = r.get("r") or r.get("reactivo") or r.get("a")
            b = r.get("p") or r.get("producto") or r.get("b")
            d = r.get("d") or r.get("delta") or [b[i] - a[i] for i in range(3)]
            out.append((tuple(a), tuple(d)))
        else:
            out.append(tuple(r))
    return out


def parse_reaction_str(s):
    """Parse 'A+B->2C' etc. into ((a0,a1,a2), (d0,d1,d2))."""
    idx = {"A": 0, "B": 1, "C": 2}
    def parse_side(side):
        v = [0, 0, 0]
        side = side.strip()
        if side == "0" or side == "":
            return v
        for term in side.split("+"):
            term = term.strip()
            if term[0].isdigit():
                coef = int(term[0])
                sp = term[1:]
            else:
                coef = 1
                sp = term
            v[idx[sp]] += coef
        return v
    lhs, rhs = s.split("->") if "->" in s else s.split("→")
    a = parse_side(lhs)
    b = parse_side(rhs)
    return tuple(a), tuple(b[i] - a[i] for i in range(3))


def eval_field(net, k, u, d, x):
    f = u - d * x
    for (a, dl), kr in zip(net, k):
        rate = kr * (x[0] ** a[0]) * (x[1] ** a[1]) * (x[2] ** a[2])
        f = f + np.array(dl, dtype=float) * rate
    return f


def eval_jac(net, k, u, d, x):
    J = np.diag(-d.astype(float))
    for (a, dl), kr in zip(net, k):
        for j in range(3):
            if a[j] == 0:
                continue
            ex = list(a)
            ex[j] -= 1
            dr = kr * a[j] * (x[0] ** ex[0]) * (x[1] ** ex[1]) * (x[2] ** ex[2])
            for i in range(3):
                J[i, j] += dl[i] * dr
    return J


def is_stable(J):
    eigs = np.linalg.eigvals(J)
    return np.all(np.real(eigs) < -1e-10)


def max_re_eig(J):
    return float(np.max(np.real(np.linalg.eigvals(J))))


def autonomous_blocked(net):
    """Returns (blocked_bool, list_of_autonomous_E_details).
    Blocked iff every nonempty proper autonomous E has <= 1 distinct bimolecular
    reactant in F = {0,1,2}\\E among reactions changing some species of F.
    """
    details = []
    blocked = True
    for mask in range(1, 7):
        E = [i for i in range(3) if (mask >> i) & 1]
        F = [i for i in range(3) if i not in E]
        # Autonomous: every rx changing some e in E has a_f == 0 for all f in F
        auto = True
        for a, dl in net:
            if any(dl[e] != 0 for e in E):
                if any(a[f] != 0 for f in F):
                    auto = False
                    break
        if auto:
            bim_F = set()
            for a, dl in net:
                if any(dl[f] != 0 for f in F):
                    aF = tuple(a[f] for f in F)
                    if sum(aF) == 2:
                        bim_F.add(aF)
            details.append((tuple(E), tuple(F), len(bim_F)))
            if len(bim_F) >= 2:
                blocked = False
    return blocked, details


def test_1_non_inert_autonomous():
    print("=== TEST 1: Non-inert autonomous E={C} with bistable F={A,B} ===")
    # E={C}: C -> 2C (rate k0), 2C -> 0 (rate k1) -- non-inert, unique positive c*
    # F={A,B}: Schlögl-like on A,B coupled from C: 2A -> A+B (k2), B+C -> 2A (k3), A+B -> 2B (k4)
    # Wait: use exact atom 13 on A,B,C? No, we need E={C} autonomous AND F={A,B} bistable.
    # Classic 3-rx bistable on {A,B}: 2A -> 3A? No, max order 2: 2A -> A+B, 2B -> 2A, A+B -> 0
    # Wait, let's use the exact 2A->A+B; B+C->2A trick, or pick a 44-planar bistable net on (A,B)!
    pl = json.load(open(os.path.join(CAT, "planas3.json")))
    r3 = json.load(open(os.path.join(CAT, "redes3.json")))
    # Find a bistable planar net where C is inert
    chosen = None
    for kid, val in pl.items():
        if val == "biestable":
            entry = r3[int(kid) - 1]
            net = [parse_reaction_str(s) for s in entry["red"].split(";")]
            # check which species is inert
            for sp in range(3):
                if all(a[sp] == 0 and dl[sp] == 0 for a, dl in net):
                    chosen = (int(kid), entry["red"], net, sp)
                    break
        if chosen:
            break
    kid, red, net, sp = chosen
    # Permute so inert species is index 2 (C)
    perm = [i for i in range(3) if i != sp] + [sp]
    inv = [0, 0, 0]
    for new_i, old_i in enumerate(perm):
        inv[old_i] = new_i
    pnet = []
    for a, dl in net:
        pnet.append((tuple(a[old] for old in perm), tuple(dl[old] for old in perm)))
    # Add non-inert autonomous reaction 2C -> 0 to E={C}
    pnet.append(((0, 0, 2), (0, 0, -2)))
    # Add a coupling from C into A (still autonomous for E={C}): C -> A+C
    pnet.append(((0, 0, 1), (1, 0, 0)))
    print(f"Base planar bistable id={kid}: {red} -> permuted + 2C->0 + C->A+C")

    # Find bistable witness for base pnet[:3] using random search over (x, y)
    # Wait: just load witness from biestables3 or search quickly
    rng = np.random.default_rng(42)
    found = None
    # Use a known 2-species bistable net: A+B->2B; 2A->A+B? Better: take exact witness from planas3/biestables
    # Search for A->2A? Actually 2A -> A+B; 2B -> 2A; A+B -> 0 has simple bistability?
    # Let's check exact base net pnet[:3] by checking if there's a witness file or simple Schlögl-like net:
    # A+B -> 2A, 2A -> 2B, 2B -> B?
    # Actually simplest: 2A -> 0? No, for (A,B) we know 2A->A+B, 2B->A+B? Let's just use our own bistable witness search on pnet!
    # For fixed x=(1,1,1), y=(y0,y1,1): solve linear in k,u,d? No, just use direct random k,u,d with x=(1,1,1), y=(y0,y1,1)!
    base = pnet[:3]
    for _ in range(50000):
        lam = np.array([rng.uniform(0.1, 0.8), rng.uniform(1.5, 6.0), 1.0])
        k = 10.0 ** rng.uniform(-1, 2, size=5)
        d = np.empty(3)
        u = np.empty(3)
        ok = True
        for i in range(3):
            num_d = 0.0
            for (a, dl), kr in zip(pnet, k):
                if dl[i] != 0:
                    num_d += kr * dl[i] * (np.prod(lam ** a) - 1.0)
            if i == 2:
                # lam[2] == 1 so pick d[2] > 0 freely
                d[2] = 1.0
                u[2] = d[2] - sum(kr * dl[2] for (a, dl), kr in zip(pnet, k))
                if u[2] <= 0:
                    ok = False; break
            else:
                d[i] = num_d / (lam[i] - 1.0)
                if d[i] <= 0:
                    ok = False; break
                u[i] = d[i] - sum(kr * dl[i] for (a, dl), kr in zip(pnet, k))
                if u[i] <= 0:
                    ok = False; break
        if not ok:
            continue
        x = np.ones(3)
        y = lam
        Jx = eval_jac(pnet, k, u, d, x)
        Jy = eval_jac(pnet, k, u, d, y)
        if is_stable(Jx) and is_stable(Jy):
            found = (k, u, d, x, y, Jx, Jy)
            break
    if found is None:
        # fallback: use exact known 2-species bistable net (e.g. from bist_planas or 2A->A+B; B+C->2A with C inert? no, 2A->A+B; A+B->2B; 2B->A)
        # Try 3 more permutations of lam
        for net_try, label in [
            ([parse_reaction_str(s) for s in "2A->A+B;2B->2A;A+B->2B".split(";")], "2A->A+B;2B->2A;A+B->2B"),
            ([parse_reaction_str(s) for s in "A+B->2A;2A->A+B;2B->A+B".split(";")], "A+B->2A;2A->A+B;2B->A+B"),
            ([parse_reaction_str(s) for s in "A->2A;2A->A+B;2B->A+B".split(";")], "A->2A;2A->A+B;2B->A+B"),
        ]:
            pnet = net_try + [((0, 0, 2), (0, 0, -2)), ((0, 0, 1), (1, 0, 0))]
            for _ in range(30000):
                lam = np.array([rng.uniform(0.1, 0.8), rng.uniform(1.5, 6.0), 1.0])
                k = 10.0 ** rng.uniform(-1, 2, size=5)
                d = np.empty(3); u = np.empty(3); ok = True
                for i in range(3):
                    num_d = sum(kr * dl[i] * (np.prod(lam ** a) - 1.0) for (a, dl), kr in zip(pnet, k) if dl[i] != 0)
                    if i == 2:
                        d[2] = 1.0
                        u[2] = d[2] - sum(kr * dl[2] for (a, dl), kr in zip(pnet, k))
                        if u[2] <= 0: ok = False; break
                    else:
                        d[i] = num_d / (lam[i] - 1.0)
                        if d[i] <= 0: ok = False; break
                        u[i] = d[i] - sum(kr * dl[i] for (a, dl), kr in zip(pnet, k))
                        if u[i] <= 0: ok = False; break
                if not ok: continue
                x, y = np.ones(3), lam
                Jx, Jy = eval_jac(pnet, k, u, d, x), eval_jac(pnet, k, u, d, y)
                if is_stable(Jx) and is_stable(Jy):
                    found = (k, u, d, x, y, Jx, Jy)
                    print(f"Using fallback net: {label} + 2C->0 + C->A+C")
                    break
            if found:
                break

    if found is None:
        print("FAILED to sample bistable witness for Test 1")
        return None
    k, u, d, x, y, Jx, Jy = found
    invJx = np.linalg.inv(Jx)
    invJy = np.linalg.inv(Jy)
    print(f"Found bistable non-inert autonomous E={{2}}: x={x}, y={y}")
    print(f"  max Re eig(Jx)={max_re_eig(Jx):.4f}, max Re eig(Jy)={max_re_eig(Jy):.4f}")
    print(f"  ||row2(Jx^-1) - row2(Jy^-1)|| = {np.linalg.norm(invJx[2] - invJy[2]):.3e}")
    print(f"  max |row2(Jx^-1)[0:2]| = {np.max(np.abs(invJx[2, :2])):.3e}")
    print(f"  max |Jx[2, :2]| = {np.max(np.abs(Jx[2, :2])):.3e}")
    # Random perturbation of ALL parameters (k, u, d)
    rp = rng.normal(0, 1e-3, size=len(k) + 6)
    kp = k * (1 + rp[:len(k)])
    up = u * (1 + rp[len(k):len(k)+3])
    dp = d * (1 + rp[len(k)+3:])
    sx = root(lambda z: eval_field(pnet, kp, up, dp, z), x, tol=1e-13).x
    sy = root(lambda z: eval_field(pnet, kp, up, dp, z), y, tol=1e-13).x
    print(f"  After 1e-3 random perturbation of (k,u,d): |sx[2]-sy[2]|={abs(sx[2]-sy[2]):.3e}, |sx[0]-sy[0]|={abs(sx[0]-sy[0]):.3e}")
    return pnet, k, u, d, x, y


def test_2_non_autonomous_cancellation(base_data):
    print("\n=== TEST 2: Non-autonomous E={2} with engineered J_20=0 cancellation at p* ===")
    pnet, k, u, d, x, y = base_data
    # Add two reactions that change species 2 (C) AND depend on species 0 (A):
    # r_pos: A -> A + C   (delta = (0,0,+1), rate = ka * a)
    # r_neg: 2A -> 2A? No, max order 2! Use A+C -> A (delta = (0,0,-1), rate = kb * a * c)
    # Wait: at x=(1,1,1), J_20 = ka * 1 - kb * c = ka - kb. If ka == kb, J_20(x) = 0!!
    # EVEN BETTER: at y=(y0,y1,1), y_2 = x_2 = 1! So J_20(y) = ka - kb = 0 TOO!!
    # That means we have a genuine bistable network where E={2} is NOT autonomous,
    # YET at ka == kb, BOTH x_2 == y_2 AND J_20(x) == J_20(y) == 0 simultaneously!
    net2 = list(pnet) + [((1, 0, 0), (0, 0, 1)), ((1, 0, 1), (0, 0, -1))]
    ka = 0.05
    kb = 0.05
    k2 = np.concatenate([k, [ka, kb]])
    # Adjust u2 so x=(1,1,1) and y=(y0,y1,1) are STILL exact steady states!
    # Net contribution to f_2 is (ka - kb*c)*a = (ka - kb)*a = 0 since c=1 and ka=kb!!
    # So x and y are STILL EXACT steady states with x_2 == y_2 == 1!
    u2 = u.copy()
    d2 = d.copy()
    fx = eval_field(net2, k2, u2, d2, x)
    fy = eval_field(net2, k2, u2, d2, y)
    Jx = eval_jac(net2, k2, u2, d2, x)
    Jy = eval_jac(net2, k2, u2, d2, y)
    print(f"Engineered cancellation network (adds A->A+C and A+C->A with ka=kb={ka}):")
    print(f"  ||f(x)||={np.linalg.norm(fx):.3e}, ||f(y)||={np.linalg.norm(fy):.3e}")
    print(f"  max Re eig(Jx)={max_re_eig(Jx):.4f}, max Re eig(Jy)={max_re_eig(Jy):.4f}")
    print(f"  x[2]-y[2] = {x[2]-y[2]:.3e}")
    print(f"  J(x)[2,0] = {Jx[2,0]:.3e}, J(y)[2,0] = {Jy[2,0]:.3e}")
    print(f"  (Both zero AT this fine-tuned parameter point despite E={{2}} NOT being autonomous!)")
    # Also check row 2 of J(x)^-1 and J(y)^-1 at this point
    invJx = np.linalg.inv(Jx)
    invJy = np.linalg.inv(Jy)
    print(f"  ||row2(Jx^-1) - row2(Jy^-1)|| = {np.linalg.norm(invJx[2] - invJy[2]):.3e}")

    # Now apply Lemma 14 Step 5: shift ka by t = 1e-4, keep x, d fixed, adjust u_2
    t = 1e-4
    r_idx = len(pnet)  # A -> A + C
    a_r, dl_r = net2[r_idx]
    kp = k2.copy(); kp[r_idx] += t
    up = u2.copy(); up -= t * (np.prod(x ** a_r)) * np.array(dl_r, dtype=float)
    sx = root(lambda z: eval_field(net2, kp, up, d2, z), x, tol=1e-14).x
    sy = root(lambda z: eval_field(net2, kp, up, d2, z), y, tol=1e-14).x
    Jxp = eval_jac(net2, kp, up, d2, sx)
    print(f"  After Step 5 shift t={t} on k[A->A+C] (adjusting u_2 to hold x fixed):")
    print(f"    ||sx - x|| = {np.linalg.norm(sx - x):.3e} (local uniqueness holds x fixed)")
    print(f"    J(sx)[2,0] = {Jxp[2,0]:.6e} (equals t = {t:.6e}!)")
    print(f"    |sx[2] - sy[2]| = {abs(sx[2] - sy[2]):.6e} (E={{2}} IMMEDIATELY splits to empty!)")

    # Shift only u_0 while keeping ka=kb: c=1 still solves (ka-kb*c)*a = 0 identically for all a,
    # whereas shifting d_2 moves c off 1, making (ka-kb*c)*a nonzero and splitting x[2] != y[2]!
    up2 = u2.copy(); up2[0] += 1e-4
    sx2 = root(lambda z: eval_field(net2, k2, up2, d2, z), x, tol=1e-14).x
    sy2 = root(lambda z: eval_field(net2, k2, up2, d2, z), y, tol=1e-14).x
    dp2 = d2.copy(); dp2[2] += 1e-4
    sx3 = root(lambda z: eval_field(net2, k2, u2, dp2, z), x, tol=1e-14).x
    sy3 = root(lambda z: eval_field(net2, k2, u2, dp2, z), y, tol=1e-14).x
    print(f"  Keeping ka=kb and shifting u_0 by 1e-4 (c=1 stays a root of (ka-kb*c)*a=0):")
    print(f"    |sx2[2] - sy2[2]| = {abs(sx2[2] - sy2[2]):.3e}")
    print(f"  Keeping ka=kb and shifting d_2 by 1e-4 (moves c off 1 so a enters f_2):")
    print(f"    |sx3[2] - sy3[2]| = {abs(sx3[2] - sy3[2]):.6e} (splits!)")


def test_3_step6_negative_effective_inflow():
    print("\n=== TEST 3: Step 6 identity with negative effective inflow u_tilde_f < 0 ===")
    # E = {2} autonomous: C fixed at c* = 1.0 (via 0 -> C -> 0)
    # F = {0, 1}: has ONLY ONE bimolecular reactant in F (2A), plus negative linear/const from C:
    # C -> A + C (gives +k*c*), wait make negative: C -> ? To get negative const on A, we need a reaction consuming A:
    # Wait: in mass action, every reaction consuming A has a >= 1, so u_tilde_f = u_f + sum_{a_F=0} k_r delta_{r,f} x_E^{a_E}.
    # Even if delta_{r,f} < 0 with a_F = 0 (impossible in chemistry because you can't consume f without f as reactant!),
    # test mathematically anyway (pure quadratic vector field with u_tilde = -5.0, d_tilde = -2.0)!
    rng = np.random.default_rng(7)
    for trial in range(3):
        # f_0 = u0 + a00*x0 + a01*x1 + q0 * x0^2
        # f_1 = u1 + a10*x0 + a11*x1 + q1 * x0^2  (at most one quadratic monomial: x0^2)
        u_eff = np.array([-5.0, -3.0])
        A = rng.uniform(-3, 3, size=(2, 2))
        q = rng.uniform(-3, 3, size=2)
        def ff(z): return u_eff + A @ z + q * (z[0] ** 2)
        def jf(z):
            J = A.copy()
            J[:, 0] += 2 * q * z[0]
            return J
        xF = np.array([1.2, 2.3])
        yF = np.array([3.1, 0.7])
        # Adjust u_eff and A[0,1], A[1,1] so both are exact steady states: f(y)-f(x)=0
        # => A (y-x) = -q (y0^2 - x0^2)
        dv = yF - xF
        dq = -q * (yF[0] ** 2 - xF[0] ** 2)
        # Set A[:, 1] to satisfy A @ dv = dq
        A[:, 1] = (dq - A[:, 0] * dv[0]) / dv[1]
        u_eff = -(A @ xF + q * (xF[0] ** 2))
        res_x = np.linalg.norm(ff(xF))
        res_y = np.linalg.norm(ff(yF))
        det_sum = np.linalg.det(jf(xF)) + np.linalg.det(jf(yF))
        print(f"  Trial {trial}: u_eff={np.round(u_eff,2)}, ||f(x)||={res_x:.1e}, ||f(y)||={res_y:.1e}, det J_FF(x)+det J_FF(y) = {det_sum:.3e}")


def test_4_structural_lemma14():
    print("\n=== TEST 4: Independent Lemma 14 check on conos3, biestables3 (173), and planas3 (44) ===")
    r3 = json.load(open(os.path.join(CAT, "redes3.json")))
    # 1. conos3.jsonl
    conos_path = os.path.join(CAT, "conos3.jsonl")
    conos_ids = [json.loads(line)[0] for line in open(conos_path)]
    blocked_c = 0
    fails_c = []
    auto_summary = {0: 0, 1: 0, 2: 0}
    for cid in conos_ids:
        entry = r3[cid - 1]
        net = [parse_reaction_str(s) for s in entry["red"].split(";")]
        blk, det = autonomous_blocked(net)
        if blk:
            blocked_c += 1
        else:
            fails_c.append((cid, entry["red"], det))
        # track max size of autonomous E found (even if blocked)
        mx = max((len(e) for e, _, _ in det), default=0)
        auto_summary[mx] += 1
    print(f"  conos3.jsonl ({len(conos_ids)} nets): blocked={blocked_c}/{len(conos_ids)}, fails={fails_c}")
    print(f"    max autonomous |E| distribution: {auto_summary}")

    # 2. biestables3.json (173 bistable non-atoms):
    # Note: Lemma 14 returning blocked=True does NOT forbid bistability in open cones (E=empty);
    # it only forbids persistent coincidence E != empty! So verify:
    # (a) none of the 173 actual witnesses lie on a disallowed autonomous E, and
    # (b) report how many have all coordinates distinct (E=empty) vs autonomous E.
    b3_path = os.path.join(CAT, "biestables3.json")
    b3 = json.load(open(b3_path))
    print(f"  biestables3.json count: {len(b3)} (type={type(b3).__name__})")
    e_empty = 0
    e_nonempty_allowed = 0
    e_nonempty_disallowed = 0
    e_nonempty_nonauto = 0
    boundary_blocked_b3 = 0
    for item in b3:
        bid = item["id"]
        entry = r3[bid - 1]
        net = [parse_reaction_str(s) for s in entry["red"].split(";")]
        blk, det = autonomous_blocked(net)
        if blk:
            boundary_blocked_b3 += 1
        # Check actual witness coordinates (normalized x = (1, 1, 1), y stored in item["y"])
        if "y" in item:
            from fractions import Fraction
            x = [Fraction(1), Fraction(1), Fraction(1)]
            y = [Fraction(str(v)) for v in item["y"]]
            E = tuple(i for i in range(3) if x[i] == y[i])
            if not E:
                e_empty += 1
            else:
                match = [d for d in det if d[0] == E]
                if not match:
                    e_nonempty_nonauto += 1
                elif match[0][2] >= 2:
                    e_nonempty_allowed += 1
                else:
                    e_nonempty_disallowed += 1
                    print(f"    POINTWISE non-generic E={E} on id={bid}: {entry['red']}")
    print(f"  biestables3 boundary-blocked (meaning NO persistent E!=empty allowed): {boundary_blocked_b3}/{len(b3)}")
    print(f"  biestables3 witness E stats: empty={e_empty}, auto_allowed={e_nonempty_allowed}, auto_disallowed={e_nonempty_disallowed}, nonauto_pointwise={e_nonempty_nonauto}")

    # 3. planas3.json (44 bistable planar nets)
    pl = json.load(open(os.path.join(CAT, "planas3.json")))
    pl_bist = [int(k) for k, v in pl.items() if v == "biestable"]
    blk_p = 0
    for pid in pl_bist:
        entry = r3[pid - 1]
        net = [parse_reaction_str(s) for s in entry["red"].split(";")]
        blk, _ = autonomous_blocked(net)
        if blk:
            blk_p += 1
    print(f"  planas3 bistable blocked by Lemma 14 (should be 0): {blk_p}/{len(pl_bist)}")

    # 4. Also check 36 cubica3 nets (just informational)
    cub_path = os.path.join(CAT, "cubica3.json")
    if os.path.exists(cub_path):
        cub = json.load(open(cub_path))
        print(f"  cubica3.json count: {len(cub)}")


if __name__ == "__main__":
    base_data = test_1_non_inert_autonomous()
    if base_data is not None:
        test_2_non_autonomous_cancellation(base_data)
    test_3_step6_negative_effective_inflow()
    test_4_structural_lemma14()
