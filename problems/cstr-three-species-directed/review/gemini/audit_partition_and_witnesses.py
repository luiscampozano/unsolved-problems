#!/usr/bin/env python3
"""Independent verification of:
1. The 1 344 planar networks among the 26 724 (1 220 non-bistable, 124 bistable;
   503 missing 3rd species, 841 mentioning it without changing it).
2. Global partition of catalog/redes4.txt (26 724) with zero overlaps and zero gaps.
3. Exact rational verification (Fraction) of ALL 6 767 witnesses in catalog/biestables4.txt
   (positivity, distinctness, exact balances, exact 3x3 Routh-Hurwitz at both states).
4. Exact rational verification of ALL witnesses in catalog/biestables5_muestra.txt
   and count of distinct S_3 classes.
5. Check autonomous-species absence in polinomio4.json (54) and medio4 (67).
6. Check paper appendix/table counts (app_min.tex, app_medio.tex, tab_medio.tex).

No imports from scripts/.
"""
import gzip
import itertools
import json
import os
from collections import Counter
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
CAT = os.path.join(ROOT, "catalog")
MIN2_PATH = os.path.abspath(os.path.join(ROOT, "..", "cstr-bistability-two-species", "catalog", "minimal.json"))
PAPER = os.path.join(ROOT, "paper-biestabilidad")

COMPLEXES = [
    (0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1),
    (2, 0, 0), (1, 1, 0), (1, 0, 1), (0, 2, 0), (0, 1, 1), (0, 0, 2),
]
RX = [
    (a, b) for a in COMPLEXES for b in COMPLEXES
    if a != b and {sum(a), sum(b)} != {0, 1}
]
RX_IDX = {r: i for i, r in enumerate(RX)}
DELTA = [tuple(b[i] - a[i] for i in range(3)) for a, b in RX]
PERMS = list(itertools.permutations(range(3)))


def _perm_c(c, p):
    v = [0, 0, 0]
    for i in range(3):
        v[p[i]] = c[i]
    return tuple(v)


PERM_RX = [[RX_IDX[(_perm_c(a, p), _perm_c(b, p))] for a, b in RX] for p in PERMS]


def canon(net):
    return min(tuple(sorted(q[r] for r in net)) for q in PERM_RX)


def parse_2sp(text):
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


def swap_2sp(net):
    return frozenset((a[::-1], b[::-1]) for a, b in net)


def canon_2sp(net):
    return min(sorted(net), sorted(swap_2sp(net)))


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


def aut_species(net):
    return [
        e for e in range(3)
        if all(all(RX[r][0][j] == 0 for j in range(3) if j != e) for r in net if DELTA[r][e] != 0)
    ]


def routh_hurwitz_3(J):
    # char poly of J: det(z I - J) = z^3 + a1 z^2 + a2 z + a3
    tr = J[0][0] + J[1][1] + J[2][2]
    a1 = -tr
    m01 = J[0][0] * J[1][1] - J[0][1] * J[1][0]
    m02 = J[0][0] * J[2][2] - J[0][2] * J[2][0]
    m12 = J[1][1] * J[2][2] - J[1][2] * J[2][1]
    a2 = m01 + m02 + m12
    det = (
        J[0][0] * (J[1][1] * J[2][2] - J[1][2] * J[2][1])
        - J[0][1] * (J[1][0] * J[2][2] - J[1][2] * J[2][0])
        + J[0][2] * (J[1][0] * J[2][1] - J[1][1] * J[2][0])
    )
    a3 = -det
    return (a1 > 0) and (a3 > 0) and (a1 * a2 > a3)


def check_witness_exact(net, y, k, u, d):
    x = [Fraction(1), Fraction(1), Fraction(1)]
    if not all(v > 0 for v in y + k + u + d):
        return False, "non-positive parameter/state"
    if x == y:
        return False, "x == y"
    for z in (x, y):
        # Balances
        for i in range(3):
            val = u[i] - d[i] * z[i]
            for r, kr in zip(net, k):
                if DELTA[r][i]:
                    a = RX[r][0]
                    val += kr * DELTA[r][i] * (z[0] ** a[0]) * (z[1] ** a[1]) * (z[2] ** a[2])
            if val != 0:
                return False, f"balance {i} nonzero"
        # Jacobian
        J = [[Fraction(0) for _ in range(3)] for _ in range(3)]
        for i in range(3):
            J[i][i] = -d[i]
        for r, kr in zip(net, k):
            a = RX[r][0]
            for j in range(3):
                if a[j] == 0:
                    continue
                ex = list(a)
                ex[j] -= 1
                dr = kr * a[j] * (z[0] ** ex[0]) * (z[1] ** ex[1]) * (z[2] ** ex[2])
                for i in range(3):
                    if DELTA[r][i]:
                        J[i][j] += DELTA[r][i] * dr
        if not routh_hurwitz_3(J):
            return False, "Routh-Hurwitz failed"
    return True, "OK"


def main():
    # Load 2-species catalog
    min2_raw = json.load(open(MIN2_PATH))
    MIN2 = set()
    min2_len4_canon = set()
    for item in min2_raw:
        s = frozenset(parse_2sp(r) for r in item["network"].split(";"))
        MIN2.add(s)
        MIN2.add(swap_2sp(s))
        if len(s) == 4:
            min2_len4_canon.add(tuple(canon_2sp(s)))
    print(f"2-species minimal.json: total={len(min2_raw)}, len4_canon={len(min2_len4_canon)}")

    # Load redes4.txt
    R4 = {}
    with open(os.path.join(CAT, "redes4.txt")) as f:
        for line in f:
            p = list(map(int, line.split()))
            R4[p[0]] = tuple(p[1:])

    # 1. Planar reduction
    pl_stats = Counter()
    pl_nonbist = set()
    pl_bist = set()
    pl_2sp_bist_canon = set()
    for cid, net in R4.items():
        e_fix = next((e for e in range(3) if all(DELTA[r][e] == 0 for r in net)), None)
        if e_fix is None:
            pl_stats["all_3_change"] += 1
            continue
        inert = all(RX[r][0][e_fix] == 0 and DELTA[r][e_fix] == 0 for r in net)
        red = reduce_2sp(net, e_fix)
        bist = any(m <= red for m in MIN2)
        tag = ("no_3rd_sp" if inert else "const_3rd_sp") + ("_bist" if bist else "_nonbist")
        pl_stats[tag] += 1
        if bist:
            pl_bist.add(cid)
            if inert:
                pl_2sp_bist_canon.add(tuple(canon_2sp(red)))
        else:
            pl_nonbist.add(cid)
    # Also add 4-rx bistable atoms that don't use 3rd species
    atoms = json.load(open(os.path.join(CAT, "atomos.json")))
    bi_atoms = {x["id"] for x in json.load(open(os.path.join(CAT, "biestables.json")))}
    a4_2sp = set()
    for a in atoms:
        if len(a["r"]) == 4 and a["id"] in bi_atoms:
            net = tuple(a["r"])
            for e in range(3):
                if all(RX[r][0][e] == 0 and DELTA[r][e] == 0 for r in net):
                    a4_2sp.add(tuple(canon_2sp(reduce_2sp(net, e))))
                    break
    union_2sp_4 = pl_2sp_bist_canon | a4_2sp
    print(f"BALANCE planar4: entran={len(R4)} | salen_cambian3={pl_stats['all_3_change']} | "
          f"no_3rd_bist={pl_stats['no_3rd_sp_bist']} | no_3rd_nonbist={pl_stats['no_3rd_sp_nonbist']} | "
          f"const_3rd_bist={pl_stats['const_3rd_sp_bist']} | const_3rd_nonbist={pl_stats['const_3rd_sp_nonbist']}")
    print(f"  2-species 4-rx match: here={len(union_2sp_4)} (atoms={len(a4_2sp)}) | catalog={len(min2_len4_canon)} | equal={union_2sp_4 == min2_len4_canon}")

    # 2. Load all partition sets
    B_ids = set()
    B_lines = []
    with open(os.path.join(CAT, "biestables4.txt")) as f:
        for line in f:
            if not line.strip():
                continue
            B_lines.append(line.strip())
            B_ids.add(int(line.split("|")[0]))
    C_ids = set(json.loads(l)[0] for l in gzip.open(os.path.join(CAT, "conos4.jsonl.gz"), "rt"))
    P_ids = {int(k) for k in json.load(open(os.path.join(CAT, "polinomio4.json")))}
    M_ids = set(json.loads(l)[0] for l in gzip.open(os.path.join(CAT, "medio4.jsonl.gz"), "rt"))
    M_txt = {int(l.split()[0]) for l in open(os.path.join(CAT, "redes_medio4.txt")) if l.strip()}
    ND_txt = [l.strip() for l in open(os.path.join(CAT, "no_decididas4.txt")) if l.strip()]

    all_ids = set(R4)
    print(f"SETS: B={len(B_ids)}, C={len(C_ids)}, P={len(P_ids)}, P-C={len(P_ids - C_ids)}, P&C={len(P_ids & C_ids)}, "
          f"M={len(M_ids)}, M_txt_eq={M_ids == M_txt}, pl_nonbist={len(pl_nonbist)}, pl_bist_in_B={len(pl_bist & B_ids)}/{len(pl_bist)}, ND={len(ND_txt)}")
    print(f"OVERLAPS: B&C={len(B_ids & C_ids)}, B&P={len(B_ids & P_ids)}, B&M={len(B_ids & M_ids)}, B&pl_nb={len(B_ids & pl_nonbist)}, "
          f"C&M={len(C_ids & M_ids)}, C&pl_nb={len(C_ids & pl_nonbist)}, P&M={len(P_ids & M_ids)}, P&pl_nb={len(P_ids & pl_nonbist)}, M&pl_nb={len(M_ids & pl_nonbist)}")
    covered = B_ids | C_ids | P_ids | M_ids | pl_nonbist
    print(f"UNION={len(covered)} / {len(all_ids)}, missing={len(all_ids - covered)}, extra={len(covered - all_ids)}")
    print(f"BALANCE global4: entran={len(all_ids)} | biest={len(B_ids)} | conos={len(C_ids)} | solo_poli={len(P_ids - C_ids)} | "
          f"planas_nb={len(pl_nonbist)} | medio={len(M_ids)} | sin_decidir={len(all_ids - covered)}")

    # 3. Check autonomous species on P (54) and M (67)
    p_aut = [cid for cid in P_ids if aut_species(R4[cid])]
    m_aut = [cid for cid in M_ids if aut_species(R4[cid])]
    print(f"AUT CHECK: poly4 with aut={len(p_aut)} ({p_aut[:5]}), medio4 with aut={len(m_aut)} ({m_aut[:5]})")

    # 4. Exact rational verification of ALL 6 767 witnesses in biestables4.txt
    w4_ok = 0
    w4_bad = []
    e_stats = Counter()
    for line in B_lines:
        parts = [p.strip() for p in line.split("|")]
        cid = int(parts[0])
        y = [Fraction(s) for s in parts[1].split()]
        k = [Fraction(s) for s in parts[2].split()]
        u = [Fraction(s) for s in parts[3].split()]
        d = [Fraction(s) for s in parts[4].split()]
        ok, msg = check_witness_exact(R4[cid], y, k, u, d)
        if ok:
            w4_ok += 1
            E = sum(1 for v in y if v == 1)
            e_stats[E] += 1
        else:
            w4_bad.append((cid, msg))
    print(f"BALANCE biestables4 witnesses: entran={len(B_lines)} | OK={w4_ok} | bad={len(w4_bad)} | E_count_dist={dict(e_stats)}")

    # 5. Exact rational verification of biestables5_muestra.txt
    b5_lines = [l.strip() for l in open(os.path.join(CAT, "biestables5_muestra.txt")) if l.strip()]
    b5_ok = 0
    b5_bad = []
    b5_classes = set()
    for idx, line in enumerate(b5_lines):
        parts = [p.strip() for p in line.split("|")]
        net = tuple(map(int, parts[0].split()))
        y = [Fraction(s) for s in parts[1].split()]
        k = [Fraction(s) for s in parts[2].split()]
        u = [Fraction(s) for s in parts[3].split()]
        d = [Fraction(s) for s in parts[4].split()]
        ok, msg = check_witness_exact(net, y, k, u, d)
        if ok:
            b5_ok += 1
            b5_classes.add(canon(net))
        else:
            b5_bad.append((idx, msg))
    print(f"BALANCE biestables5_muestra: entran={len(b5_lines)} | OK={b5_ok} | bad={len(b5_bad)} | distinct_classes={len(b5_classes)}")

    # 6. Check paper appendix/table counts
    app_min = open(os.path.join(PAPER, "app_min.tex")).read()
    app_medio = open(os.path.join(PAPER, "app_medio.tex")).read()
    tab_medio = open(os.path.join(PAPER, "tab_medio.tex")).read()
    print(f"PAPER TEX COUNTS: app_min \\at={app_min.count(r'\at{')} | app_medio \\at={app_medio.count(r'\at{')}")
    print("tab_medio.tex:\n" + tab_medio.strip())


if __name__ == "__main__":
    main()
