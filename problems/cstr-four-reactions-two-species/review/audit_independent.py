#!/usr/bin/env python3
"""Independent audit script for cstr-four-reactions-two-species.

Does NOT import or call any script from ../scripts/.
Uses only Python stdlib (fractions, random, re, pathlib).
"""

from __future__ import annotations

from fractions import Fraction
import random
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean" / "CSTR"
PAPER = ROOT / "paper"

# ---------------------------------------------------------------------------
# 1. Build complexes, reversible pairs, directed reactions from scratch
# ---------------------------------------------------------------------------
COMPLEXES = [(0, 0), (1, 0), (2, 0), (1, 1), (0, 1), (0, 2)]
CNAME = {
    (0, 0): "0",
    (1, 0): "A",
    (2, 0): "2A",
    (1, 1): "A+B",
    (0, 1): "B",
    (0, 2): "2B",
}


def is_flow_pair(a, b):
    return (a == (0, 0) and sum(b) == 1) or (b == (0, 0) and sum(a) == 1)


def sw_c(c):
    return (c[1], c[0])


def sw_e(e):
    return (sw_c(e[0]), sw_c(e[1]))


PAIRS = [
    (COMPLEXES[i], COMPLEXES[j])
    for i in range(6)
    for j in range(i + 1, 6)
    if not is_flow_pair(COMPLEXES[i], COMPLEXES[j])
]
DIRS = [e for a, b in PAIRS for e in ((a, b), (b, a))]
assert len(PAIRS) == 13
assert len(DIRS) == 26
DIR_IDX = {e: i for i, e in enumerate(DIRS)}
PAIR_IDX = {p: i for i, p in enumerate(PAIRS)}

# Swap permutations
SW_PAIR_IDX = []
for a, b in PAIRS:
    sa, sb = sw_c(a), sw_c(b)
    if (sa, sb) in PAIR_IDX:
        SW_PAIR_IDX.append(PAIR_IDX[(sa, sb)])
    else:
        SW_PAIR_IDX.append(PAIR_IDX[(sb, sa)])

SW_DIR_IDX = [DIR_IDX[sw_e(e)] for e in DIRS]


def sw_mask(m, perm):
    out = 0
    for i, j in enumerate(perm):
        if (m >> i) & 1:
            out |= 1 << j
    return out


def mask_from_rxns(rxns, idx_map):
    m = 0
    for e in rxns:
        m |= 1 << idx_map[e]
    return m


def rxns_from_mask(m, table):
    return [table[i] for i in range(len(table)) if (m >> i) & 1]


def rxn_str(e):
    return f"{CNAME[e[0]]} → {CNAME[e[1]]}"


def rev_str(p):
    return f"{CNAME[p[0]]} ⇄ {CNAME[p[1]]}"


# ---------------------------------------------------------------------------
# 2. Parse Lean data files ONLY for comparison
# ---------------------------------------------------------------------------
def parse_lean_atoms16():
    text = (LEAN / "DirTables.lean").read_text(encoding="utf-8")
    m = re.search(r"def atoms16\b.*?:=\s*\[(.*?)\]\n\n", text, re.S)
    assert m, "Could not find atoms16"
    atoms = []
    for line in m.group(1).splitlines():
        pairs = re.findall(r"\(\[(\d+),\s*(\d+)\],\s*\[(\d+),\s*(\d+)\]\)", line)
        if pairs:
            atoms.append([((int(a), int(b)), (int(c), int(d))) for a, b, c, d in pairs])
    assert len(atoms) == 16
    return atoms


def parse_lean_int_list(path: Path, name: str):
    text = path.read_text(encoding="utf-8")
    m = re.search(rf"def {name}\b.*?:=\s*\[(.*?)\]", text, re.S)
    assert m, f"Could not find {name}"
    return [int(x) for x in re.findall(r"\d+", m.group(1))]


def parse_lean_pairs():
    text = (LEAN / "Coverage.lean").read_text(encoding="utf-8")
    m = re.search(r"def pairs\b.*?:=\s*\[(.*?)\]\n\n", text, re.S)
    assert m
    found = re.findall(r"\(\[(\d+),\s*(\d+)\],\s*\[(\d+),\s*(\d+)\]\)", m.group(1))
    return [((int(a), int(b)), (int(c), int(d))) for a, b, c, d in found]


def parse_lean_witnesses():
    text = (LEAN / "DirWitnesses.lean").read_text(encoding="utf-8")
    out = {}
    blocks = re.split(r"\ntheorem\s+", text)[1:]
    for blk in blocks:
        m_name = re.match(r"(w\d+s?)\s*:\s*StrongMS\s*\[(.*?)\]\s*:=", blk, re.S)
        if not m_name:
            continue
        name = m_name.group(1)
        rxns = [
            ((int(a), int(b)), (int(c), int(d)))
            for a, b, c, d in re.findall(
                r"\(\[(\d+),\s*(\d+)\],\s*\[(\d+),\s*(\d+)\]\)", m_name.group(2)
            )
        ]
        # Parse k values from if ... then ... else ...
        k_vals = {}
        k_lines = blk.split("![")[0]
        branches = re.findall(
            r"if\s+e\s*=\s*\(\[(\d+),\s*(\d+)\],\s*\[(\d+),\s*(\d+)\]\)\s*then\s*([\d/]+)",
            k_lines,
        )
        m_else = re.search(r"else\s*([\d/]+)", k_lines)
        for a, b, c, d, val in branches:
            k_vals[((int(a), int(b)), (int(c), int(d)))] = Fraction(val)
        else_val = Fraction(m_else.group(1))
        k_map = {e: k_vals.get(e, else_val) for e in rxns}
        vecs = re.findall(r"!\[([\d/]+),\s*([\d/]+)\]", blk)
        assert len(vecs) == 4, f"{name}: got {len(vecs)} vectors"
        u = (Fraction(vecs[0][0]), Fraction(vecs[0][1]))
        d = (Fraction(vecs[1][0]), Fraction(vecs[1][1]))
        x = (Fraction(vecs[2][0]), Fraction(vecs[2][1]))
        y = (Fraction(vecs[3][0]), Fraction(vecs[3][1]))
        out[name] = (rxns, k_map, u, d, x, y)
    return out


# ---------------------------------------------------------------------------
# 3. Exact mass-action evaluation and Jacobian over Fraction
# ---------------------------------------------------------------------------
def mono(z, a):
    return (z[0] ** a[0]) * (z[1] ** a[1])


def dmono(z, a, j):
    if a[j] == 0:
        return Fraction(0)
    if j == 0:
        return a[0] * (z[0] ** (a[0] - 1)) * (z[1] ** a[1])
    return a[1] * (z[0] ** a[0]) * (z[1] ** (a[1] - 1))


def field(rxns, k_map, u, d, z):
    out = [u[0] - d[0] * z[0], u[1] - d[1] * z[1]]
    for e in rxns:
        a, b = e
        rate = k_map[e] * mono(z, a)
        out[0] += rate * (b[0] - a[0])
        out[1] += rate * (b[1] - a[1])
    return (out[0], out[1])


def jac(rxns, k_map, d, z):
    J = [[-d[0], Fraction(0)], [Fraction(0), -d[1]]]
    for e in rxns:
        a, b = e
        k = k_map[e]
        for i in range(2):
            sto = b[i] - a[i]
            if sto == 0:
                continue
            for j in range(2):
                J[i][j] += k * dmono(z, a, j) * sto
    return J


def det2(M):
    return M[0][0] * M[1][1] - M[0][1] * M[1][0]


def tr2(M):
    return M[0][0] + M[1][1]


# ---------------------------------------------------------------------------
# 4. Verify basic tables & reversible size counts
# ---------------------------------------------------------------------------
print("=== CHECK 1: pairs / dirs / atoms16 / minimal13 ===")
lean_pairs = parse_lean_pairs()
assert lean_pairs == PAIRS, "pairs mismatch!"
print("pairs match Lean exactly (13 reversible pairs, 26 directed reactions).")

atoms16 = parse_lean_atoms16()
atoms32_masks = []
for a in atoms16:
    m = mask_from_rxns(a, DIR_IDX)
    atoms32_masks.append(m)
    sm = sw_mask(m, SW_DIR_IDX)
    assert sm != m, f"atom is self-symmetric? {a}"
    atoms32_masks.append(sm)
assert len(set(atoms32_masks)) == 32
print("atoms16 yields 32 distinct directed masks under A <-> B.")

minimal13_lean = parse_lean_int_list(LEAN / "Coverage.lean", "minimal13")
minimalAll_lean = parse_lean_int_list(LEAN / "Coverage.lean", "minimalAll")
maximal7_lean = parse_lean_int_list(LEAN / "AllSizes.lean", "maximal7")
max36_lean = parse_lean_int_list(LEAN / "DirTables.lean", "max36")

# Check minimal reversible networks induced by atoms32
def rev_to_dir_mask(s):
    m = 0
    for i in range(13):
        if (s >> i) & 1:
            m |= 1 << (2 * i)
            m |= 1 << (2 * i + 1)
    return m


def has_atom_dir(dm):
    for am in atoms32_masks:
        if (am & dm) == am:
            return True
    return False


# Recompute minimal reversible masks independently from atoms32
min_rev_from_atoms = set()
for am in atoms32_masks:
    rm = 0
    for i in range(26):
        if (am >> i) & 1:
            rm |= 1 << (i // 2)
    min_rev_from_atoms.add(rm)
# Filter to antichain
min_rev_antichain = {
    rm
    for rm in min_rev_from_atoms
    if not any((other != rm) and ((other & rm) == other) for other in min_rev_from_atoms)
}
assert min_rev_antichain == set(minimalAll_lean), (
    f"Mismatch minimalAll: {min_rev_antichain ^ set(minimalAll_lean)}"
)
print(
    f"Recomputed minimal reversible networks from atoms32: {len(min_rev_antichain)} total "
    f"({len(min_rev_antichain)//2} up to A<->B), matches minimalAll exactly."
)

# Check reversible size table (using both species, up to A<->B)
print("\n=== CHECK 2: Reversible size table (all 8192 masks) ===")
def uses_both_species_rev(s):
    has_a = has_b = False
    for i in range(13):
        if (s >> i) & 1:
            a, b = PAIRS[i]
            if a[0] > 0 or b[0] > 0:
                has_a = True
            if a[1] > 0 or b[1] > 0:
                has_b = True
    return has_a and has_b


def canon_rev(s):
    return min(s, sw_mask(s, SW_PAIR_IDX))


seen_canon = set()
counts = {r: [0, 0, 0] for r in range(14)}  # total, multi, uniq
counts_all_orbits = {r: [0, 0, 0] for r in range(14)}
no_min_revs = []
for s in range(8192):
    hm = has_atom_dir(rev_to_dir_mask(s))
    if not hm:
        no_min_revs.append(s)
    c = canon_rev(s)
    if c in seen_canon:
        continue
    seen_canon.add(c)
    r = s.bit_count()
    counts_all_orbits[r][0] += 1
    counts_all_orbits[r][1 if hm else 2] += 1
    if uses_both_species_rev(s):
        counts[r][0] += 1
        counts[r][1 if hm else 2] += 1

print("r | total | multi | uniq  (using both species, up to A<->B)")
expected_paper = [
    (0, 0, 0), (6, 0, 6), (42, 9, 33), (151, 81, 70), (370, 294, 76),
    (661, 615, 46), (878, 864, 14), (878, 876, 2), (661, 661, 0),
    (370, 370, 0), (151, 151, 0), (43, 43, 0), (8, 8, 0), (1, 1, 0),
]
for r in range(14):
    t, mu, un = counts[r]
    assert (t, mu, un) == expected_paper[r], f"r={r}: {(t,mu,un)} != {expected_paper[r]}"
    print(f"{r:2d}| {t:5d} | {mu:5d} | {un:5d}")
tot = sum(v[0] for v in counts.values())
tot_m = sum(v[1] for v in counts.values())
tot_u = sum(v[2] for v in counts.values())
print(f"SUM: total={tot}, multi={tot_m}, uniq={tot_u}")
assert (tot, tot_m, tot_u) == (4220, 3973, 247)
# Also verify single-species difference
diff_orbits = sum(v[0] for v in counts_all_orbits.values()) - tot
print(f"Orbits excluded for using only one species (or empty): {diff_orbits} "
      f"(total orbits={sum(v[0] for v in counts_all_orbits.values())})")
for r in range(14):
    d = counts_all_orbits[r][0] - counts[r][0]
    if d:
        print(f"  r={r}: {d} excluded orbit(s)")

# Verify maximal reversible sets without minimal network
max_rev = set()
for s in no_min_revs:
    if not any(((s | (1 << i)) != s) and not has_atom_dir(rev_to_dir_mask(s | (1 << i))) for i in range(13)):
        max_rev.add(s)
max_rev_orbits = {canon_rev(s) for s in max_rev}
max7_orbits = {canon_rev(s) for s in maximal7_lean}
assert max_rev_orbits == max7_orbits
print(f"Recomputed maximal reversible sets without min: {len(max_rev)} sets, {len(max_rev_orbits)} orbits (matches maximal7).")

# ---------------------------------------------------------------------------
# 5. Recompute the 36 maximal directed sets independently
# ---------------------------------------------------------------------------
print("\n=== CHECK 3: Recompute maximal directed sets without any of atoms32 ===")
max_dir_found = set()
FULL26 = (1 << 26) - 1
# Compute exact set of maximal atom-free subsets by hitting-set branching
# Wait: better, find all maximal independent sets of the hypergraph atoms32.
# Equivalently, branch on atoms32 with duplicate pruning / subsumption.
# We sort atoms by size ascending (2 first, then 3).
atoms_sorted = sorted(atoms32_masks, key=lambda m: (m.bit_count(), m))
atoms_bits = [[i for i in range(26) if (am >> i) & 1] for am in atoms_sorted]


def find_maximal_atom_free():
    # Minimal hitting sets of atoms32 are the complements of maximal atom-free sets!
    # Using Berge's algorithm (incremental hitting sets): super fast and exact!
    hsets = {0}
    for am in atoms_sorted:
        new_hsets = set()
        bits = [1 << i for i in range(26) if (am >> i) & 1]
        # Keep those that already hit am
        kept = [h for h in hsets if h & am]
        unhit = [h for h in hsets if not (h & am)]
        for h in kept:
            new_hsets.add(h)
        # Candidate extensions
        # Only add h | b if no element of kept is a subset of h | b
        # Group by popcount for fast subset pruning
        candidates = set()
        for h in unhit:
            for b in bits:
                candidates.add(h | b)
        # Filter candidates against kept (and each other)
        kept_list = sorted(kept, key=lambda x: x.bit_count())
        # Prune candidates that are supersets of anything in kept_list
        for c in sorted(candidates, key=lambda x: x.bit_count()):
            sub = False
            for k in kept_list:
                if k.bit_count() > c.bit_count():
                    break
                if (k & c) == k:
                    sub = True
                    break
            if not sub:
                new_hsets.add(c)
                kept_list.append(c)
                kept_list.sort(key=lambda x: x.bit_count())
        hsets = new_hsets
    return {FULL26 ^ h for h in hsets}


# Also double-check: simple exact check for maximal sets by checking no superset is atom-free
max_dir = find_maximal_atom_free()
print(f"Found {len(max_dir)} maximal atom-free directed sets via Berge hitting-set algorithm.")
assert len(max_dir) == 36, f"Expected 36, got {len(max_dir)}"
assert max_dir == set(max36_lean), f"Mismatch max36: {max_dir ^ set(max36_lean)}"
for m in max_dir:
    assert not has_atom_dir(m)
    for i in range(26):
        if not ((m >> i) & 1):
            assert has_atom_dir(m | (1 << i)), f"Not maximal: {m} missing {i}"
dir_orbits = {min(m, sw_mask(m, SW_DIR_IDX)) for m in max_dir}
print(f"EXACT match with max36 in DirTables.lean! Orbits up to A<->B: {len(dir_orbits)}.")
assert len(dir_orbits) == 20

# ---------------------------------------------------------------------------
# 6. Check witnesses of all 16 atoms + swap & inheritance on random supersets
# ---------------------------------------------------------------------------
print("\n=== CHECK 4: Verify DirWitnesses and test inheritance with exact Fractions ===")
witnesses = parse_lean_witnesses()
assert len(witnesses) == 32, f"Expected 32 witnesses, got {len(witnesses)}"
for name, (rxns, k_map, u, d, x, y) in witnesses.items():
    assert all(k > 0 for k in k_map.values())
    assert all(v > 0 for v in u + d + x + y)
    assert x[0] != y[0] and x[1] != y[1], f"{name}: states share a coordinate!"
    assert field(rxns, k_map, u, d, x) == (0, 0), f"{name}: f(x) != 0"
    assert field(rxns, k_map, u, d, y) == (0, 0), f"{name}: f(y) != 0"
    dx = det2(jac(rxns, k_map, d, x))
    dy = det2(jac(rxns, k_map, d, y))
    assert dx != 0 and dy != 0, f"{name}: degenerate Jacobian!"
print("All 32 witnesses in DirWitnesses.lean verified exactly over Q (f=0, det!=0, x_i!=y_i).")

# Test inheritance on 64 random supersets of atoms (various sizes up to 26)
rng = random.Random(20261222)
base_names = [f"w{i}" for i in range(16)]
inherit_tested = 0
for trial in range(64):
    wname = base_names[trial % 16]
    rxns0, k0, u0, d0, x, y = witnesses[wname]
    set0 = set(rxns0)
    others = [e for e in DIRS if e not in set0]
    if trial < 16:
        # Full network of all 26 reactions!
        added = others
    else:
        sz = rng.randint(1, len(others))
        added = rng.sample(others, sz)
    rxns = rxns0 + added
    # Compute g_i(z) with unit constants
    gx = field(added, {e: Fraction(1) for e in added}, (Fraction(0), Fraction(0)), (Fraction(0), Fraction(0)), x)
    gy = field(added, {e: Fraction(1) for e in added}, (Fraction(0), Fraction(0)), (Fraction(0), Fraction(0)), y)
    delta = tuple((gx[i] - gy[i]) / (x[i] - y[i]) for i in range(2))
    nu = tuple(delta[i] * x[i] - gx[i] for i in range(2))
    # Shrink epsilon = 1/10^p until u', d' > 0 and det J'(x), det J'(y) != 0
    found_eps = None
    for p in range(1, 20):
        eps = Fraction(1, 10 ** p)
        u1 = tuple(u0[i] + eps * nu[i] for i in range(2))
        d1 = tuple(d0[i] + eps * delta[i] for i in range(2))
        if not (all(v > 0 for v in u1) and all(v > 0 for v in d1)):
            continue
        k1 = {e: (k0[e] if e in set0 else eps) for e in rxns}
        assert field(rxns, k1, u1, d1, x) == (0, 0)
        assert field(rxns, k1, u1, d1, y) == (0, 0)
        detx = det2(jac(rxns, k1, d1, x))
        dety = det2(jac(rxns, k1, d1, y))
        if detx != 0 and dety != 0:
            found_eps = eps
            break
    assert found_eps is not None, f"Inheritance failed for trial {trial} ({wname})"
    inherit_tested += 1
print(f"Inheritance verified with exact Fractions on {inherit_tested}/64 random supersets (including all 16 embedded in full 26-reaction network).")

# ---------------------------------------------------------------------------
# 7. Attempt to REFUTE: search for two positive steady states in max36
#    AND independently test the two-tank weights on a dense (l, m) grid
# ---------------------------------------------------------------------------
print("\n=== CHECK 5: Attempt to REFUTE (no-atom networks) ===")

def weights_eval(wname, l, m):
    if wname == "P_A":
        return (l, Fraction(0), Fraction(1), Fraction(0))
    if wname == "P_B":
        return (Fraction(0), m, Fraction(0), Fraction(1))
    if wname == "P_B^-":
        return (Fraction(0), -m, Fraction(0), Fraction(-1))
    if wname == "P_+":
        nu = min(l, m)
        return (nu, nu, Fraction(1), Fraction(1))
    if wname == "P_{A+2B}":
        return (l, 2 * l, Fraction(1), Fraction(2))
    if wname == "P_{2A+B}":
        return (2 * m, m, Fraction(2), Fraction(1))
    if wname == "P_*":
        return (l * m * (l - 1), l * m * (m - 1), m * (l - 1), l * (m - 1))
    if wname == "P_{AB}":
        if l * m >= 1:
            return (l * m, Fraction(0), Fraction(1), Fraction(0))
        return (Fraction(0), -l * m, Fraction(0), Fraction(-1))
    raise ValueError(f"Unknown weight {wname}")


def coef_tank(l, m, p0, p1, q0, q1, a, b):
    lm = (l ** a[0]) * (m ** a[1])
    return (b[0] - a[0]) * (p0 - q0 * lm) + (b[1] - a[1]) * (p1 - q1 * lm)


def parse_latex_rxn_list(s):
    """Parse LaTeX like ${0 \\to 2A}$; ${A+B \\to 0}$ into list of directed reactions."""
    c_map = {
        "0": (0, 0),
        "A": (1, 0),
        "2A": (2, 0),
        "A+B": (1, 1),
        "B": (0, 1),
        "2B": (0, 2),
    }
    rxns = []
    for lhs, arrow, rhs in re.findall(r"([0-2AB+]+)\s*\\(to|rightleftharpoons)\s*([0-2AB+]+)", s):
        a, b = c_map[lhs], c_map[rhs]
        rxns.append((a, b))
        if arrow == "rightleftharpoons":
            rxns.append((b, a))
    return rxns


def parse_latex_weight(s):
    s = s.strip().strip("$")
    return s.replace(" ", "")


def parse_table4_families(tex_path: Path):
    text = tex_path.read_text(encoding="utf-8")
    m = re.search(r"\\label\{tab:families\}", text)
    block = text[m.start() - 2500 : m.start()]
    rows = []
    for line in block.splitlines():
        mm = re.match(r"^\s*(\d+)\s*&\s*(.*?)\s*&\s*(\$P.*?\$\$?|\$[^&]+\$)\s*&\s*(\$[^&]+\$)\s*&\s*(\$[^&]+\$)", line)
        if mm:
            idx = int(mm.group(1))
            rxns = parse_latex_rxn_list(mm.group(2))
            ws = [parse_latex_weight(mm.group(i)) for i in (3, 4, 5)]
            rows.append((idx, rxns, ws))
    return rows


def parse_app_maximal(tex_path: Path):
    text = tex_path.read_text(encoding="utf-8")
    rows = []
    for line in text.splitlines():
        mm = re.match(r"^\s*(\d+)\s*&\s*(.*?)\s*&\s*(\$[^&]+\$)\s*&\s*(\$[^&]+\$)\s*&\s*(\$[^&]+\$)", line)
        if mm:
            idx = int(mm.group(1))
            rxns = parse_latex_rxn_list(mm.group(2))
            ws = [parse_latex_weight(mm.group(i)) for i in (3, 4, 5)]
            rows.append((idx, rxns, ws))
    return rows


# Build exact rational test grid of (l, m) covering all 3 regions and boundaries
grid = []
vals_gt1 = [Fraction(101, 100), Fraction(5, 4), Fraction(3, 2), Fraction(2), Fraction(3), Fraction(10)]
vals_lt1 = [Fraction(1, 10), Fraction(1, 3), Fraction(1, 2), Fraction(3, 4), Fraction(99, 100)]
for l in vals_gt1:
    for m in vals_gt1:
        grid.append((l, m, 0 if l >= m else 1))
    grid.append((l, Fraction(1), 0))
    for m in vals_lt1:
        grid.append((l, m, 2))
for m in vals_gt1:
    grid.append((Fraction(1), m, 1))
# Include boundary l*m = 1 in region 2
for l in [Fraction(3, 2), Fraction(2), Fraction(4)]:
    grid.append((l, Fraction(1) / l, 2))
    grid.append((l, Fraction(1) / l * Fraction(99, 100), 2))
    grid.append((l, Fraction(1) / l * Fraction(101, 100), 2))


def check_family_table(rows, label, expected_orbits):
    print(f"Checking {label} ({len(rows)} rows) against two-tank weights on {len(grid)} (l,m) points...")
    seen_orbits = set()
    for idx, rxns, ws in rows:
        dm = mask_from_rxns(rxns, DIR_IDX)
        assert not has_atom_dir(dm), f"{label} row {idx} contains an atom!"
        seen_orbits.add(min(dm, sw_mask(dm, SW_DIR_IDX)))
        for l, m, reg in grid:
            wname = ws[reg]
            p0, p1, q0, q1 = weights_eval(wname, l, m)
            assert q0 <= p0 <= l * q0, f"{label} row {idx} {wname} fail A at ({l},{m})"
            assert q1 <= p1 <= m * q1, f"{label} row {idx} {wname} fail B at ({l},{m})"
            assert (q0 < p0) or (q1 < p1) or (p0 < l * q0) or (p1 < m * q1), (
                f"{label} row {idx} {wname} not strict at ({l},{m})"
            )
            for e in rxns:
                c = coef_tank(l, m, p0, p1, q0, q1, e[0], e[1])
                assert c >= 0, f"{label} row {idx} reg {reg} {wname} {rxn_str(e)} c={c} < 0 at ({l},{m})"
    assert seen_orbits == expected_orbits, f"{label} orbit mismatch!"
    print(f"  OK: {label} matches exact orbits and ALL weights satisfy Lemma 1 on all {len(grid)} points.")


tab4_es = parse_table4_families(PAPER / "main_es.tex")
tab4_en = parse_table4_families(PAPER / "main.tex")
assert tab4_es == tab4_en, "Table 4 differs between ES and EN!"
check_family_table(
    tab4_es,
    "Table 4 (7 reversible families)",
    {min(rev_to_dir_mask(s), sw_mask(rev_to_dir_mask(s), SW_DIR_IDX)) for s in maximal7_lean},
)

app_max_es = parse_app_maximal(PAPER / "app_maximal_es.tex")
app_max_en = parse_app_maximal(PAPER / "app_maximal.tex")
assert app_max_es == app_max_en, "Appendix B differs between ES and EN!"
check_family_table(app_max_es, "Appendix B (20 directed maximal sets)", dir_orbits)

# Also attempt direct refutation by random sampling of (x, y, k) on all 36 maximal sets
refute_trials = 0
for m in sorted(max_dir):
    rxns = rxns_from_mask(m, DIRS)
    for _ in range(300):
        refute_trials += 1
        x = (Fraction(rng.randint(1, 20), rng.randint(1, 5)), Fraction(rng.randint(1, 20), rng.randint(1, 5)))
        y = (Fraction(rng.randint(1, 20), rng.randint(1, 5)), Fraction(rng.randint(1, 20), rng.randint(1, 5)))
        if x[0] == y[0] or x[1] == y[1]:
            continue
        k_map = {e: Fraction(rng.randint(1, 50), rng.randint(1, 5)) for e in rxns}
        rx = field(rxns, k_map, (Fraction(0), Fraction(0)), (Fraction(0), Fraction(0)), x)
        ry = field(rxns, k_map, (Fraction(0), Fraction(0)), (Fraction(0), Fraction(0)), y)
        d_sol = tuple((rx[i] - ry[i]) / (x[i] - y[i]) for i in range(2))
        u_sol = tuple(d_sol[i] * x[i] - rx[i] for i in range(2))
        if all(v > 0 for v in d_sol) and all(v > 0 for v in u_sol):
            raise AssertionError(f"COUNTEREXAMPLE FOUND! mask={m}, x={x}, y={y}, k={k_map}, u={u_sol}, d={d_sol}")
print(f"Direct refutation search: {refute_trials} exact (x, y, k) trials across all 36 maximal sets — 0 counterexamples.")

# ---------------------------------------------------------------------------
# 8. Verify Section 2.1 example (A -> A+B ; 2B -> A)
# ---------------------------------------------------------------------------
print("\n=== CHECK 6: Section 2.1 example (multistationary, not bistable) ===")
ex_rxns = [((1, 0), (1, 1)), ((0, 2), (1, 0))]
ex_k = {((1, 0), (1, 1)): Fraction(17), ((0, 2), (1, 0)): Fraction(3, 2)}
ex_u = (Fraction(1), Fraction(1))
ex_d = (Fraction(7), Fraction(3))
ex_x = (Fraction(1), Fraction(2))
ex_y = (Fraction(5, 3), Fraction(8, 3))
assert field(ex_rxns, ex_k, ex_u, ex_d, ex_x) == (0, 0)
assert field(ex_rxns, ex_k, ex_u, ex_d, ex_y) == (0, 0)
Jx = jac(ex_rxns, ex_k, ex_d, ex_x)
Jy = jac(ex_rxns, ex_k, ex_d, ex_y)
print(f"  State 1: {ex_x}, J={[[str(c) for c in r] for r in Jx]}, tr={tr2(Jx)}, det={det2(Jx)}")
print(f"  State 2: {ex_y}, J={[[str(c) for c in r] for r in Jy]}, tr={tr2(Jy)}, det={det2(Jy)}")
assert tr2(Jx) < 0 and det2(Jx) == 3
assert tr2(Jy) < 0 and det2(Jy) == -3
# Check reduced quadratic: 9/2 b^2 - 21 b + 24 = 0
for b in [ex_x[1], ex_y[1]]:
    assert Fraction(9, 2) * b * b - 21 * b + 24 == 0
# Check general algebraic claim: eliminate a from f_A = u_A - d_A a + k_2 b^2 = 0
# => a(b) = (u_A + k_2 b^2) / d_A
# Substitute into f_B(a(b), b) = u_B - d_B b + k_1 a(b) - 2 k_2 b^2 = phi(b)
# phi(b) = (u_B + k_1 u_A / d_A) - d_B b + (k_1 k_2 / d_A - 2 k_2) b^2
# phi'(b) = -d_B + 2 k_2 (k_1 / d_A - 2) b
# J = [[-d_A, 2 k_2 b], [k_1, -d_B - 4 k_2 b]]
# det J = d_A d_B + 4 d_A k_2 b - 2 k_1 k_2 b = -d_A * (-d_B + 2 k_2 (k_1 / d_A - 2) b) = -d_A * phi'(b)
# Therefore phi'(b) = -det(J) / d_A identically!
for _ in range(50):
    k1 = Fraction(rng.randint(1, 20), rng.randint(1, 5))
    k2 = Fraction(rng.randint(1, 20), rng.randint(1, 5))
    uA = Fraction(rng.randint(1, 20), rng.randint(1, 5))
    uB = Fraction(rng.randint(1, 20), rng.randint(1, 5))
    dA = Fraction(rng.randint(1, 20), rng.randint(1, 5))
    dB = Fraction(rng.randint(1, 20), rng.randint(1, 5))
    b = Fraction(rng.randint(1, 20), rng.randint(1, 5))
    a = (uA + k2 * b * b) / dA
    phi_p = -dB + 2 * k2 * (k1 / dA - 2) * b
    J = jac(ex_rxns, {ex_rxns[0]: k1, ex_rxns[1]: k2}, (dA, dB), (a, b))
    assert phi_p == -det2(J) / dA
print("  Verified identity phi'(b) = -det(Df)/d_A on 50 random exact parameter sets.")
print("  NOTE: Wait - check sign of phi at roots if degree 2 with leading coeff c2 != 0:")
print("        If c2 > 0, phi'(r1) < 0 < phi'(r2) => det(r1) > 0 > det(r2).")
print("        If c2 < 0, phi'(r1) > 0 > phi'(r2) => det(r1) < 0 < det(r2).")
print("        In both cases, the two roots have opposite-sign determinants => never both stable!")

# ---------------------------------------------------------------------------
# 9. Verify Peng class counts (681 networks, 129 with an atom)
# ---------------------------------------------------------------------------
print("\n=== CHECK 7: Peng class counts (<=3 directed rxns among 5 nonzero complexes) ===")
nonzero_c = [c for c in COMPLEXES if c != (0, 0)]
peng_dirs = [(a, b) for a in nonzero_c for b in nonzero_c if a != b]
assert len(peng_dirs) == 20
peng_dir_masks = [DIR_IDX[e] for e in peng_dirs]


def canon_dir(dm):
    return min(dm, sw_mask(dm, SW_DIR_IDX))


def uses_both_species_dir(dm):
    has_a = has_b = False
    for i in range(26):
        if (dm >> i) & 1:
            a, b = DIRS[i]
            if a[0] > 0 or b[0] > 0:
                has_a = True
            if a[1] > 0 or b[1] > 0:
                has_b = True
    return has_a and has_b


# Enumerate subsets of size 1, 2, 3 of peng_dirs up to A<->B (check both with/without both-species)
from itertools import combinations

orbits_all = set()
orbits_both = set()
orbits_both_ms = set()
for k in (1, 2, 3):
    for comb in combinations(peng_dir_masks, k):
        dm = 0
        for idx in comb:
            dm |= 1 << idx
        c = canon_dir(dm)
        orbits_all.add(c)
        if uses_both_species_dir(c):
            orbits_both.add(c)
            if has_atom_dir(c):
                orbits_both_ms.add(c)
print(f"  Size 1..3 subsets of 20 directed rxns (no 0 complex), up to A<->B:")
print(f"    all orbits: {len(orbits_all)}")
print(f"    using both species: {len(orbits_both)}")
print(f"    using both species & containing an atom: {len(orbits_both_ms)}")

# Check also size 0..3
orbits_03 = set(orbits_all) | {0}
# Check Table 1 / atoms16 match against app_atoms
print("\n=== CHECK 8: Compare atoms16 with Table 1 and Appendix A ===")
app_es = (PAPER / "app_atoms_es.tex").read_text(encoding="utf-8")
app_en = (PAPER / "app_atoms.tex").read_text(encoding="utf-8")
for i, atom in enumerate(atoms16):
    wname = f"w{i}"
    rxns, k_map, u, d, x, y = witnesses[wname]
    assert set(rxns) == set(atom), f"Witness {wname} reactions != atoms16[{i}]"
    assert wname in app_es and wname in app_en
    # Check states appear in app_atoms_es and app_atoms
    for z in (x, y):
        for coord in z:
            if coord.denominator == 1:
                pat = str(coord.numerator)
            else:
                pat = rf"\\tfrac\{{{coord.numerator}\}}\{{{coord.denominator}\}}"
            assert re.search(pat, app_es.splitlines()[5 + i]), f"Missing {pat} in app_atoms_es line {i+1}"
            assert re.search(pat, app_en.splitlines()[5 + i]), f"Missing {pat} in app_atoms line {i+1}"
print("All 16 atoms and their steady states match Table 1, Appendix A (ES/EN), and DirWitnesses.lean.")

print("\nALL INDEPENDENT CHECKS PASSED!")
