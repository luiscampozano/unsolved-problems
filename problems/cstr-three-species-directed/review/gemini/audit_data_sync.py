#!/usr/bin/env python3
"""Independent consistency audit between:
  - catalog/atomos.json, biestables.json, no_biestables.json, pesos.json
  - lean/CSTR3/AtomData.lean, BistData.lean, Table.lean
  - paper/app_atoms.tex, paper/tab22.tex
  - Claim F: 404 minimal reversible networks, max 48 reactions / max 15 rev pairs
  - Exact count of 1-species / 2-species / 3-species atoms, 1,237 notion-E atoms,
    519 / 3130 / 3201 / 487 cone certificate counts.
Imports NOTHING from scripts/.
"""
import itertools
import json
import os
import re
from collections import Counter

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
CAT = os.path.join(ROOT, "catalog")
LEAN = os.path.join(ROOT, "lean", "CSTR3")
PAPER = os.path.join(ROOT, "paper")

CX = [(a, b, c) for a in range(3) for b in range(3) for c in range(3) if a + b + c <= 2]
CX.sort(key=lambda t: (sum(t), -t[0], -t[1], -t[2]))
RX = [
    (s, d)
    for s in CX
    for d in CX
    if s != d and not (sum(s) == 0 and sum(d) == 1) and not (sum(s) == 1 and sum(d) == 0)
]
RX_IDX = {r: i for i, r in enumerate(RX)}
PERMS = list(itertools.permutations(range(3)))
P_RX = [
    [RX_IDX[(tuple(s[p[i]] for i in range(3)), tuple(d[p[i]] for i in range(3)))] for s, d in RX]
    for p in PERMS
]


def canon(net):
    return min(tuple(sorted(mp[r] for r in net)) for mp in P_RX)


def orbit(net):
    return {frozenset(mp[r] for r in net) for mp in P_RX}


def species_used(net):
    used = set()
    for r in net:
        s, d = RX[r]
        for i in range(3):
            if s[i] != 0 or d[i] != 0:
                used.add(i)
    return len(used)


# 1. AtomData.lean vs catalog/atomos.json
atoms = json.load(open(os.path.join(CAT, "atomos.json")))
atom_data_txt = open(os.path.join(LEAN, "AtomData.lean")).read()
# Parse hex/dec packed atomsP from AtomData.lean
m = re.search(r"def atomsP\s*:\s*ℕ\s*:=\s*(\d+|0x[0-9a-fA-F]+)", atom_data_txt)
if m:
    val = int(m.group(1), 0)
    mask84 = (1 << 84) - 1
    lean_atoms = []
    for q in range(1292):
        bits = (val >> (84 * q)) & mask84
        lean_atoms.append([i for i in range(84) if (bits >> i) & 1])
    cat_atoms = [sorted(a["r"]) for a in atoms]
    print(f"[CHECK] AtomData.lean vs atomos.json: exact match = {lean_atoms == cat_atoms}")
    if lean_atoms != cat_atoms:
        diffs = [i for i in range(1292) if lean_atoms[i] != cat_atoms[i]]
        print("  DIFFS at indices:", diffs[:10])
else:
    print("[WARN] Could not parse atomsP directly from AtomData.lean")
    # Print first few lines of AtomData.lean
    print("  head:", atom_data_txt[:300])

# 2. BistData.lean vs catalog/biestables.json
bist = json.load(open(os.path.join(CAT, "biestables.json")))
bist_txt = open(os.path.join(LEAN, "BistData.lean")).read()
bw_qs = [int(x) for x in re.findall(r"⟨(\d+),", bist_txt)]
cat_qs = [x["id"] - 1 for x in bist]
print(f"[CHECK] BistData.lean ids vs biestables.json: len={len(bw_qs)} vs {len(cat_qs)}, exact match = {bw_qs == cat_qs}")

# 3. app_atoms.tex entry count & bistable/non-bistable marks
app_txt = open(os.path.join(PAPER, "app_atoms.tex")).read()
entries = re.findall(r"\\at\{([^}]+)\}\{", app_txt)
n_star = sum(1 for e in entries if "*" in e or "\\ast" in e or "★" in e)
n_circ = sum(1 for e in entries if "circ" in e or "○" in e or "o" in e)
print(f"[CHECK] paper/app_atoms.tex: total \\at entries = {len(entries)}, with * = {n_star}, with circ = {n_circ}")
print("  sample entries:", entries[:5], "...", entries[10:15])

# Check exact symbols used in app_atoms.tex
bist_marks = Counter(re.sub(r"\d+", "", e) for e in entries)
print("  mark distribution:", dict(bist_marks))

# 4. Size table & species count & notion (E) count
sz_all = Counter(len(a["r"]) for a in atoms)
sz_2sp = Counter(len(a["r"]) for a in atoms if species_used(a["r"]) == 2)
sz_3sp = Counter(len(a["r"]) for a in atoms if species_used(a["r"]) == 3)
sz_1sp = Counter(len(a["r"]) for a in atoms if species_used(a["r"]) == 1)
bist_ids = {x["id"] for x in bist}
sz_bist = Counter(len(a["r"]) for a in atoms if a["id"] in bist_ids)
print(f"[CHECK] Atom sizes: all={dict(sorted(sz_all.items()))}")
print(f"[CHECK] By species used: 1sp={dict(sorted(sz_1sp.items()))}, 2sp={dict(sorted(sz_2sp.items()))}, 3sp={dict(sorted(sz_3sp.items()))}")
print(f"[CHECK] Bistable by size: {dict(sorted(sz_bist.items()))}")

# Notion (E): embedded subnetwork by deleting species
def delete_species(net, e):
    out = set()
    for r in net:
        s, d = RX[r]
        s2 = tuple(0 if i == e else s[i] for i in range(3))
        d2 = tuple(0 if i == e else d[i] for i in range(3))
        if s2 == d2:
            continue
        if (sum(s2) == 0 and sum(d2) == 1) or (sum(s2) == 1 and sum(d2) == 0):
            continue
        out.add(RX_IDX[(s2, d2)])
    return out

atom_orbits = set().union(*[orbit(a["r"]) for a in atoms])
minimal_E = []
for a in atoms:
    net = a["r"]
    has_proper_E = False
    for e in range(3):
        if not any(RX[r][0][e] or RX[r][1][e] for r in net):
            continue
        red = delete_species(net, e)
        # Check if any atom orbit is a subset of red
        if any(ob <= red for ob in atom_orbits):
            has_proper_E = True
            break
    if not has_proper_E:
        minimal_E.append(a["id"])
print(f"[CHECK] Notion (E) minimal atoms count: {len(minimal_E)} (paper claims 1,237)")

# 5. Cone certificate counts in conos.jsonl (paper claims 519 atoms, 3,130 pairs, 3,201 cases, 487 deductions)
conos_lines = open(os.path.join(CAT, "conos.jsonl")).readlines()
n_atoms_c = len(conos_lines)
n_pairs_c = 0
n_cases_c = 0
n_ded_c = 0
for line in conos_lines:
    aid, ce = json.loads(line)
    n_pairs_c += len(ce)
    for n2, k, leaves in ce:
        n_cases_c += len(leaves)
        for z, C, asu, der in leaves:
            n_ded_c += len(der)
print(f"[CHECK] catalog/conos.jsonl: atoms={n_atoms_c}, pairs={n_pairs_c}, cases={n_cases_c}, deductions={n_ded_c}")
print("  (paper claims: 519 atoms, 3,130 pairs, 3,201 cases, 487 deductions)")

# 6. Check pesos.json counts and atom 113 / 110, 119, 120, 121 witness properties
W = json.load(open(os.path.join(CAT, "pesos.json")))
print(f"[CHECK] catalog/pesos.json: strata={len(W['estratos'])}, weights={len(W['pesos'])} (paper claims 69, 1,499)")

# Check 1-species-equal witnesses in atomos.json
eq_ids = []
for a in atoms:
    y = a.get("y") or a.get("l")
    if y and any(s == "1" for s in y):
        eq_ids.append(a["id"])
print(f"[CHECK] Witnesses in atomos.json with some y_i == 1: count={len(eq_ids)} (paper claims 20: 16 2sp + 110,119,120,121)")
eq_3sp = [i for i in eq_ids if species_used(atoms[i - 1]["r"]) == 3]
print(f"  3-species ids with y_i == 1: {eq_3sp}")

# 7. Check Claim F: 404 minimal reversible networks
rev_pairs = []
rev_seen = set()
for i, (s, d) in enumerate(RX):
    if i in rev_seen:
        continue
    j = RX_IDX[(d, s)]
    rev_pairs.append((i, j))
    rev_seen.add(i); rev_seen.add(j)
assert len(rev_pairs) == 42
rev_map = {}
for pi, (i, j) in enumerate(rev_pairs):
    rev_map[i] = pi; rev_map[j] = pi

def rev_closure_mask(net):
    m = 0
    for r in net:
        m |= (1 << rev_map[r])
    return m

# Minimum reversible networks containing at least one atom:
# For each atom orbit, take the set of reversible pairs it uses
cand_rev = {}
for a in atoms:
    pm = rev_closure_mask(a["r"])
    # canonicalize pair set under S3
    rx_set = set()
    for pi in range(42):
        if (pm >> pi) & 1:
            rx_set.update(rev_pairs[pi])
    c = canon(rx_set)
    cand_rev[c] = sum(1 for pi in range(42) if (pm >> pi) & 1)

# Filter to inclusion-minimal reversible networks
all_rev_orbits = [(c, sz, set().union(*[orbit(c)])) for c, sz in cand_rev.items()]
rev_min = []
for c, sz, _ in all_rev_orbits:
    cs = set(c)
    if not any(len(c2) < len(c) and any(ob <= cs for ob in obs2) for c2, _, obs2 in all_rev_orbits):
        rev_min.append((c, sz))
rev_sz = Counter(sz for _, sz in rev_min)
rev_2sp = sum(1 for c, _ in rev_min if species_used(c) == 2)
print(f"[CHECK] Minimal reversible networks: total={len(rev_min)}, by pairs={dict(sorted(rev_sz.items()))}, 2sp={rev_2sp}")
print("  (paper claims: 404 total, {2: 26, 3: 283, 4: 95}, 2sp=13)")

rev_cat = json.load(open(os.path.join(CAT, "reversibles_min.json")))
print(f"[CHECK] catalog/reversibles_min.json len={len(rev_cat)}")
