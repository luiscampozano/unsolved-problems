"""Build catalog/final_classification.json: the final status of every network in the three families,
with the name of the Lean theorem that proves it. Every name is checked to exist in lean/CSTR/*.lean.

Families: r2 (two reversible reactions, any number of species; 385), r3n2 (three reactions on two
species; 151), r3n3 (three reactions on three species; 1,863).
Statuses: "multistationary" (Lean witness `net_<id>`), "unique" (at most one positive steady state;
Lean `unique_<id>` by injectivity or `atmostone_<id>` by certificates / reduction to one variable).
Run from problems/cstr-multistationarity."""
import collections
import glob
import json
import re

THM = collections.defaultdict(list)  # (kind, id) -> [qualified names]
for f in sorted(glob.glob("lean/CSTR/*.lean")):
    ns = None
    for line in open(f):
        m = re.match(r"namespace (\S+)", line)
        if m:
            ns = m.group(1)
        m = re.match(r"theorem (net|unique|atmostone)_(\d+)\b", line)
        if m and ns:
            THM[(m.group(1), int(m.group(2)))].append(f"{ns}.{m.group(1)}_{m.group(2)}")


def pick(kind, i, pattern):
    c = [t for t in THM[(kind, i)] if re.search(pattern, t) and "Nondeg" not in t]
    assert len(c) == 1, (kind, i, pattern, THM[(kind, i)])
    return c[0]


def load(path):
    d = json.load(open(path))
    return d if isinstance(d, list) else list(d.values())


HAND = {1148, 1275, 1547, 1550, 1568}
FAMS = {
    "r2": ("catalog/classification.json", r"CSTR\.Catalog2\.", r"CSTR\.Unique2|CSTR\.Unique384",
           r"CSTR\.(CertR2|KKGQ|KKGR|Big368)"),
    "r3n2": ("catalog/classification_r3_n2.json", r"CSTR\.Catalog3Two\.", r"CSTR\.Unique3Two\.",
             r"CSTR\.Cert2_"),
    "r3n3": ("catalog/classification_r3_n3.json", r"CSTR\.Catalog3Three", r"CSTR\.Unique3Three\.",
             r"CSTR\.(Cert3_|Cert3p|Cert3L|Tree3p|KK(?!GU|GV|GD|GR|GQ|Del)|Hand)"),
}

out, summary = [], {}
for fam, (path, pm, pi, pc) in FAMS.items():
    cnt = collections.Counter()
    for x in load(path):
        i = x["id"]
        e = {"family": fam, "id": i, "n": x["n"], "reactions": x["reactions"]}
        if x["status"] == "injective":
            e.update(status="unique", method="injectivity (Craciun-Feinberg)", lean=pick("unique", i, pi))
        elif THM[("net", i)] and any(re.search(pm, t) for t in THM[("net", i)]):
            e.update(status="multistationary", method="explicit rational witness", lean=pick("net", i, pm))
        else:
            assert x["status"] == "undecided", (fam, i, x["status"])
            meth = "reduction to one variable" if fam == "r3n3" and i in HAND else "sign-case certificates"
            e.update(status="unique", method=meth, lean=pick("atmostone", i, pc))
        cnt[(e["status"], e["method"])] += 1
        out.append(e)
    summary[fam] = {f"{s} / {m}": n for (s, m), n in sorted(cnt.items())}

json.dump(out, open("catalog/final_classification.json", "w"), separators=(",", ":"))
print(json.dumps(summary, indent=1))
