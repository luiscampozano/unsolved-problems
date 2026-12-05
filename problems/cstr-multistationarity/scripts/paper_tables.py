"""Generate the appendix tables of the paper from the catalogs (run from problems/cstr-multistationarity).

Writes paper/app_nonherited.tex (multistationary networks that do not inherit from a smaller network
in the catalogs, with the Lean theorem) and paper/app_atoms.tex (the 394 atoms, with the Lean theorem).
Every Lean name is looked up in lean/CSTR/*.lean, so a missing theorem stops the script."""
import glob
import json
import re

L = "ABCDEFGH"


def cplx(c):
    if not c:
        return "0"
    cnt = {}
    for s in c:
        cnt[s] = cnt.get(s, 0) + 1
    return " + ".join((f"{k}" if k > 1 else "") + L[s] for s, k in sorted(cnt.items()))


def rev(rx):
    return r";\ ".join(f"{cplx(a)} \\rightleftharpoons {cplx(b)}" for a, b in rx)


def tex_arrow(s):
    s = s.replace("→", r"\to").replace(";", r";\ ")
    return s


final = {(e["family"], e["id"]): e for e in json.load(open("catalog/final_classification.json"))}

# --- non-inherited multistationary networks
rows = []
for fam, path in [("r3n2", "catalog/classification_r3_n2.json"), ("r3n3", "catalog/classification_r3_n3.json")]:
    d = json.load(open(path))
    d = d if isinstance(d, list) else list(d.values())
    for x in d:
        f = final[(fam, x["id"])]
        if f["status"] == "multistationary" and not x.get("inherited"):
            rows.append((fam, x["id"], x["reactions"], f["lean"]))
fam_name = {"r3n2": "2", "r3n3": "3"}
with open("paper/app_nonherited.tex", "w") as out:
    out.write("\\begin{longtable}{@{}rrll@{}}\n\\toprule\n$n$ & id & Network & Lean theorem\\\\\n\\midrule\n\\endhead\n")
    for fam, i, rx, lean in rows:
        out.write(f"{fam_name[fam]} & {i} & ${rev(rx)}$ & \\texttt{{\\footnotesize {lean.replace('_', chr(92)+'_')}}}\\\\\n")
    out.write("\\bottomrule\n\\end{longtable}\n")
print("non-inherited multistationary:", len(rows))

# --- atoms
doc = {}
for f in sorted(glob.glob("lean/CSTR/AtomsAll*.lean")):
    s = open(f).read()
    ns = re.search(r"^namespace (\S+)", s, re.M).group(1)
    for m in re.finditer(r"/-- (.*?) \(with all inflows and outflows\)\. -/\ntheorem (atom_\d+)", s):
        doc[m.group(1).strip()] = f"{ns}.{m.group(2)}"
atoms = json.load(open("catalog/atoms_complete.json"))["atoms"]
missing = [a for a in atoms if a not in doc]
assert not missing, missing[:5]
with open("paper/app_atoms.tex", "w") as out:
    out.write("\\begin{longtable}{@{}rll@{}}\n\\toprule\n\\# & Atom (directed reactions) & Lean theorem\\\\\n\\midrule\n\\endhead\n")
    for k, a in enumerate(atoms, 1):
        out.write(f"{k} & ${tex_arrow(a)}$ & \\texttt{{\\footnotesize {doc[a].replace('_', chr(92)+'_')}}}\\\\\n")
    out.write("\\bottomrule\n\\end{longtable}\n")
print("atoms:", len(atoms))

# --- two-reaction networks by molecularity partition (Appendix A), compared with Joshi-Shiu Table 2:
# all partitions agree except (2,1,1,1,1,1), where they list 7 and we find 6 (see README).
import collections
d = json.load(open("catalog/classification.json")); d = d if isinstance(d, list) else list(d.values())
def part(x):
    c = collections.Counter(s for a, b in x["reactions"] for s in a + b)
    return tuple(sorted(c.values(), reverse=True))
T = collections.defaultdict(collections.Counter)
for x in d: T[(x["m"], part(x))][x["status"]] += 1
rows = sorted(T.items(), key=lambda kv: (kv[0][0], [-v for v in kv[0][1]]))
out = ["\\begin{longtable}{@{}rlrrrrr@{}}", "\\toprule", "$m$ & partition & ours & JS & multistat. & injective & other unique\\\\", "\\midrule", "\\endhead"]
for (m, p), c in rows:
    tot = sum(c.values()); js = tot + 1 if p == (2, 1, 1, 1, 1, 1) else tot
    mark = "\\textbf{%d}" % js if js != tot else str(js)
    out.append(f"{m} & $({','.join(map(str, p))})$ & {tot} & {mark} & {c['multistationary']} & {c['injective']} & {c['undecided']}\\\\")
out += ["\\midrule", f" & total & {len(d)} & {len(d) + 1} & {sum(c['multistationary'] for c in T.values())} & {sum(c['injective'] for c in T.values())} & {sum(c['undecided'] for c in T.values())}\\\\", "\\bottomrule", "\\end{longtable}"]
open("paper/app_partitions.tex", "w").write("\n".join(out) + "\n")
print("partitions:", len(rows))
