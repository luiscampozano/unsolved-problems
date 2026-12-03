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
