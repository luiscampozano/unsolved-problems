"""Phase 6. LaTeX tables of the paper, from the catalog.  Writes paper/app_*.tex (es, en).  Run from scripts/."""
import json
from fractions import Fraction as F
from crn import *
N = {(0, 0): "0", (1, 0): "A", (2, 0): "2A", (1, 1): "A{+}B", (0, 1): "B", (0, 2): "2B"}
r = lambda i: f"${{{N[DIRS[i][0]]}\\to {N[DIRS[i][1]]}}}$"
q = lambda s: s if "/" not in s else "\\frac{%s}{%s}" % tuple(s.split("/"))
load = lambda n: json.load(open(f"../catalog/{n}.json"))
mi, eq, mx, fam = load("minimal"), {e["id"]: e for e in load("equal")}, load("maximal"), {f["id"]: f for f in load("families")}
T = {"_es": ("Red", "Constantes $k$ (en ese orden)", "$u_1,\\,u_2$", "$d$", "Segundo estado", "Reacciones", "Prueba", "a lo sumo un estado", "intercambiando $A$ y $B$"),
     "": ("Network", "Constants $k$ (in that order)", "$u_1,\\,u_2$", "$d$", "Second state", "Reactions", "Proof", "at most one state", "exchanging $A$ and $B$")}
for suf, t in T.items():
    o = ["\\begin{longtable}{@{}r>{\\raggedright\\arraybackslash}p{5.3cm}lllll@{}}", "\\toprule", f"\\# & {t[0]} & {t[1]} & {t[2]} & {t[3]} & {t[4]}\\\\", "\\midrule", "\\endhead"]
    for m in mi:
        e = eq[m["id"]]; assert e["set"] == m["set"] and e["states"][0] == ["1", "1"] and e["d"][0] == e["d"][1]
        v = lambda l: "$" + ",\\,".join(map(q, l)) + "$"
        zero = any((0, 0) in DIRS[i] for i in m["set"])
        o.append(f"{m['id']}{'$^{*}$' if zero else ''} & {'; '.join(map(r, m['set']))} & {v(e['k'])} & {v(e['u'])} & {v(e['d'][:1])} & $({',\\,'.join(map(q, e['states'][1]))})$\\\\")
    open(f"../paper/app_minimal{suf}.tex", "w").write("\n".join(o + ["\\bottomrule", "\\end{longtable}", ""]))
    o = ["\\begin{longtable}{@{}r>{\\raggedright\\arraybackslash}p{9.8cm}p{4.2cm}@{}}", "\\toprule", f"\\# & {t[5]} & {t[6]}\\\\", "\\midrule", "\\endhead"]
    for m in mx:
        f = fam.get(m["id"])
        p = t[7] if f is None else (f["direct"][0] if f["direct"] else f"{f['exchanged'][0]}, {t[8]}")
        o.append(f"{m['id']} & {'; '.join(map(r, m['set']))} & {p}\\\\[2pt]")
    open(f"../paper/app_maximal{suf}.tex", "w").write("\n".join(o + ["\\bottomrule", "\\end{longtable}", ""]))
from itertools import product
seen, rows = set(), []
for b in load("boxes"):
    nets = {canon(c) for c in product(*b)}; new = nets - seen; seen |= nets
    rows.append((len(b), nets, new, b))
assert len(seen) == 162
H = {"_es": ("Reacciones", "Una reacción de cada grupo", "Redes", "Nuevas"), "": ("Reactions", "One reaction from each group", "Networks", "New")}
for suf, t in H.items():
    o = ["\\begin{tabular}{@{}r>{\\raggedright\\arraybackslash}p{11.6cm}rr@{}}", "\\toprule", f"\\# & {t[1]} & {t[2]} & {t[3]}\\\\", "\\midrule"]
    last = 3
    for j, (z, nets, new, b) in enumerate(rows, 1):
        if z != last: o.append("\\midrule"); last = z
        g = " \\ $\\times$ \\ ".join(("\\{" + ", ".join(map(r, x)) + "\\}") if len(x) > 1 else r(x[0]) for x in b)
        o.append(f"{j} & {g} & {len(nets)} & {len(new)}\\\\[2pt]")
    open(f"../paper/tab_boxes{suf}.tex", "w").write("\n".join(o + ["\\bottomrule", "\\end{tabular}", ""]))
print("tables written", len(mi), len(mx))
