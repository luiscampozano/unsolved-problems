"""F5: LaTeX tables of the paper, from the catalog and from the weights used in Lean.  Writes paper/app_*.tex (es, en)."""
import json, sys
sys.path.insert(0, "scripts")
import f3_lean as T
from f3_plan import ATOMS, MAX
from f0_certs7 import NETS
N = {(0, 0): "0", (1, 0): "A", (2, 0): "2A", (1, 1): "A+B", (0, 1): "B", (0, 2): "2B"}
net = lambda rs: ";\\ ".join(f"{N[a]} \\to {N[b]}" for a, b in rs)
txt = lambda rs: "; ".join(f"${{{N[a]} \\to {N[b]}}}$" for a, b in rs)  # one formula per reaction: no break at the arrow
q = lambda s: s if "/" not in s else "\\tfrac{%s}{%s}" % tuple(s.split("/"))
W = [e["witness"] for e in json.load(open("catalog/f1_witnesses.json")) if e["kind"] == "atom"]
L = {"es": ("Átomo", "Primer estado", "Segundo estado", "Conjunto maximal", "Reacciones", "Pesos"), "en": ("Atom", "First state", "Second state", "Maximal set", "Reactions", "Weights")}
for lang, t in L.items():
    suf = "_es" if lang == "es" else ""
    o = ["\\begin{longtable}{@{}rllll@{}}", "\\toprule", f"\\# & {t[0]} & {t[1]} $(a,b)$ & {t[2]} $(a,b)$ & Lean\\\\", "\\midrule", "\\endhead"]
    for j, (a, w) in enumerate(zip(ATOMS, W)):
        v = lambda z: "(" + ",\\ ".join(map(q, z)) + ")"
        o.append(f"{j+1} & ${net(a)}$ & ${v(w['x'])}$ & ${v(w['y'])}$ & \\texttt{{\\footnotesize w{j}}}\\\\")
    open(f"paper/app_atoms{suf}.tex", "w").write("\n".join(o + ["\\bottomrule", "\\end{longtable}", ""]))
    o = ["\\begin{longtable}{@{}rp{8.6cm}lll@{}}", "\\toprule", f"\\# & {t[4]} & $\\lambda\\ge\\mu\\ge1$ & $\\mu\\ge\\lambda\\ge1$ & $\\lambda>1>\\mu$\\\\", "\\midrule", "\\endhead"]
    S = {"A": "$P_A$", "B": "$P_B$", "M": "$P_+$", "L": "$P_+$", "D": "$P_{A+2B}$", "E": "$P_{2A+B}$", "G": "$P_*$", "N": "$P_B^-$"}
    for i, rs in enumerate(MAX, 1):
        w = T.choose(rs); o.append(f"{i} & {txt(rs)} & {S[w['l>=m>=1']]} & {S[w['m>=l>=1']]} & {S[w['l>1>m']] if 'l>1>m' in w else '$P_{AB}$'}\\\\[2pt]")
    open(f"paper/app_maximal{suf}.tex", "w").write("\n".join(o + ["\\bottomrule", "\\end{longtable}", ""]))
print("tables written")
