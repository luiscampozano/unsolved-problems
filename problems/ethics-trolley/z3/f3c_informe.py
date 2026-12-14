"""Genera resultados/f3_mapa.md (informe legible) a partir de los JSON de F3. Sin cálculo nuevo."""
import json, os
from collections import defaultdict
A = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "resultados")
m = json.load(open(os.path.join(A, "f3_mapa.json"))); i = json.load(open(os.path.join(A, "f3b_implica.json")))
def patron(Ls):
    if len(Ls) == 32: return "todas"
    f = [f"L{k+1}={'sí' if Ls[0][3*k+2]=='s' else 'no'}" for k in range(5) if len({L[3*k+2] for L in Ls}) == 1]
    return (", ".join(f) + f" ({len(Ls)}/32)") if f else f"{len(Ls)}/32 (combinación)"
mus = defaultdict(list); mss = defaultdict(list)
for L, v in m.items():
    for x in v["MUS"]: mus[tuple(x)].append(L)
    for x in v["MSS"]: mss[tuple(x)].append(L)
o = ["# F3 — Mapa completo (generado por z3/f3c_informe.py)", "",
     f"- **{len(mus)} choques mínimos (MUS) distintos y {len(mss)} posiciones coherentes máximas (MSS) distintas** en las 32 lecturas.",
     "- Python (enumeración exhaustiva) y Z3 (codificación independiente): 0 desacuerdos. Lean certifica cada MUS y MSS (`lean/Tranvia/Mapa.lean`).",
     "", "## Choques mínimos (todos son pares)", "", "| Choque | Lecturas en que vale | Lean |", "|---|---|---|"]
for S, Ls in sorted(mus.items()):
    o.append(f"| {{{', '.join(S)}}} | {patron(Ls)} | `mus_{'_'.join(x.replace('-','') for x in S)}` |")
o += ["", "## Posiciones coherentes máximas", "", "| # | Posición | Abandona | Lecturas |", "|---|---|---|---|"]
TOD = ["CONS","DDE","DDA","MEDIO","DESVIO","MISMA","DTE","PPH","NOIMPONER","FUERZA","I-desvio","I-conductor","I-trasplante","I-orden","I-lazo","I-lazoPiedra","I-puente"]
for k, (S, Ls) in enumerate(sorted(mss.items(), key=lambda x: -len(x[0])), 1):
    o.append(f"| {k} | {', '.join(S)} | {', '.join(x for x in TOD if x not in S)} | {patron(Ls)} |")
casos = list(next(iter(i.values()))["CONS"]["veredictos"])
o += ["", "## Qué implica cada principio (P = forzado permitido, F = forzado prohibido, — = no lo decide)", ""]
for L in ["L1nL2nL3sL4nL5n", "L1sL2sL3nL4sL5s"]:
    o += [f"**Lectura {L}**", "", "| Principio | " + " | ".join(casos) + " | intuiciones implicadas |", "|---" * (len(casos) + 2) + "|"]
    for X, v in i[L].items():
        o.append(f"| {X} | " + " | ".join(v["veredictos"][c] for c in casos) + f" | {len(v['implica'])}/7 |")
    o.append("")
o += ["## Principios que implican las 7 intuiciones", "", "| Principio | Lecturas |", "|---|---|"]
for X in i["L1nL2nL3sL4nL5n"]:
    Ls = [L for L in i if len(i[L][X]["implica"]) == 7]
    o.append(f"| {X} | {patron(Ls) if Ls else 'ninguna'} |")
open(os.path.join(A, "f3_mapa.md"), "w").write("\n".join(o) + "\n")
print("ok")
