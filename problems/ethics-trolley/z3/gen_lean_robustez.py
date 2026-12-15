"""Genera lean/Tranvia/Robustez.lean: verificación en Lean de R-1 y R-3 (diario §22–23).

R-1 (unicidad): para cada principio distinto de DESVIO, un contraejemplo concreto (lectura y
asignación) que cumple el principio y viola alguna de las 7 intuiciones. La parte "DESVIO las
implica en las 32" ya es `implica_DESVIO` en Mapa.lean; R-2 son `veredicto_DESVIO_plataforma_F`
y `veredicto_DESVIO_desprendimiento_F`.
R-3: en cada lectura de Otsuka (L1 = sí, L3 = no, L5 = sí; L2 y L4 libres) y para cada principio,
un contraejemplo que cumple el principio y viola alguna de las 9 intuiciones.
Los testigos salen de la enumeración exhaustiva de modelo.py; Lean los comprueba con `decide`.
"""
import os, sys
from itertools import product
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from modelo import CASOS, LECTURAS, PRINCIPIOS, INTUICIONES

AQUI = os.path.dirname(os.path.abspath(__file__))
TODAS = [dict(zip(CASOS, v)) for v in product([True, False], repeat=len(CASOS))]
b = lambda x: "true" if x else "false"
siete = lambda L, P: all(g(L, P) for g in INTUICIONES.values())
nueve = lambda L, P: siete(L, P) and P["plataforma"] and P["desprendimiento"]


def testigo(X, Ls, viola):
    for L in Ls:
        for P in TODAS:
            if PRINCIPIOS[X](L, P) and viola(L, P):
                return L, P
    return None


def lec(L):
    return "⟨" + ", ".join(b(x) for x in L) + "⟩"


def fun(P):
    return "(fun c => match c with " + " ".join(f"| .{c} => {b(P[c])}" for c in CASOS) + ")"


out = ["/-", "Criterio de robustez (diario §22–23). ARCHIVO GENERADO por z3/gen_lean_robustez.py.",
       "Ing. Luis Campozano, MBA; formalización con Claude (Anthropic).", "-/",
       "import Tranvia.Mapa", "", "namespace Tranvia", "",
       "/-! ## R-1: ningún principio distinto de DESVIO implica las 7 intuiciones en todas las lecturas -/", ""]
n = 0
for X in PRINCIPIOS:
    if X == "DESVIO":
        continue
    L, P = testigo(X, LECTURAS, lambda L, P: not siete(L, P))
    out += [f"theorem no_robusto_{X} : ∃ L : Lectura, ∃ P : Caso → Bool,",
            f"    cumple L [.{X}] P todos = true ∧ cumple L intuiciones P todos = false :=",
            f"  ⟨{lec(L)}, {fun(P)}, by decide⟩", ""]
    n += 1
out += ["/-! ## R-3: con las 9 intuiciones (7 + plataforma y desprendimiento permitidos, Kamm 2007)",
        "y las lecturas de Otsuka, ningún principio de los 11 las implica todas -/", ""]
for X in PRINCIPIOS:
    casos = []
    for l2, l4 in product([False, True], repeat=2):  # mismo orden que `cases l2 <;> cases l4`
        L = (True, l2, False, l4, True)
        _, P = testigo(X, [L], lambda L, P: not nueve(L, P))
        casos.append(f"⟨{fun(P)}, by decide⟩")
    out += [f"theorem otsuka_no_implica_9_{X} : ∀ l2 l4 : Bool, ∃ P : Caso → Bool,",
            f"    cumple ⟨true, l2, false, l4, true⟩ [.{X}] P todos = true ∧",
            f"    (cumple ⟨true, l2, false, l4, true⟩ intuiciones P todos && P .plataforma && P .desprendimiento) = false := by",
            "  intro l2 l4",
            "  cases l2 <;> cases l4",
            "  exacts [" + ", ".join(casos) + "]", ""]
    n += 1
out.append("end Tranvia")
open(os.path.join(AQUI, "..", "lean", "Tranvia", "Robustez.lean"), "w").write("\n".join(out) + "\n")
with open(os.path.join(AQUI, "..", "lean", "teoremas.txt"), "a") as f:
    for line in out:
        if line.startswith("theorem "):
            f.write("Tranvia." + line.split()[1] + "\n")
    for x in ["K1", "K2_otsuka", "K2_kamm", "K3_kamm_necesita_suceso", "K3_otsuka_basta_sirve", "n26_sirve_no_basta", "n26_mit_resultado"]:
        f.write("Tranvia.Intencion." + x + "\n")
    for x in ["G1", "G1_puente", "G2_kamm", "G2_otsuka", "G3"]:
        f.write("Tranvia.Granos." + x + "\n")
print(n, "teoremas de robustez generados (+5 de Intencion.lean)")
