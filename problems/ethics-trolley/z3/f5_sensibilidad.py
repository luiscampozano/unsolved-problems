"""F5 — Abogado del diablo contra nuestra propia formalización: análisis de sensibilidad.

Se invierte, una por una, cada celda [SUPUESTO] de fichas.md y se recalculan A1–A5 (diario §13).
Cálculo exhaustivo en Python con modelo.py (la codificación base ya coincide con Z3 y Lean).
Salida: resultados/f5_sensibilidad.md
"""
import os, sys
from itertools import product
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import modelo
from modelo import CASOS, LECTURAS, PRINCIPIOS, INTUICIONES, NOMBRES, RESTR

from functools import lru_cache
BASE = modelo._rasgos_base
TODAS = [dict(zip(CASOS, v)) for v in product([True, False], repeat=len(CASOS))]
SUPUESTOS = [("paraQue", "lazoAvalancha"), ("cadenaOK", "trampilla"), ("cadenaOK", "trasplante"),
             ("cadenaOK", "conductor"), ("cadenaOK", "tresOpciones"), ("fuerza", "trasplante"),
             ("dispuesto", "desvio")]


TRIADA = sum(1 << NOMBRES.index(x) for x in ("MEDIO", "SIMETRIA", "I-desvio"))


def afirmaciones():
    n7 = {X: [] for X in PRINCIPIOS}
    ver = {}
    pares = True
    cons_costo = set()
    for L in LECTURAS:
        masks = set()
        for P in TODAS:
            masks.add(sum(1 << k for k, n in enumerate(NOMBRES) if RESTR[n](L, P)))
        mss = [a for a in masks if not any(a != b and a & b == a for b in masks)]
        sat = lambda s: any(s & ~a == 0 for a in mss)
        N = len(NOMBRES)
        for s in range(1, 1 << N):
            if bin(s).count("1") >= 3 and not sat(s) and all(sat(s & ~(1 << k)) for k in range(N) if s >> k & 1):
                if s != TRIADA:  # A3 (revisada tras añadir SIMETRIA, diario §20): el único choque de 3+ es la tríada
                    pares = False
        for X, f in PRINCIPIOS.items():
            mods = [P for P in TODAS if f(L, P)]
            if all(all(g(L, P) for g in INTUICIONES.values()) for P in mods):
                n7[X].append(L)
            ver[(X, L)] = tuple(frozenset(P[c] for P in mods) for c in CASOS)
        for i, g in INTUICIONES.items():
            if not any(PRINCIPIOS["CONS"](L, P) and g(L, P) for P in TODAS):
                cons_costo.add(i)
    A1 = len(n7["DESVIO"]) == 32
    A2 = ({L for L in n7["DDE"]} == {L for L in LECTURAS if not L[0]} and
          {L for L in n7["DTE"]} == {L for L in LECTURAS if not L[4]} and
          {L for L in n7["PPH"]} == {L for L in LECTURAS if L[2]})
    buenas = [L for L in LECTURAS if not L[0] and not L[4] and L[2]]
    A5 = all(ver[("DDE", L)] == ver[("DTE", L)] == ver[("PPH", L)] for L in buenas)
    A4 = cons_costo == {"I-puente", "I-trasplante"}
    return dict(A1=A1, A2=A2, A3=pares, A4=A4, A5=A5,
                n7={X: len(v) for X, v in n7.items() if v})


def main():
    filas = [("(base)", afirmaciones())]
    for rasgo, caso in SUPUESTOS:
        def parcheado(L, rasgo=rasgo, caso=caso):
            r = BASE(L); r = {k: dict(v) for k, v in r.items()}
            r[rasgo][caso] = not r[rasgo][caso]
            return r
        modelo.rasgos = lru_cache(maxsize=None)(parcheado)
        filas.append((f"{rasgo}[{caso}] invertido", afirmaciones()))
        modelo.rasgos = lru_cache(maxsize=None)(BASE)
    o = ["# F5 — Sensibilidad a las celdas [SUPUESTO] (generado por z3/f5_sensibilidad.py)", "",
         "| Cambio | A1 DESVIO→7 (32) | A2 lecturas de DDE/DTE/PPH | A3 solo pares + la tríada | A4 costo de CONS | A5 DDE=DTE=PPH | lecturas con las 7 |",
         "|---|---|---|---|---|---|---|"]
    s = lambda b: "✅" if b else "❌"
    for nom, a in filas:
        o.append(f"| {nom} | {s(a['A1'])} | {s(a['A2'])} | {s(a['A3'])} | {s(a['A4'])} | {s(a['A5'])} | "
                 + ", ".join(f"{k} {v}" for k, v in a["n7"].items()) + " |")
        print(nom, {k: v for k, v in a.items() if k != "n7"}, a["n7"])
    open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "resultados", "f5_sensibilidad.md"), "w").write("\n".join(o) + "\n")
    assert filas[0][1]["A1"] and filas[0][1]["A3"] and filas[0][1]["A4"] and filas[0][1]["A5"]


if __name__ == "__main__":
    main()
