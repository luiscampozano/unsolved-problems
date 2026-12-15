"""F6 — Criterio de robustez (pre-registro §22, hipótesis R-1 a R-3).

Robustez: un principio "resuelve" el conjunto de intuiciones si las IMPLICA en todas las
lecturas que algún texto primario defiende. Se añaden las intuiciones de experta de Kamm 2007
(Lazy Susan 1 y 2): plataforma = P, desprendimiento = P.
Cálculo exhaustivo (Python) y confirmación independiente en Z3. Salida: resultados/f6_resolucion.json
"""
import json, os, sys
from itertools import product
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from modelo import CASOS, LECTURAS, PRINCIPIOS, INTUICIONES, nombre_lectura
from f3_mapa import z3_restr, p
from z3 import Solver, Not, sat

AQUI = os.path.dirname(os.path.abspath(__file__))
TODAS = [dict(zip(CASOS, v)) for v in product([True, False], repeat=len(CASOS))]
EXPERTA = {"I-plataforma": lambda L, P: P["plataforma"],
           "I-desprendimiento": lambda L, P: P["desprendimiento"]}
EXPERTA_Z3 = {"I-plataforma": p["plataforma"], "I-desprendimiento": p["desprendimiento"]}
OTSUKA = lambda L: L[0] and L[4] and not L[2]   # L1 = sí, L5 = sí, L3 = no


def main():
    errores = 0
    tabla = {}
    for L in LECTURAS:
        R = z3_restr(L)
        fila = {}
        for x, f in PRINCIPIOS.items():
            mods = [P for P in TODAS if f(L, P)]
            imp7 = all(g(L, P) for g in INTUICIONES.values() for P in mods)
            impE = {i: all(g(L, P) for P in mods) for i, g in EXPERTA.items()}
            for i, e in EXPERTA_Z3.items():   # confirmación Z3
                s = Solver(); s.add(R[x]); s.add(Not(e))
                errores += (s.check() != sat) != impE[i]
            fila[x] = {"7": imp7, "9": imp7 and all(impE.values()), **impE}
        tabla[nombre_lectura(L)] = fila
    res = {}
    for x in PRINCIPIOS:
        ls = list(zip(LECTURAS, [tabla[nombre_lectura(L)][x] for L in LECTURAS]))
        res[x] = {"implica_7_en": sum(r["7"] for _, r in ls),
                  "implica_9_en": sum(r["9"] for _, r in ls),
                  "implica_9_bajo_Otsuka": sum(r["9"] for L, r in ls if OTSUKA(L)),
                  "implica_I-plataforma_en": sum(r["I-plataforma"] for _, r in ls),
                  "implica_I-desprendimiento_en": sum(r["I-desprendimiento"] for _, r in ls)}
    R1 = [x for x, r in res.items() if r["implica_7_en"] == 32]
    R2 = res["DESVIO"]["implica_I-plataforma_en"] == 0 and res["DESVIO"]["implica_I-desprendimiento_en"] == 0
    R3 = all(r["implica_9_bajo_Otsuka"] == 0 for r in res.values())
    out = {"por_principio": res, "R-1_unico_robusto_7": R1, "R-2": R2, "R-3": R3,
           "desacuerdos_z3": errores, "lecturas_Otsuka": sum(OTSUKA(L) for L in LECTURAS)}
    json.dump(out, open(os.path.join(AQUI, "..", "resultados", "f6_resolucion.json"), "w"), indent=1, ensure_ascii=False)
    for x, r in res.items():
        print(x, r)
    print("R-1:", R1, "| R-2:", R2, "| R-3:", R3, "| desacuerdos Z3:", errores)
    assert errores == 0


if __name__ == "__main__":
    main()
