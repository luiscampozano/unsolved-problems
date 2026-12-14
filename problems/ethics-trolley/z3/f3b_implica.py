"""F3b — Qué IMPLICA cada principio (no solo con qué es compatible).

"Explicar" una intuición = implicarla: vale en TODA asignación que cumple el principio.
Para cada principio y lectura: veredicto forzado en cada caso (P, F o '—' si no lo decide)
y qué intuiciones implica. Cálculo exhaustivo en Python y confirmación en Z3 (independiente).
Salida: resultados/f3b_implica.json
"""
import json, os, sys
from itertools import product
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from modelo import CASOS, LECTURAS, PRINCIPIOS, INTUICIONES, nombre_lectura
from f3_mapa import z3_restr, p
from z3 import Solver, Not, sat

AQUI = os.path.dirname(os.path.abspath(__file__))
TODAS = [dict(zip(CASOS, v)) for v in product([True, False], repeat=len(CASOS))]


def main():
    out = {}
    errores = 0
    for L in LECTURAS:
        R = z3_restr(L)
        fila = {}
        for x, f in PRINCIPIOS.items():
            mods = [P for P in TODAS if f(L, P)]
            ver = {}
            for c in CASOS:
                vals = {P[c] for P in mods}
                ver[c] = "P" if vals == {True} else "F" if vals == {False} else "—"
                # Z3: el veredicto forzado se confirma mostrando que el contrario es insatisfacible
                for val, letra in [(True, "P"), (False, "F")]:
                    s = Solver(); s.add(R[x]); s.add(p[c] if not val else Not(p[c]))
                    forzado = s.check() != sat
                    errores += forzado != (ver[c] == letra)
            imp = [i for i, g in INTUICIONES.items() if all(g(L, P) for P in mods)]
            for i in INTUICIONES:
                s = Solver(); s.add(R[x]); s.add(Not(R[i]))
                errores += (s.check() != sat) != (i in imp)
            fila[x] = {"veredictos": ver, "implica": imp}
        out[nombre_lectura(L)] = fila
    json.dump(out, open(os.path.join(AQUI, "..", "resultados", "f3b_implica.json"), "w"), indent=1, ensure_ascii=False)
    print("Desacuerdos Python/Z3 (implicación):", errores)
    assert errores == 0


if __name__ == "__main__":
    main()
