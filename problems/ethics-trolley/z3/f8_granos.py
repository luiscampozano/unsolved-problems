"""F8 — ¿Qué grano de consecuencias es coherente? (pre-registro §28, G-1 a G-3)

Con el acto y SIN el efecto e, ¿el daño difiere del de no actuar? Se compara con tres granos:
  res  quién muere            tray  + recorrido de la amenaza            hist  + toda la historia causal
Caso nuevo: círculo perfecto (Kamm 2007, n. 13). Confirmación en Z3. Salida: resultados/f8_granos.json
"""
import json, os
from itertools import product
from z3 import Solver, Function, BoolSort, BoolVal, sat

AQUI = os.path.dirname(os.path.abspath(__file__))
#            sirve   res    tray   hist
RASGOS = {"fiesta":  (False, True,  True,  True),
          "seis":    (False, True,  True,  True),
          "puente":  (True,  False, False, True),   # empujar y fallar: mismo tranvía, misma vía; la historia incluye el empujón
          "lazo":    (True,  False, True,  True),   # mismos cinco, pero por detrás tras el lazo
          "circulo": (True,  False, True,  True)}   # mismos cinco, de frente, pero tras dar la vuelta (Kamm n. 13)
KAMM = {"fiesta": False, "seis": False, "puente": True, "lazo": False, "circulo": False}
OTSUKA = {"fiesta": False, "seis": False, "puente": True, "lazo": True}   # sin veredicto sobre el círculo
GRANOS = {"resultado": 1, "trayectoria": 2, "historia": 3}


def M(caso, g):
    r = RASGOS[caso]
    return r[0] and not r[GRANOS[g]]


def reproduce(autor, g):
    return all(M(k, g) == v for k, v in autor.items())


def z3_reproduce(autor, g):
    """Z3 independiente: el veredicto de M con grano g se fuerza por restricciones sobre una función no interpretada."""
    f = Function("intenta", BoolSort(), BoolSort(), BoolSort())   # f(sirve, consecuencia)
    s = Solver()
    s.add(*[f(a, b) == BoolVal(a and not b) for a, b in product([True, False], repeat=2)])
    for k, v in autor.items():
        s.add(f(BoolVal(RASGOS[k][0]), BoolVal(RASGOS[k][GRANOS[g]])) == BoolVal(v))
    return s.check() == sat


def main():
    tabla = {g: {k: M(k, g) for k in RASGOS} for g in GRANOS}
    rep = {a: {g: reproduce(A, g) for g in GRANOS} for a, A in [("Kamm", KAMM), ("Otsuka", OTSUKA)]}
    desac = sum(reproduce(A, g) != z3_reproduce(A, g) for A in (KAMM, OTSUKA) for g in GRANOS)
    G1 = tabla["historia"]["puente"] is False and all(not M(k, "historia") for k in RASGOS)
    G2 = rep["Kamm"]["trayectoria"] and rep["Otsuka"]["resultado"]
    G3 = [g for g in GRANOS if rep["Kamm"][g]] == ["trayectoria"]
    out = {"veredictos_M": tabla, "reproduce": rep, "G-1": G1, "G-2": G2, "G-3": G3, "desacuerdos_z3": desac}
    json.dump(out, open(os.path.join(AQUI, "..", "resultados", "f8_granos.json"), "w"), indent=1, ensure_ascii=False)
    print(json.dumps(out, indent=1, ensure_ascii=False))
    assert desac == 0


if __name__ == "__main__":
    main()
