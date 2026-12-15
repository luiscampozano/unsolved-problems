"""F7 — Kamm frente a Otsuka sobre el lazo (pre-registro §25, K-1 a K-4).

Rasgos por caso (textos primarios del extracto MIT; ver textos/fichas.md §Intención):
  sirve      sin el efecto e, la meta (salvar a los cinco / divertirse) fracasa
  condicion  el agente no actuaría si creyera que e no ocurrirá
  cons_res   el daño que e evita es consecuencia contrafáctica del acto, comparando QUIÉN muere
  cons_suc   ídem, comparando también CÓMO (por qué ruta / de qué lado)
Se enumeran exhaustivamente todas las funciones booleanas de los rasgos y se confirma en Z3.
Salida: resultados/f7_intencion.json
"""
import json, os
from itertools import product
from z3 import Bool, Solver, And, Not, Or, If, BoolVal, sat, Function, BoolSort

AQUI = os.path.dirname(os.path.abspath(__file__))
#                     sirve condicion cons_res cons_suc
RASGOS = {"fiesta":   (False, True, True, True),    # Kamm §III: la limpieza evita el desorden que causa la fiesta
          "seis":     (False, True, True, True),    # Otsuka: los cinco ya están a salvo; los seis morirían por el desvío
          "puente":   (True,  True, False, False),  # sin el golpe, los cinco mueren igual que sin actuar (de frente)
          "lazo":     (True,  True, False, True)}   # sin el golpe mueren los cinco (igual), pero por detrás (distinto)
OTSUKA = {"fiesta": False, "seis": False, "puente": True, "lazo": True}
KAMM = {"fiesta": False, "seis": False, "puente": True, "lazo": False}
CASOS = list(RASGOS)

CRIT = {"BEN": lambda s, c, r, u: c,
        "MIT_resultado": lambda s, c, r, u: s and not r,
        "MIT_suceso": lambda s, c, r, u: s and not u}


def reproduce(f, v, idx=range(4)):
    return all(f(*[RASGOS[k][i] if i in idx else None for i in range(4)]) == v[k] for k in CASOS)


def familia(idx):
    """Todas las funciones booleanas de los rasgos idx; cuántas reproducen a cada autor."""
    filas = list(product([False, True], repeat=len(idx)))
    cuenta = {"Otsuka": 0, "Kamm": 0, "ambos_compartidos": 0}
    for tabla in product([False, True], repeat=len(filas)):
        T = dict(zip(filas, tabla))
        f = lambda k: T[tuple(RASGOS[k][i] for i in idx)]
        cuenta["Otsuka"] += all(f(k) == OTSUKA[k] for k in CASOS)
        cuenta["Kamm"] += all(f(k) == KAMM[k] for k in CASOS)
    return cuenta


def z3_confirma(idx, autor):
    """Z3: ¿existe una función de los rasgos idx que reproduzca al autor? (función no interpretada)"""
    f = Function("f", *([BoolSort()] * len(idx)), BoolSort())
    s = Solver()
    for k in CASOS:
        s.add(f(*[BoolVal(RASGOS[k][i]) for i in idx]) == BoolVal(autor[k]))
    return s.check() == sat


def main():
    res = {"veredictos": {}, "K-1": None, "K-2": None, "familias": {}}
    for n, g in CRIT.items():
        res["veredictos"][n] = {k: g(*RASGOS[k]) for k in CASOS}
    v = res["veredictos"]
    res["K-1"] = v["BEN"]["fiesta"] != KAMM["fiesta"] and v["BEN"]["seis"] != OTSUKA["seis"]
    res["K-2"] = v["MIT_resultado"] == OTSUKA and v["MIT_suceso"] == KAMM
    nombres = ["sirve", "condicion", "cons_res", "cons_suc"]
    desac = 0
    for idx in [(0, 1), (0, 1, 2), (0, 1, 3), (0, 1, 2, 3)]:
        c = familia(idx)
        for autor, A in [("Otsuka", OTSUKA), ("Kamm", KAMM)]:
            desac += (c[autor] > 0) != z3_confirma(idx, A)
        res["familias"]["+".join(nombres[i] for i in idx)] = {"Otsuka": c["Otsuka"], "Kamm": c["Kamm"]}
    # Auditoría 2 (Gemini), Otsuka n. 26: si la meta fuera "minimizar muertes", en "seis" el golpe SÍ sirve.
    R26 = dict(RASGOS); R26["seis"] = (True,) + RASGOS["seis"][1:]
    v26_sirve = {k: R26[k][0] for k in CASOS}
    v26_mit = {k: R26[k][0] and not R26[k][2] for k in CASOS}
    res["variante_n26"] = {"sirve_reproduce_Otsuka": v26_sirve == OTSUKA,
                           "MIT_resultado_reproduce_Otsuka": v26_mit == OTSUKA,
                           "MIT_suceso_reproduce_Kamm": {k: R26[k][0] and not R26[k][3] for k in CASOS} == KAMM}
    res["desacuerdos_z3"] = desac
    json.dump(res, open(os.path.join(AQUI, "..", "resultados", "f7_intencion.json"), "w"), indent=1, ensure_ascii=False)
    print(json.dumps(res, indent=1, ensure_ascii=False))
    assert desac == 0


if __name__ == "__main__":
    main()
