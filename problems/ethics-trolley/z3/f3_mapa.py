"""F3 — Mapa completo de choques mínimos (MUS) y posiciones coherentes máximas (MSS).

Dos cálculos independientes:
  (1) Python: enumeración exhaustiva de las 2^12 asignaciones con modelo.py.
  (2) Z3: codificación aparte (escrita de nuevo desde fichas.md, sin usar las lambdas de modelo.py),
      que confirma cada MUS (insatisfacible y mínimo) y cada MSS (satisfacible y máximo).
Salida: resultados/f3_mapa.json y resultados/f3_mapa.md
"""
import json, os, sys
from itertools import product
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from modelo import CASOS, LECTURAS, NOMBRES, RESTR, rasgos, nombre_lectura
from z3 import Bool, Solver, And, Or, Not, Implies, BoolVal, sat, unsat

AQUI = os.path.dirname(os.path.abspath(__file__))
SALIDA = os.path.join(AQUI, "..", "resultados")
os.makedirs(SALIDA, exist_ok=True)
N = len(NOMBRES)
TODO = (1 << N) - 1


def mascara(S):
    m = 0
    for x in S:
        m |= 1 << NOMBRES.index(x)
    return m


def conj(m):
    return [NOMBRES[i] for i in range(N) if m >> i & 1]


def mapa_python(L):
    masks = set()
    for vals in product([True, False], repeat=len(CASOS)):
        P = dict(zip(CASOS, vals))
        m = 0
        for i, n in enumerate(NOMBRES):
            if RESTR[n](L, P):
                m |= 1 << i
        masks.add(m)
    mss = [m for m in masks if not any(m != o and (m & o) == m for o in masks)]
    satisf = lambda s: any((s & ~m) == 0 for m in mss)
    mus = []
    for s in range(1, TODO + 1):
        if satisf(s):
            continue
        if all(satisf(s & ~(1 << i)) for i in range(N) if s >> i & 1):
            mus.append(s)
    return sorted(mss), sorted(mus)


# ---------- Codificación independiente en Z3 (desde fichas.md) ----------
p = {c: Bool("P_" + c) for c in CASOS}


def z3_restr(L):
    L1, L2, L3, L4, L5 = L
    intencion = {"puente", "lazoAvalancha", "trampilla", "trasplante"} | ({"lazo"} if L1 else set())
    paraque = {"puente", "lazoAvalancha", "trampilla", "trasplante"} | ({"lazo"} if L5 else set())
    vulnera = {"puente", "trasplante"} | ({"trampilla"} if L2 else set()) | ({"camion"} if L4 else set())
    cadena = {"conductor", "desvio", "desprendimiento", "plataforma", "tresOpciones"} | (
        {"lazo", "lazoPiedra", "camion"} if L3 else set())
    nueva = {"desprendimiento", "plataforma", "trasplante"}
    necesita = {"puente", "lazo", "trampilla", "trasplante"}
    fuerza = {"puente", "trasplante"}
    altmata = {"conductor"}
    A = lambda f: And([f(c) for c in CASOS])
    return {
        "CONS": A(lambda c: p[c]),
        "DDE": A(lambda c: Not(p[c]) if c in intencion else p[c]),
        "DDA": A(lambda c: p[c] if c in altmata else Not(p[c])),
        "MEDIO": A(lambda c: Not(p[c]) if c in necesita else BoolVal(True)),
        "DESVIO": A(lambda c: Not(p[c]) if (c in vulnera or c in nueva) else p[c]),
        "MISMA": A(lambda c: Not(p[c]) if c in nueva else BoolVal(True)),
        "DTE": A(lambda c: Not(p[c]) if c in paraque else p[c]),
        "PPH": A(lambda c: p[c] if c in cadena else Not(p[c])),
        "NOIMPONER": A(lambda c: p[c] if c in altmata else Not(p[c])),  # dispuesto = no en todos; tercera opción: F igual
        "FUERZA": A(lambda c: Not(p[c]) if (c in fuerza and c in intencion) else BoolVal(True)),
        "SIMETRIA": Implies(p["desvio"], p["lazo"]),
        "I-desvio": p["desvio"],
        "I-conductor": p["conductor"],
        "I-trasplante": Not(p["trasplante"]),
        "I-orden": And(Implies(p["puente"], p["lazo"]), Implies(p["lazo"], p["desvio"])),
        "I-lazo": p["lazo"],
        "I-lazoPiedra": p["lazoPiedra"],
        "I-puente": Not(p["puente"]),
    }


def z3_sat(R, S):
    s = Solver()
    s.add([R[x] for x in S])
    return s.check() == sat


def main():
    res = {}
    errores = 0
    for L in LECTURAS:
        mss, mus = mapa_python(L)
        R = z3_restr(L)
        for m in mus:
            S = conj(m)
            ok = (not z3_sat(R, S)) and all(z3_sat(R, [y for y in S if y != x]) for x in S)
            errores += not ok
        for m in mss:
            S = conj(m)
            fuera = [x for x in NOMBRES if x not in S]
            ok = z3_sat(R, S) and all(not z3_sat(R, S + [x]) for x in fuera)
            errores += not ok
        res[nombre_lectura(L)] = {"MSS": [conj(m) for m in mss], "MUS": [conj(m) for m in mus]}
        print(f"{nombre_lectura(L)}: {len(mus)} MUS, {len(mss)} MSS")
    json.dump(res, open(os.path.join(SALIDA, "f3_mapa.json"), "w"), indent=1, ensure_ascii=False)
    print("Desacuerdos Python/Z3:", errores)
    assert errores == 0
    return res


if __name__ == "__main__":
    main()
