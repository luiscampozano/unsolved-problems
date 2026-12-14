"""F5 (D8): ¿bloquean la salida estable (LSK de Wójcik) y la de Fan la paradoja de la idealización
(Florio y Murzi 2009, §3)? Un agente a, con relación epistémica reflexiva; I(w): "a está idealizado en w".

En el estado 0 se piden las premisas de la venganza:
  q vale en 0;  (3) a no está idealizado en 0;
  (2) en todo v posible desde 0 (R_□ 0 v), si a sabe q en v, a está idealizado en v.
Salidas:
  LSK: (φ ∧ ◇□φ) → ◇Kφ para TODO φ (todos los subconjuntos de estados), en todos los estados.
  FAN: P cerrado bajo complemento y K, q ∈ P, KP para P en todos los estados.
Para evitar modelos triviales se exige además: R_□ serial, q desconocida en 0 y q sabible desde 0.
Si hay modelo, la salida bloquea la venganza: las premisas se cumplen sin contradicción.
Resultado: resultados/idealizacion.json.
"""
import json, pathlib
from z3 import Bool, Solver, And, Or, Not, Implies, sat, is_true, set_param

set_param("smt.random_seed", 0)
R = pathlib.Path(__file__).resolve().parents[1]


def buscar(n, salida):
    S = range(n); subs = list(range(2 ** n))
    rK = [[Bool(f"rK_{x}_{y}") for y in S] for x in S]
    rM = [[Bool(f"rM_{x}_{y}") for y in S] for x in S]
    I = [Bool(f"I_{x}") for x in S]
    qv = [Bool(f"q_{x}") for x in S]
    en = lambda x, w: bool((x >> w) & 1)
    s = Solver()
    s.add([rK[x][x] for x in S])
    kvec = lambda vec: [And([Implies(rK[w][v], vec[v]) for v in S]) for w in S]
    dia = lambda vec, w: Or([And(rM[w][v], vec[v]) for v in S])
    box = lambda vec, w: And([Implies(rM[w][v], vec[v]) for v in S])
    kq = kvec(qv)
    s.add(qv[0], Not(I[0]))
    s.add([Implies(And(rM[0][v], kq[v]), I[v]) for v in S])
    # no degenerado (añadido tras ver modelos triviales en la primera corrida; ver diario):
    s.add([Or([rM[x][v] for v in S]) for x in S])     # R_□ serial: siempre hay algo posible
    s.add(Not(kq[0]))                                  # q es una verdad desconocida en 0
    s.add(dia(kq, 0))                                  # q es sabible desde 0 (por un idealizado)
    if salida == "LSK":
        for x in subs:
            vec = [en(x, w) for w in S]
            kx = kvec(vec)
            boxv = [box(vec, w) for w in S]
            for w in S:
                if en(x, w):
                    s.add(Implies(dia(boxv, w), dia(kx, w)))
    else:
        inP = [Bool(f"P_{x}") for x in subs]
        enP = lambda vec: Or([And(inP[y], And([vec[w] == en(y, w) for w in S])) for y in subs])
        s.add(enP(qv))
        for x in subs:
            vec = [en(x, w) for w in S]
            kx = kvec(vec)
            s.add(Implies(inP[x], And(inP[(2 ** n - 1) ^ x], enP(kx))))
            for w in S:
                if en(x, w):
                    s.add(Implies(inP[x], dia(kx, w)))
    if s.check() != sat:
        return None
    m = s.model(); val = lambda b: is_true(m.eval(b, model_completion=True))
    out = dict(n=n, salida=salida, R_K=[[int(val(rK[x][y])) for y in S] for x in S],
               R_M=[[int(val(rM[x][y])) for y in S] for x in S],
               I=[int(val(I[x])) for x in S], q=[int(val(qv[x])) for x in S])
    if salida == "FAN":
        out["P"] = [[w for w in S if en(x, w)] for x in subs if val(Bool(f"P_{x}"))]
    return out


res = {}
for sal in ("LSK", "FAN"):
    for n in (2, 3, 4):
        r = buscar(n, sal)
        print(sal, f"n={n}:", "MODELO" if r else "ninguno")
        if r:
            res[sal] = r
            break
(R / "resultados" / "idealizacion.json").write_text(json.dumps(res, indent=1))
print(json.dumps(res))
