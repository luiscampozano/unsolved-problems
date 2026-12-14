"""F5 (D9): ¿bloquea la restricción de Fan (P sin clausura bajo ∧) la paradoja de Humberstone?
Busca un modelo con dos agentes a y b (relaciones reflexivas), un dominio P cerrado bajo complemento
y bajo K_a y K_b, donde para todo X de P y todo estado w de X, K_a X o K_b X vale en w
(conocimiento colectivo, global), y aun así en algún estado ni a ni b saben todas las verdades de P.
Resultado: resultados/fan_humberstone.json.
"""
import json, pathlib
from z3 import Bool, Solver, And, Or, Not, Implies, sat, is_true, set_param

set_param("smt.random_seed", 0)
R = pathlib.Path(__file__).resolve().parents[1]


def buscar(n):
    S = range(n); subs = list(range(2 ** n))
    ra = [[Bool(f"ra_{x}_{y}") for y in S] for x in S]
    rb = [[Bool(f"rb_{x}_{y}") for y in S] for x in S]
    inP = [Bool(f"P_{x}") for x in subs]
    en = lambda x, w: bool((x >> w) & 1)
    s = Solver()
    s.add([ra[x][x] for x in S] + [rb[x][x] for x in S])
    kset = lambda r, x: [And([Implies(r[w][v], en(x, v)) for v in S if not en(x, v)] or [True]) for w in S]
    enP = lambda vec: Or([And(inP[y], And([vec[w] == en(y, w) for w in S])) for y in subs])
    for x in subs:
        ka, kb = kset(ra, x), kset(rb, x)
        s.add(Implies(inP[x], And(inP[(2 ** n - 1) ^ x], enP(ka), enP(kb))))
        for w in S:
            if en(x, w):
                s.add(Implies(inP[x], Or(ka[w], kb[w])))
    s.add(Or([And(Or([And(inP[x], en(x, w), Not(kset(ra, x)[w])) for x in subs if en(x, w)]),
                  Or([And(inP[x], en(x, w), Not(kset(rb, x)[w])) for x in subs if en(x, w)])) for w in S]))
    if s.check() != sat:
        return None
    m = s.model(); val = lambda b: is_true(m.eval(b, model_completion=True))
    return dict(n=n, Ra=[[int(val(ra[x][y])) for y in S] for x in S], Rb=[[int(val(rb[x][y])) for y in S] for x in S],
                P=[[w for w in S if en(x, w)] for x in subs if val(inP[x])])


res = None
for n in (2, 3, 4):
    res = buscar(n); print(f"n={n}:", "MODELO" if res else "ninguno")
    if res:
        break
(R / "resultados" / "fan_humberstone.json").write_text(json.dumps(res, indent=1))
print(json.dumps(res))
