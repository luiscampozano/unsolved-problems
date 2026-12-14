"""F4 (S-BAS): restricción de Dummett (2001), SEP §5.2: p ↔ ◇Kp para la oración básica p, en todos
los mundos, con K reflexivo, ◇ serial y una verdad desconocida. Resultado: resultados/dummett.json.
(Lean certifica el modelo en Venganzas.dummett_basico.)"""
import json, pathlib
from z3 import Bool, Solver, And, Or, Not, Implies, sat, is_true, set_param
set_param("smt.random_seed", 0)
R = pathlib.Path(__file__).resolve().parents[1]
res = None
for n in (2, 3, 4):
    S = range(n)
    rK = [[Bool(f"k{a}{b}") for b in S] for a in S]; rM = [[Bool(f"m{a}{b}") for b in S] for a in S]
    p = [Bool(f"p{a}") for a in S]
    s = Solver(); s.add([rK[a][a] for a in S])
    Kp = [And([Implies(rK[a][b], p[b]) for b in S]) for a in S]
    s.add([p[a] == Or([And(rM[a][b], Kp[b]) for b in S]) for a in S])
    s.add(Or([And(p[a], Not(Kp[a])) for a in S]))
    s.add([Or([rM[a][b] for b in S]) for a in S])
    if s.check() == sat:
        m = s.model(); v = lambda b: is_true(m.eval(b, model_completion=True))
        res = dict(n=n, R_K=[[int(v(rK[a][b])) for b in S] for a in S], R_M=[[int(v(rM[a][b])) for b in S] for a in S], p=[int(v(x)) for x in p])
        break
(R / "resultados" / "dummett.json").write_text(json.dumps(res, indent=1))
print(res)
