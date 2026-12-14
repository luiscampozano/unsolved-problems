"""F4 (S-FAN), pregunta surgida de `Salidas.fan_kp_no_global`: ¿existe un modelo al estilo de Fan
(dominio de proposiciones P cerrado bajo complemento y bajo K, pero no necesariamente bajo ∧)
donde KP valga en TODOS los estados (como axioma global) y aun así la omnisciencia falle?

Busca marcos de n estados con:
  R_K reflexiva (K factivo), R_□ cualquiera, P ⊆ subconjuntos de estados;
  P cerrado bajo complemento y bajo la operación K (lo que Fan exige; arXiv:2611.29149, §3);
  KP global: para todo X en P y todo estado w de X, existe v con R_□ w v y v en K(X);
  no omnisciencia: hay X en P y w en X con w fuera de K(X).
Si encuentra uno, lo imprime y lo guarda en resultados/fan_global.json.
"""
import itertools, json, pathlib
from z3 import Bool, Solver, And, Or, Not, Implies, sat, is_true, set_param

set_param("smt.random_seed", 0)
R = pathlib.Path(__file__).resolve().parents[1]


def buscar(n):
    S = range(n)
    subs = list(range(2 ** n))
    rK = [[Bool(f"rK_{a}_{b}") for b in S] for a in S]
    rM = [[Bool(f"rM_{a}_{b}") for b in S] for a in S]
    inP = [Bool(f"P_{x}") for x in subs]
    s = Solver()
    s.add([rK[a][a] for a in S])
    en = lambda x, w: bool((x >> w) & 1)

    def kset(x):  # vector simbólico de K(x)
        return [And([Implies(rK[w][v], en(x, v)) for v in S if not en(x, v)] or [True]) for w in S]

    def en_P(vec):  # el subconjunto simbólico vec está en P
        return Or([And(inP[y], And([vec[w] == en(y, w) for w in S])) for y in subs])

    for x in subs:
        comp = (2 ** n - 1) ^ x
        kx = kset(x)
        s.add(Implies(inP[x], inP[comp]))
        s.add(Implies(inP[x], en_P(kx)))
        for w in S:
            if en(x, w):
                s.add(Implies(inP[x], Or([And(rM[w][v], kx[v]) for v in S])))
    s.add(Or([And(inP[x], Not(kset(x)[w])) for x in subs for w in S if en(x, w)]))
    if s.check() != sat:
        return None
    m = s.model()
    val = lambda b: is_true(m.eval(b, model_completion=True))
    return dict(n=n,
                R_K=[[int(val(rK[a][b])) for b in S] for a in S],
                R_M=[[int(val(rM[a][b])) for b in S] for a in S],
                P=[[w for w in S if en(x, w)] for x in subs if val(inP[x])])


def main():
    res = None
    for n in (2, 3, 4):
        res = buscar(n)
        print(f"n={n}:", "MODELO" if res else "ninguno")
        if res:
            break
    (R / "resultados").mkdir(exist_ok=True)
    (R / "resultados" / "fan_global.json").write_text(json.dumps(res, indent=1))
    print(json.dumps(res))


if __name__ == "__main__":
    main()
