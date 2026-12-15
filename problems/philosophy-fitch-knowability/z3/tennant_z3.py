"""F4 (S-CART con sintaxis), continuación del §19 del diario: ¿hay modelos de 4 o 5 mundos donde
TKP valga para todas las fórmulas cartesianas de profundidad ≤ 4 (una letra p) y haya una verdad
desconocida?

"Cartesiana" se aproxima como en tennant_sintactico.py: Kφ satisfacible en algún modelo de ≤ 2
mundos con K reflexivo. Las fórmulas de profundidad ≤ 3 y las unarias de profundidad 4 entran
directo en Z3, con una variable por fórmula y mundo. Las conjunciones de profundidad 4 (1,7 millones)
entran por refinamiento: se busca un modelo, se buscan conjunciones cartesianas que lo violen, se
agregan como restricción y se repite.

Resultado: resultados/tennant_z3.json.
"""
import json, pathlib, sys
from z3 import Bool, Solver, And, Or, Not, Implies, sat, is_true, set_param

set_param("smt.random_seed", 0)
R = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(R))
import tennant_sintactico as T

F3 = T.formulas(3)
POOL = [M for n in (1, 2) for M in T.modelos(n)]


def cart(f):
    return any(T.ev(("K", f), N, {}) for N in POOL)


def ksig(f):
    s = 0
    for i, N in enumerate(POOL):
        s |= T.ev(("K", f), N, {}) << (2 * i)
    return s


def texto(f):
    t = f[0]
    if t == "p":
        return "p"
    if t == "neg":
        return "¬" + texto(f[1])
    if t == "K":
        return "K" + texto(f[1])
    if t == "dia":
        return "◇" + texto(f[1])
    return "(" + texto(f[1]) + " ∧ " + texto(f[2]) + ")"


def buscar(n, max_iter=200):
    S = range(n)
    rk = [[Bool(f"rk_{a}_{b}") for b in S] for a in S]
    rm = [[Bool(f"rm_{a}_{b}") for b in S] for a in S]
    s = Solver()
    s.add([rk[a][a] for a in S])
    var = {}
    contador = [0]

    def d(f):
        if f in var:
            return var[f]
        t = f[0]
        if t == "p":
            v = [Bool(f"p_{w}") for w in S]
        else:
            contador[0] += 1
            v = [Bool(f"f{contador[0]}_{w}") for w in S]   # nombre único (corrige choque de nombres)
            if t == "neg":
                a = d(f[1]); s.add([v[w] == Not(a[w]) for w in S])
            elif t == "and":
                a, b = d(f[1]), d(f[2]); s.add([v[w] == And(a[w], b[w]) for w in S])
            elif t == "K":
                a = d(f[1]); s.add([v[w] == And([Implies(rk[w][u], a[u]) for u in S]) for w in S])
            else:
                a = d(f[1]); s.add([v[w] == Or([And(rm[w][u], a[u]) for u in S]) for w in S])
        var[f] = v
        return v

    def tkp(f):
        a = d(f); ka = d(("K", f))
        s.add([Implies(a[w], Or([And(rm[w][u], ka[u]) for u in S])) for w in S])

    p, kp = d(("p",)), d(("K", ("p",)))
    s.add(Or([And(p[w], Not(kp[w])) for w in S]))          # verdad desconocida
    U = [(op, f) for f in F3 for op in ("neg", "K", "dia")]
    for f in F3 + U:
        if cart(f):
            tkp(f)
    KS = {f: ksig(f) for f in F3}
    agregadas = 0
    agregadas_lista = []
    for it in range(max_iter):
        if s.check() != sat:
            return dict(n=n, resultado="ninguno", conjunciones_agregadas=agregadas, iteraciones=it,
                        conjunciones=[texto(g) for g in agregadas_lista],
                        modelo_previo=modelo_previo)
        m = s.model()
        val = lambda b: is_true(m.eval(b, model_completion=True))
        rkm = tuple(sum(1 << b for b in S if val(rk[a][b])) for a in S)
        rmm = tuple(sum(1 << b for b in S if val(rm[a][b])) for a in S)
        pv = sum(1 << w for w in S if val(p[w]))
        M = (n, rkm, rmm, pv)
        modelo_previo = dict(rk=rkm, rm=rmm, p=pv)
        Kt = [sum(1 << w for w in S if rkm[w] & ~x == 0) for x in range(1 << n)]
        Dt = [sum(1 << w for w in S if rmm[w] & x) for x in range(1 << n)]
        den = {f: T.ev(f, M, {}) for f in F3}
        grupos = {}
        for f, x in den.items():
            grupos.setdefault(x, []).append(f)
        nuevas = []
        for a in grupos:
            for b in grupos:
                x = a & b
                if x & ~Dt[Kt[x]]:
                    par = next(((fa, fb) for fa in grupos[a] for fb in grupos[b] if KS[fa] & KS[fb]), None)
                    if par:
                        nuevas.append(("and", par[0], par[1]))
        if not nuevas:
            return dict(n=n, resultado="HALLADO", modelo=dict(rk=rkm, rm=rmm, p=pv),
                        conjunciones_agregadas=agregadas, iteraciones=it)
        for g in nuevas:
            tkp(g)
            agregadas_lista.append(g)
        agregadas += len(nuevas)
    return dict(n=n, resultado="sin decidir (límite de iteraciones)", conjunciones_agregadas=agregadas)


if __name__ == "__main__":
    res = []
    for n in (3, 4, 5, 6):
        r = buscar(n)
        print(r, flush=True)
        res.append(r)
        if r["resultado"] == "HALLADO":
            break
    # v-auditoría: solo se guarda el veredicto, que es determinista. El modelo intermedio y las
    # conjunciones agregadas dependen del orden en que Z3 devuelve modelos (Gemini, §1.1) y van
    # a resultados/no_deterministas/, que reproducir.sh no compara.
    (R.parent / "resultados" / "tennant_z3.json").write_text(json.dumps(
        [dict(n=r["n"], resultado=r["resultado"]) for r in res], indent=1, ensure_ascii=False))
    nd = R.parent / "resultados" / "no_deterministas"
    nd.mkdir(exist_ok=True)
    (nd / "tennant_z3_detalle.json").write_text(json.dumps(res, indent=1, ensure_ascii=False))
