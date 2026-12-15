"""Motor de variantes de la Bella Durmiente (ronda 2, pre-registro §11.2 del diario).

Una VARIANTE es una lista de mundos (chance, despertares). Cada despertar es una
tupla de observaciones en orden (p.ej. ('a',) o ('a','m')); como dentro de un
despertar la Bella recuerda, su "experiencia" (celda) es el prefijo observado.
Siempre hay un domingo 'S' (una vez por mundo, sin pérdida de memoria).

AGENTE = regla de credibilidad × regla de decisión (9 agentes).
DUTCH BOOK = apuestas sobre mundos, una por celda, que el agente acepta
(valor ≥ 0 cada una) y que suman pérdida ≥ 1 en todos los mundos.
Se decide con Z3 en aritmética racional exacta.
Analogía de planta: una prueba de esfuerzo; el corredor de apuestas busca
la combinación de cargas que rompe el diseño.
"""
from fractions import Fraction as F
from z3 import Real, Solver, Sum, sat, unsat, RealVal

REGLAS = ('tercio', 'lewis', 'mitad')
DECISIONES = ('CDT', 'EDT-celda', 'EDT-sim')
AGENTES = [(r, d) for r in REGLAS for d in DECISIONES]
SWAP = {'a': 'b', 'b': 'a'}


def celdas_de(variante):
    """Celdas (prefijos) y conteos n(w,c); N(w) = número de despertares."""
    n = {}
    for wi, (_, desp) in enumerate(variante):
        for d in desp:
            for k in range(1, len(d) + 1):
                c = d[:k]
                n.setdefault(c, [0] * len(variante))
                n[c][wi] += 1
    N = [len(desp) for _, desp in variante]
    return n, N


def credibilidad(regla, variante, c, n, N):
    ch = [w[0] for w in variante]
    if c == 'S':
        pesos = ch[:]
    elif regla == 'tercio':
        pesos = [ch[i] * n[c][i] for i in range(len(ch))]
    elif regla == 'lewis':
        pesos = [ch[i] * F(n[c][i], N[i]) for i in range(len(ch))]
    elif regla == 'mitad':
        pesos = [ch[i] if n[c][i] >= 1 else F(0) for i in range(len(ch))]
    z = sum(pesos)
    return [p / z for p in pesos]


def swap_celda(c):
    return tuple(SWAP.get(o, o) for o in c)


def simetria(variante):
    """Permutación de mundos σ inducida por a↔b, o None si la variante no es simétrica."""
    sw = [(ch, tuple(swap_celda(d) for d in desp)) for ch, desp in variante]
    usados, sigma = set(), []
    for w in sw:
        j = next((k for k, v in enumerate(variante) if k not in usados and v == w), None)
        if j is None:
            return None
        usados.add(j); sigma.append(j)
    return sigma


def hay_dutch_book(variante, agente, devolver_libro=False):
    regla, dec = agente
    n, N = celdas_de(variante)
    W = range(len(variante))
    celdas = ['S'] + sorted(n)
    nn = dict(n); nn['S'] = [1] * len(variante)
    x = {c: [Real(f'x_{ci}_{w}') for w in W] for ci, c in enumerate(celdas)}
    s = Solver()
    sigma = simetria(variante) if dec == 'EDT-sim' else None
    if dec == 'EDT-sim' and sigma is not None:
        for c in celdas:
            cs = c if c == 'S' else swap_celda(c)
            for w in W:
                # apuestas equivariantes. Como el conjunto de Dutch books es un cono convexo invariante
                # por la simetría, esta restricción no cambia si existe un libro (auditoría v2 de Gemini
                # Hydrogen, comprobado); solo hace que el testigo de Z3 sea equivariante.
                s.add(x[cs][sigma[w]] == x[c][w])
    for c in celdas:
        cred = credibilidad(regla, variante, c, n, N)
        if dec == 'CDT' or c == 'S':
            val = Sum([RealVal(str(cred[w])) * x[c][w] for w in W])
        elif dec == 'EDT-celda' or sigma is None:
            val = Sum([RealVal(str(cred[w] * nn[c][w])) * x[c][w] for w in W])
        else:  # EDT-sim: la decisión en c va junto con la de su imagen por la simetría
            orb = [c] if swap_celda(c) == c or swap_celda(c) not in nn else [c, swap_celda(c)]
            val = Sum([RealVal(str(cred[w] * nn[cc][w])) * x[cc][w] for w in W for cc in orb])
        s.add(val >= 0)
    for w in W:
        s.add(Sum([RealVal(nn[c][w]) * x[c][w] for c in celdas]) <= -1)
    r = s.check()
    if r not in (sat, unsat):
        raise RuntimeError('Z3 no decidió')
    if r == unsat:
        return (False, None) if devolver_libro else False
    if not devolver_libro:
        return True
    m = s.model()
    libro = {('S' if c == 'S' else '·'.join(c)): [str(m.eval(x[c][w], model_completion=True)) for w in W] for c in celdas}
    return True, libro


def verificar_libro(variante, agente, libro):
    """Comprobación exacta independiente (fracciones de Python) de un libro hallado por Z3."""
    regla, dec = agente
    n, N = celdas_de(variante)
    W = range(len(variante))
    nn = dict(n); nn['S'] = [1] * len(variante)
    X = {('S' if k == 'S' else tuple(k.split('·'))): [F(v) for v in vs] for k, vs in libro.items()}
    sigma = simetria(variante)
    for c, xs in X.items():
        cred = credibilidad(regla, variante, c, n, N)
        if dec == 'CDT' or c == 'S':
            val = sum(cred[w] * xs[w] for w in W)
        elif dec == 'EDT-celda' or sigma is None:
            val = sum(cred[w] * nn[c][w] * xs[w] for w in W)
        else:
            orb = [c] if swap_celda(c) == c or swap_celda(c) not in nn else [c, swap_celda(c)]
            val = sum(cred[w] * nn[cc][w] * X[cc][w] for w in W for cc in orb)
        if val < 0:
            return False
    return all(sum(nn[c][w] * X[c][w] for c in X) <= -1 for w in W)


# Variantes de referencia (nombres para el paper)
ORIGINAL = [(F(1, 2), (('a',),)), (F(1, 2), (('a',), ('a',)))]
ORIGINAL_LUNES = [(F(1, 2), (('a', 'm'),)), (F(1, 2), (('a', 'm'), ('a',)))]
CONITZER = [(F(1, 4), (('a',), ('g',))), (F(1, 4), (('a',), ('b',))),
            (F(1, 4), (('b',), ('a',))), (F(1, 4), (('b',), ('g',)))]
