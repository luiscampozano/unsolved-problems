"""Ronda 2, línea 3 (R3-b): ¿está dominada en exactitud la credibilidad mitadista? (definición explícita propia)

Credibilidad centrada al despertar: c = (u, v, w) para (H1, T1, T2), u+v+w = 1.
Inexactitud de Brier en una ubicación con verdad e: Σ (c_i - e_i)^2.
  Mundo cara: una ubicación (H1).  Mundo sello: dos ubicaciones (T1, T2).
  Agregación TOTAL: suma por mundo.  PROMEDIO: suma / número de despertares del mundo.
c' DOMINA a c si su inexactitud es estrictamente menor en ambos mundos.
También se evalúa solo la credibilidad en cara (x) con la misma idea.
Analogía de planta: un instrumento domina a otro si mide mejor en todas las condiciones de operación.
Salida: resultados/r3_dominancia.json
"""
import json, os
from fractions import Fraction as F
from z3 import Reals, Real, RealVal, Solver, And, sat, unsat, Q

def brier(c, e):
    return sum((ci - ei) ** 2 for ci, ei in zip(c, e))

def inexactitud(c, agregacion):
    H = brier(c, (1, 0, 0))
    T = brier(c, (0, 1, 0)) + brier(c, (0, 0, 1))
    return (H, T) if agregacion == 'total' else (H, T / 2)

def dominada(c0, agregacion):
    u, v, w = Reals('u v w')
    s = Solver()
    H0, T0 = inexactitud(c0, agregacion)
    H1, T1 = inexactitud((u, v, w), agregacion)
    s.add(u >= 0, v >= 0, w >= 0, u + v + w == 1, H1 < H0, T1 < T0)
    r = s.check()
    if r == sat:
        m = s.model()
        return True, [str(m[u]), str(m[v]), str(m[w])]
    assert r == unsat
    return False, None

def dominada_solo_cara(x0, agregacion):
    x = Real('x')
    nT = 2 if agregacion == 'total' else 1      # promedio: cada mundo pesa una vez
    s = Solver()
    s.add(x >= 0, x <= 1, (1 - x) ** 2 < (1 - x0) ** 2, nT * x ** 2 < nT * x0 ** 2)
    return s.check() == sat

CANDIDATAS = {
    'lewisiana/mitad (1/2, 1/4, 1/4)': (Q(1, 2), Q(1, 4), Q(1, 4)),
    'tercerista (1/3, 1/3, 1/3)': (Q(1, 3), Q(1, 3), Q(1, 3)),
    'mitad con H1=1/2, T1=1/2, T2=0': (Q(1, 2), Q(1, 2), RealVal(0)),
}
res = {}
for nombre, c in CANDIDATAS.items():
    for ag in ('promedio', 'total'):
        d, testigo = dominada(c, ag)
        res[f'{nombre} | {ag}'] = {'dominada': d, 'la_domina': testigo}
for x0 in (F(1, 2), F(1, 3)):
    for ag in ('promedio', 'total'):
        res[f'solo cara x={x0} | {ag}'] = {'dominada': dominada_solo_cara(Q(x0.numerator, x0.denominator), ag)}
os.makedirs(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'resultados'), exist_ok=True)
json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'resultados', 'r3_dominancia.json'), 'w'), indent=1, ensure_ascii=False)
for k, v in res.items():
    print(k, v)
