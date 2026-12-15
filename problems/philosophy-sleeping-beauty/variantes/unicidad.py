"""Ronda 2 (exploratorio, no pre-registrado): ¿es μ·n la ÚNICA forma de apostar que resiste?

Prueba de perturbación: en cada variante de la familia A, se toma un agente que valora como
μ·n (tercio+CDT) en todas las celdas salvo una, donde se altera el peso de un mundo en ±10 %.
Si siempre aparece un Dutch book (cuando la celda alterada es posible en ≥ 2 mundos), es evidencia
de que la conducta de apuesta coherente es única. La prueba general se hizo después en Lean
(`lean/SleepingBeauty/Unicidad.lean`, teorema `caracterizacion`); este script queda como evidencia previa.
Salida: resultados/r1_unicidad.json
"""
import importlib.util, itertools, json, os
from fractions import Fraction as F
from z3 import Real, Solver, Sum, RealVal, sat, unsat
AQUI = os.path.dirname(os.path.abspath(__file__))
def cargar(n):
    spec = importlib.util.spec_from_file_location(n, os.path.join(AQUI, f'{n}.py'))
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m
M = cargar('motor'); G = cargar('generar')

def bookable(v, pesos):
    n, N = M.celdas_de(v); W = range(len(v))
    celdas = ['S'] + sorted(n); nn = dict(n); nn['S'] = [1] * len(v)
    x = {c: [Real(f'x{i}_{w}') for w in W] for i, c in enumerate(celdas)}
    s = Solver()
    for c in celdas:
        s.add(Sum([RealVal(str(pesos[c][w])) * x[c][w] for w in W]) >= 0)
    for w in W:
        s.add(Sum([RealVal(nn[c][w]) * x[c][w] for c in celdas]) <= -1)
    return s.check() == sat

vistos, total, probadas, caen, excepciones = set(), 0, 0, 0, []
for v in G.familia('A'):
    k = G.clave(v)
    if k in vistos: continue
    vistos.add(k); total += 1
    n, N = M.celdas_de(v)
    base = {c: [v[w][0] * n[c][w] for w in range(len(v))] for c in n}
    base['S'] = [ch for ch, _ in v]
    for c in sorted(n):
        vivos = [w for w in range(len(v)) if n[c][w] > 0]
        if len(vivos) < 2: continue
        for factor in (F(11, 10), F(9, 10)):
            p = {cc: list(ws) for cc, ws in base.items()}
            p[c][vivos[0]] *= factor
            probadas += 1
            if bookable(v, p): caen += 1
            else: excepciones.append({'variante': [[str(ch), [list(d) for d in desp]] for ch, desp in v], 'celda': '·'.join(c), 'factor': str(factor)})
        break   # una celda por variante basta para el muestreo
out = {'variantes': total, 'perturbaciones': probadas, 'con_dutch_book': caen, 'excepciones': excepciones[:20], 'n_excepciones': len(excepciones)}
json.dump(out, open(os.path.join(AQUI, '..', 'resultados', 'r1_unicidad.json'), 'w'), indent=1, ensure_ascii=False)
print({k: v for k, v in out.items() if k != 'excepciones'})
