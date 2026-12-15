"""Exploratorio (23:50): invariancia ante un detalle irrelevante (idea del Technicolor de Titelbaum 2008).

En cada variante de la familia A se agrega a cada despertar un detalle al azar (rojo o azul,
probabilidad 1/2, independiente de todo). Se compara la credibilidad en cada mundo original
ANTES (sin color) y DESPUÉS (viendo, por ejemplo, rojo) para las tres reglas.
Principio II: un detalle estadísticamente irrelevante no debe cambiar la credibilidad en los mundos.
Salida: resultados/r4_invariancia.json
"""
import importlib.util, itertools, json, os
from fractions import Fraction as F
AQUI = os.path.dirname(os.path.abspath(__file__))
def cargar(n, ruta):
    spec = importlib.util.spec_from_file_location(n, ruta)
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m
M = cargar('motor', os.path.join(AQUI, '..', 'variantes', 'motor.py'))
G = cargar('generar', os.path.join(AQUI, '..', 'variantes', 'generar.py'))

def colorear(v):
    """Refina cada mundo por las asignaciones de color; devuelve (variante refinada, mundo original de cada refinado)."""
    nueva, origen = [], []
    for wi, (ch, desp) in enumerate(v):
        for cols in itertools.product('RA', repeat=len(desp)):
            nueva.append((ch * F(1, 2 ** len(desp)), tuple((d[0] + cols[i],) + d[1:] for i, d in enumerate(desp))))
            origen.append(wi)
    return nueva, origen

viol = {r: 0 for r in M.REGLAS}; comparaciones = 0; ejemplo = {}
vistos = set()
for v in G.familia('A'):
    k = G.clave(v)
    if k in vistos: continue
    vistos.add(k)
    n, N = M.celdas_de(v)
    vr, orig = colorear(v)
    nr, Nr = M.celdas_de(vr)
    for c in n:
        cr = (c[0] + 'R',) + c[1:]          # la misma experiencia, viendo rojo
        if cr not in nr: continue
        comparaciones += 1
        for r in M.REGLAS:
            antes = M.credibilidad(r, v, c, n, N)
            cref = M.credibilidad(r, vr, cr, nr, Nr)
            despues = [sum(cref[j] for j in range(len(vr)) if orig[j] == w) for w in range(len(v))]
            if antes != despues:
                viol[r] += 1
                ejemplo.setdefault(r, {'variante': [[str(ch), [list(d) for d in desp]] for ch, desp in v], 'celda': '·'.join(c), 'antes': [str(x) for x in antes], 'despues': [str(x) for x in despues]})
out = {'variantes': len(vistos), 'comparaciones': comparaciones, 'cambios_por_regla': viol, 'ejemplos': ejemplo}
json.dump(out, open(os.path.join(AQUI, '..', 'resultados', 'r4_invariancia.json'), 'w'), indent=1, ensure_ascii=False)
print({k: v for k, v in out.items() if k != 'ejemplos'})
