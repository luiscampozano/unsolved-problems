"""Cruce teorema ↔ búsqueda (exploratorio): el teorema `Unicidad.caracterizacion` + `sin_dutch_book`
dice que una agente CDT o EDT-celda cae EXACTAMENTE cuando, en alguna experiencia, sus pesos no son
proporcionales a chance·n. Aquí se predice así cada caída y se compara, variante por variante,
con lo que encuentra Z3 por programación lineal en la familia A.
Uso: python3 -I prediccion.py <fragmento> <total>   → resultados/r1_prediccion_<i>.json
"""
import importlib.util, hashlib, json, os, sys
from fractions import Fraction as F
AQUI = os.path.dirname(os.path.abspath(__file__))
def cargar(n):
    spec = importlib.util.spec_from_file_location(n, os.path.join(AQUI, f'{n}.py'))
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m
M = cargar('motor'); G = cargar('generar')

def predice_caida(v, regla, dec):
    n, N = M.celdas_de(v)
    for c in n:
        cred = M.credibilidad(regla, v, c, n, N)
        a = [cred[w] * (n[c][w] if dec == 'EDT-celda' else 1) for w in range(len(v))]
        b = [v[w][0] * n[c][w] for w in range(len(v))]
        w0 = next(w for w in range(len(v)) if b[w] != 0)
        k = a[w0] / b[w0]
        if k <= 0 or any(a[w] != k * b[w] for w in range(len(v))):
            return True
    return False

frag, total = int(sys.argv[1]), int(sys.argv[2])
vistos, n, discrepancias, caidas = set(), 0, [], {}
for v in G.familia('A'):
    k = G.clave(v)
    if int(hashlib.sha256(repr(k).encode()).hexdigest(), 16) % total != frag or k in vistos:
        continue
    vistos.add(k); n += 1
    for regla in M.REGLAS:
        for dec in ('CDT', 'EDT-celda'):
            p = predice_caida(v, regla, dec)
            z = M.hay_dutch_book(v, (regla, dec))
            caidas[f'{regla}+{dec}'] = caidas.get(f'{regla}+{dec}', 0) + z
            if p != z:
                discrepancias.append({'variante': [[str(ch), [list(d) for d in desp]] for ch, desp in v], 'agente': f'{regla}+{dec}', 'teorema': p, 'z3': z})
out = {'fragmento': frag, 'variantes': n, 'comparaciones': 6 * n, 'discrepancias': len(discrepancias), 'ejemplos': discrepancias[:10], 'caidas_z3': caidas}
json.dump(out, open(os.path.join(AQUI, '..', 'resultados', 'variantes', f'pred_frag_{frag}.json'), 'w'), indent=1, ensure_ascii=False)
print(frag, n, 'variantes', 6 * n, 'comparaciones', len(discrepancias), 'discrepancias')
