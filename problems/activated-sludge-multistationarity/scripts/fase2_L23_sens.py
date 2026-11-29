"""L2.3: desde el caso biestable encontrado, mover un parámetro a la vez hacia su valor ASM1 por defecto
y ver cuándo desaparece la segunda coexistencia (cuántas raíces tiene G)."""
import os
import json, numpy as np, warnings
warnings.filterwarnings('ignore')
from fase2_L23_psi import G_curve, n_roots, ASM1
c = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'datos', 'l23_caso1.json'))); p0, op0 = c['p'], c['op']
def roots(p, op):
    Os, G, g3 = G_curve(p, 1 / op['SRT'], op['kla'] * op['HRT'], op['Sin'], op['Nin'], nO=3000)
    return n_roots(Os, G) if g3 >= 0 else -1
print("caso base:", roots(p0, op0))
for k in ('muHm', 'KS', 'KOH', 'KNO', 'etag', 'bH', 'YH', 'muAm', 'KNH', 'KOA', 'bA', 'YA', 'iXB'):
    row = []
    for t in np.linspace(0, 1, 6):
        p = dict(p0); p[k] = p0[k] + t * (ASM1[k] - p0[k]); row.append(roots(p, op0))
    print(f"{k:5s} {p0[k]:8.3f} -> {ASM1[k]:6.3f}: raíces {row}")
for k, vals in (('kla', [3, 5, 7.9, 10, 15, 25]), ('SRT', [10, 20, 30, 55, 80]), ('HRT', [0.5, 1, 2.29, 3]), ('Sin', [100, 200, 292, 500]), ('Nin', [15, 25, 33, 50, 80])):
    print(k, [(v, roots(p0, dict(op0, **{k: v}))) for v in vals])
