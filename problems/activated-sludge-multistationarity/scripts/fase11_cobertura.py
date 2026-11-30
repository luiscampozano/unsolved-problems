"""Verifica que la unión de las subcajas certificadas ("DEMOSTRADO", 0 sin certificar) en los registros de
datos/fase11/ cubra toda la caja O ∈ [0,003; 7,99] × TRS ∈ [3; 30] × κ ∈ [2; 400] × s ∈ [0,25; 1,75].
Método: rejilla con todos los cortes de los registros; cada celda de la rejilla debe estar dentro de alguna subcaja."""
import re, glob, itertools, os, sys
BOX = [(0.003, 7.99), (3.0, 30.0), (2.0, 400.0), (0.25, 1.75)]
d = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'datos', 'fase11')
cajas = []
for f in glob.glob(os.path.join(d, '**', '*.txt'), recursive=True):
    t = open(f).read()
    if 'DEMOSTRADO' not in t or re.search(r'sin certificar: [1-9]', t): continue
    h = [l for l in t.splitlines() if l.startswith('caja:')][0]
    n = [float(x) for x in re.findall(r'[0-9]+(?:\.[0-9]+)?', h)][:8]
    cajas.append([(n[0], n[1]), (n[2], n[3]), (n[4], n[5]), (n[6], n[7])])
cortes = [sorted({b[k][0] for b in cajas} | {b[k][1] for b in cajas} | set(BOX[k])) for k in range(4)]
cortes = [[c for c in cs if BOX[k][0] <= c <= BOX[k][1]] for k, cs in enumerate(cortes)]
faltan = 0
for idx in itertools.product(*[range(len(c) - 1) for c in cortes]):
    cel = [(cortes[k][i], cortes[k][i + 1]) for k, i in enumerate(idx)]
    mid = [(a + b) / 2 for a, b in cel]
    if not any(all(b[k][0] - 1e-9 <= cel[k][0] and cel[k][1] <= b[k][1] + 1e-9 for k in range(4)) for b in cajas):
        faltan += 1
        if faltan <= 40: print('sin cubrir:', cel)
print(f"{len(cajas)} subcajas certificadas; celdas de la rejilla sin cubrir: {faltan}")
if not faltan: print("=> COBERTURA COMPLETA")
