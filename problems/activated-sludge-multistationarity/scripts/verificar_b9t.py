"""Verificación de cobertura de B9 con temperatura (L2.4 con amonificación, T ∈ [10, 20] °C).

Reúne TODAS las cajas con resultado DEMOSTRADO (registros en datos/temp/**/log_*.txt con «sin certificar: 0;» y
los resúmenes de Oracle en datos/fase13v/oracle/resumen_*.txt) y comprueba que cubren el dominio del enunciado
O ∈ [0,003; 9] mg/L × TRS ∈ [3, 30] d × s ∈ [0,25; 1,75] × T ∈ [10, 20] °C:

 1. Monotonía (fase13_monotonia_temp): sus cajas cubren todo el dominio.
 2. Principal (fase13_L24amon_temp): sus cajas cubren todo el dominio. Una caja corrida con VDELEG=δ certifica
    todo salvo la coexistencia con viaA ≤ δ.
 3. Capa del umbral (fase13v_umbral): para cada caja principal con VDELEG=δ, las cajas de la capa (O, TRS, s,
    v, T) cubren esa caja × v ∈ [10⁻⁶, δ] (por debajo de v = 10⁻⁶ fase13v comprueba que no hay coexistencia).

La cobertura se comprueba con rejillas: todos los extremos de las cajas que tocan la región definen una rejilla;
el punto medio de cada celda de la rejilla debe caer en alguna caja DEMOSTRADO (las cajas son productos de
intervalos, así que una celda cuyo punto medio está dentro de una caja está entera dentro).
Uso: python3 verificar_b9t.py"""
import glob, itertools, os, re, sys
import numpy as np

AQUI = os.path.dirname(os.path.abspath(__file__))
DOM = [(0.003, 9.0), (3.0, 30.0), (0.25, 1.75), (10.0, 20.0)]
EPS = 1e-9


def comandos_demostrados():
    cmds = set()
    for f in glob.glob(os.path.join(AQUI, 'datos', 'temp', '**', 'log_*.txt'), recursive=True):
        t = open(f, errors='replace').read()
        cmd = t.split('\n', 1)[0].strip()
        if 'monotonia' in cmd:
            if 'DEMOSTRADO' in t and re.search(r'sin certificar 0;.*sin certificar 0;', t): cmds.add(cmd)
        elif 'DEMOSTRADO' in t and 'sin certificar: 0;' in t:
            cmds.add(cmd)
    for f in glob.glob(os.path.join(AQUI, 'datos', 'fase13v', 'oracle', 'resumen_*.txt')):
        for l in open(f):
            if l.startswith('#') or not l.strip(): continue
            cmds.add(l.split('\t')[2].strip())
    return cmds


def parse(cmd):
    pre, a = cmd.split('.py ', 1); a = list(map(float, a.split()[1:]))
    m = re.search(r'VDELEG=([0-9.eE-]+)', pre)
    if 'fase13v_umbral' in pre:     # O0 O1 TRS0 TRS1 s0 s1 v0 v1 T0 T1
        return 'v', [(a[0], a[1]), (a[2], a[3]), (a[4], a[5]), (a[8], a[9]), (a[6], a[7])], None
    if 'monotonia' in pre:          # O0 O1 TRS0 TRS1 s0 s1 T0 T1
        return 'm', [(a[0], a[1]), (a[2], a[3]), (a[4], a[5]), (a[6], a[7])], None
    if 'fase13_L24amon' in pre:
        return 'p', [(a[0], a[1]), (a[2], a[3]), (a[4], a[5]), (a[6], a[7])], (float(m.group(1)) if m else None)
    return None, None, None


def dentro(p, c):
    return all(c[i][0] - EPS <= p[i] <= c[i][1] + EPS for i in range(len(p)))


def cubre(region, cajas, nombre, maxceldas=5_000_000):
    """¿La unión de 'cajas' cubre la región (producto de intervalos)? Rejilla de extremos."""
    nd = len(region)
    rel = [c for c in cajas if all(c[i][1] > region[i][0] - EPS and c[i][0] < region[i][1] + EPS for i in range(nd))]
    if not rel: return False, f'{nombre}: ninguna caja'
    cortes = []
    for i in range(nd):
        xs = {region[i][0], region[i][1]} | {c[i][0] for c in rel} | {c[i][1] for c in rel}
        cortes.append(np.array(sorted(x for x in xs if region[i][0] - EPS <= x <= region[i][1] + EPS)))
    n = int(np.prod([len(c) - 1 for c in cortes]))
    if n > maxceldas: return False, f'{nombre}: rejilla demasiado grande ({n})'
    for cel in itertools.product(*[range(len(c) - 1) for c in cortes]):
        mid = [(cortes[i][cel[i]] + cortes[i][cel[i] + 1]) / 2 for i in range(nd)]
        if (cortes[0][cel[0] + 1] - cortes[0][cel[0]]) < 1e-12: continue
        if not any(dentro(mid, c) for c in rel):
            return False, f'{nombre}: sin cubrir el punto {mid}'
    return True, f'{nombre}: {len(rel)} cajas, rejilla {n} celdas, todo cubierto'


def main():
    cmds = comandos_demostrados()
    M, P, Vc = [], [], []
    for cmd in cmds:
        k, caja, d = parse(cmd)
        if k == 'm': M.append(caja)
        elif k == 'p': P.append((caja, d))
        elif k == 'v': Vc.append(caja)
    print(f'demostradas: monotonía {len(M)}, principal {len(P)}, capa {len(Vc)}')
    ok = True
    r, msg = cubre(DOM, M, 'monotonía'); print(msg); ok &= r
    r, msg = cubre(DOM, [c for c, _ in P], 'principal'); print(msg); ok &= r
    # capa: por cada caja principal con VDELEG, la caja × v ∈ [1e-6, δ] debe estar cubierta por la capa.
    # Si otra caja principal SIN VDELEG cubre la misma región, la capa no hace falta allí (se verifica con la rejilla:
    # en ese caso se cuenta esa caja como cubriendo todo v).
    sinv = [c for c, d in P if d is None]
    faltan = 0
    for caja, d in P:
        if d is None: continue
        reg = caja + [(1e-6, d)]
        extra = [c + [(0.0, 1.0)] for c in sinv]
        r, msg = cubre(reg, Vc + extra, f'capa de {caja} (δ = {d})')
        if not r:
            faltan += 1
            if faltan <= 5: print(msg)
    print(f'capa: {sum(1 for _, d in P if d is not None)} cajas con VDELEG, {faltan} sin cubrir')
    ok &= faltan == 0
    print('=> B9 CON TEMPERATURA: COBERTURA COMPLETA' if ok else '=> FALTAN PIEZAS')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
