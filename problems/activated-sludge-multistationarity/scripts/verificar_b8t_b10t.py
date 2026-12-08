"""Verificación de cobertura de B8 y B10 con temperatura (T ∈ [10, 20] °C), como verificar_b9t.py para B9.

Reúne TODAS las cajas con resultado DEMOSTRADO:
 - registros completos (primera línea = la orden, o, si falta, la línea «caja: …» que imprime fase12; «sin certificar: 0;» y
   «DEMOSTRADO»): datos/temp/**/log_*.txt, datos/fase12/**/*.txt y datos/fase14/**/*.txt;
 - resúmenes de Oracle (orden por línea, ya verificados en la máquina): datos/fase12/oracle/resumen*.txt y
   datos/fase14/oracle/resumen_*.txt.
y comprueba con rejillas (todos los extremos de las cajas; el punto medio de cada celda debe caer en una caja) que
cubren el dominio de cada enunciado:
 - B8-T (fase12_asm3_kin_prueba.py, TEMPC y CAJA): O ∈ [0,003; 10] × TRS ∈ [3, 30] d × S_S,in ∈ [20, 300] ×
   T ∈ [10, 20] °C. O = 10 ≥ O_sat(10 °C) ≈ 9,94 (O_sat = 8 mg/L a 20 °C, escalado con APHA): ningún equilibrio por
   encima. X_S,in y ν los recorre cada caja completa.
 - B10-T (fase14_L23siembra_temp.py y fase14n_capa.py): O × TRS ∈ [3, 30] × κ ∈ [2, 400] × s ∈ [0,25; 1,75] por
   tramos de 1 °C; en el tramo [t, t+1], O ∈ [0,003; 400 O_sat(t)/401] (todo equilibrio cumple
   O ≤ κ O_sat/(κ + 1); O_sat decrece con T, así que el máximo del tramo está en t).
Uso: python3 verificar_b8t_b10t.py"""
import glob, os, re, sys
AQUI = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, AQUI)
from verificar_b9t import cubre


def ordenes():
    cmds = set()
    pats = ['datos/temp/**/log_*.txt', 'datos/fase12/**/*.txt', 'datos/fase14/**/*.txt']
    for pat in pats:
        for f in glob.glob(os.path.join(AQUI, pat), recursive=True):
            if os.path.basename(f).startswith('resumen'): continue
            t = open(f, errors='replace').read()
            c = t.split('\n', 1)[0].strip()
            m = None if 'python3' in c else re.search(r'^caja: O ∈ \[([\d.e-]+), ([\d.e-]+)\], TRS ∈ \[([\d.]+), ([\d.]+)\] d, S_S,in ∈ '
                         r'\[([\d.]+), ([\d.]+)\]; cinética: por defecto; T: ([\d.]+):([\d.]+)', t, re.M)
            if m:                              # registros sin la orden: se reconstruye desde la línea «caja:»
                o0, o1, r0, r1, s0, s1, T0, T1 = m.groups()
                c = f'TEMPC={T0}:{T1} CAJA={o0},{o1},{r0},{r1},{s0},{s1} python3 -u -W ignore fase12_asm3_kin_prueba.py 50'
            if ('fase12_asm3' in c or 'fase14' in c) and 'DEMOSTRADO' in t and 'sin certificar: 0;' in t \
                    and not re.search(r'sin certificar: [1-9]', t):
                cmds.add(c)
    for f in glob.glob(os.path.join(AQUI, 'datos', 'fase12', 'oracle', 'resumen*.txt')):
        for l in open(f):
            if l.startswith('#') or not l.strip(): continue
            if '|' in l:                       # n|T|CAJA|resultado
                n, tc, r = l.strip().split('|')
                if re.search(r'sin certificar: 0\b', r):
                    T, C = tc.split(' ')
                    cmds.add(f'TEMPC={T} CAJA={C} python3 -u -W ignore fase12_asm3_kin_prueba.py 50')
            else:
                p = l.split('\t')
                if p[1] == 'DEMOSTRADO': cmds.add(p[2].strip())
    for f in glob.glob(os.path.join(AQUI, 'datos', 'fase14', 'oracle', 'resumen_*.txt')):
        for l in open(f):
            if l.startswith('#') or not l.strip(): continue
            p = l.split('\t')
            if p[1] == 'DEMOSTRADO': cmds.add(p[2].strip())
    return cmds


def main():
    from flint import arb
    import fase14_L23siembra_temp as F
    B8, B10 = [], []
    for c in ordenes():
        if 'fase12_asm3' in c:
            T = re.search(r'TEMPC=([\d.]+):([\d.]+)', c); C = re.search(r'CAJA=(\S+)', c)
            if not (T and C) or 'KIN=' in c: continue
            o0, o1, r0, r1, s0, s1 = map(float, C.group(1).split(','))
            B8.append([(o0, o1), (r0, r1), (s0, s1), (float(T.group(1)), float(T.group(2)))])
        elif 'fase14' in c:
            a = list(map(float, c.split('.py ', 1)[1].split()[1:]))
            if 'NMAX=5' not in c or len(a) != 10: continue
            B10.append([(a[0], a[1]), (a[2], a[3]), (a[4], a[5]), (a[6], a[7]), (a[8], a[9])])
    print(f'demostradas: B8-T {len(B8)} cajas, B10-T {len(B10)} cajas')
    todo = True
    ok, msg = cubre([(0.003, 10.0), (3.0, 30.0), (20.0, 300.0), (10.0, 20.0)], B8, 'B8-T')
    print(msg); todo &= ok
    osat = lambda T: float((8 * F._fsat(arb(T)) / F._F15).mid())
    for t in range(10, 20):
        om = 400 * osat(t) / 401 * 1.0005
        ok, msg = cubre([(0.003, om), (3.0, 30.0), (2.0, 400.0), (0.25, 1.75), (t, t + 1.0)], B10,
                        f'B10-T {t}–{t + 1} °C (O ≤ {om:.3f})')
        print(msg); todo &= ok
    print('=> B8 Y B10 CON TEMPERATURA: COBERTURA COMPLETA' if todo else '=> FALTAN PIEZAS')


if __name__ == '__main__':
    main()
