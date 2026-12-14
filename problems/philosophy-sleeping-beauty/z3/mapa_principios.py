"""F3: mapa de consistencia de los principios de la Bella Durmiente con Z3.

Cada principio de textos/principios.md es una restricción sobre números
reales (credibilidades). Z3 revisa los 2^12 = 4096 subconjuntos y reporta:
  - conjuntos inconsistentes mínimos (MUS): quitar cualquiera de sus principios
    los vuelve consistentes; son los "choques" del debate;
  - conjuntos consistentes máximos (MSS): no se les puede agregar ningún
    principio más; son las "posiciones" coherentes posibles.
Además comprueba consecuencias puntuales (H-A, H-A', H-C) y si una premisa
de Ackermans es redundante.

Analogía de planta: cada principio es una especificación del cliente; un MUS
es el grupo mínimo de especificaciones que no se pueden cumplir a la vez.

Variables (fracciones de credibilidad):
  Pm      P-(H), domingo
  D_*     P*(H1), P*(H2), P*(T1), P*(T2), mientras sueña (variante de Ackermans 2026)
  W_*     P(H1), P(T1), P(T2), al despertar (H2 descartado)
  Pp      P+(H), tras saber que es lunes
Salida: resultados/f3_mapa.json y resultados/f3_mus_mss.md
"""
import itertools, json, os, sys
from z3 import Real, Solver, And, Or, Not, Implies, sat, unsat, Q

AQUI = os.path.dirname(os.path.abspath(__file__))
SAL = os.path.join(AQUI, '..', 'resultados')
os.makedirs(SAL, exist_ok=True)

Pm = Real('Pm'); Pp = Real('Pp')
DH1, DH2, DT1, DT2 = Real('DH1'), Real('DH2'), Real('DT1'), Real('DT2')
WH1, WT1, WT2 = Real('WH1'), Real('WT1'), Real('WT2')
mitad = Q(1, 2)

# Axiomas de probabilidad: siempre presentes (no están en discusión).
AXIOMAS = And(
    Pm >= 0, Pm <= 1, Pp >= 0, Pp <= 1,
    DH1 >= 0, DH2 >= 0, DT1 >= 0, DT2 >= 0, DH1 + DH2 + DT1 + DT2 == 1,
    WH1 >= 0, WT1 >= 0, WT2 >= 0, WH1 + WT1 + WT2 == 1,
)

# Código -> (restricción, fuente). Formas idénticas a textos/principios.md.
PRINCIPIOS = {
    'AZAR':        (Pm == mitad, 'Lewis 2001 p.173 (5)'),
    'NADA-NUEVO':  (WH1 == Pm, 'Lewis 2001 p.174 L1; p.173 (6). P(H)=P(H1) al despertar'),
    'NADA-SUEÑO':  (DH1 + DH2 == Pm, 'Ackermans 2026 §2.1 (L1 aplicado al sueño)'),
    'MITAD':       (WH1 == mitad, 'Lewis 2001 p.174 L2'),
    'IND':         (WT1 == WT2, 'Elga 2000 p.144; Lewis 2001 p.173 (1)'),
    'SUEÑO-IND':   (And(DH1 == DH2, DT1 == DT2), 'Ackermans 2026 §3.1, 2ª ruta (indiferencia restringida, Elga 2004)'),
    'SUEÑO-INDEP': (DH1 == (DH1 + DH2) * (DH1 + DT1), 'Ackermans 2026 §3.2'),
    'SUEÑO-H2>0':  (DH2 > 0, 'Ackermans 2026 §2.2'),
    'T2>0':        (WT2 > 0, 'Halpern 2004 §1, p.3'),
    'COND-L':      (And(WH1 + WT1 > 0, Pp * (WH1 + WT1) == WH1), 'Lewis 2001 p.173 (2)'),
    'E1':          (Pp == mitad, 'Elga 2000 p.145; Lewis 2001 p.173 E1'),
    'COND-D':      (And(DH2 < 1, WH1 * (1 - DH2) == DH1, WT1 * (1 - DH2) == DT1,
                        WT2 * (1 - DH2) == DT2), 'Ackermans 2026 §2.3 ec. (1)'),
}
NOMBRES = list(PRINCIPIOS)


def estado(conj, extra=None):
    s = Solver()
    s.set('timeout', 20000)
    s.add(AXIOMAS)
    for n in conj:
        s.add(PRINCIPIOS[n][0])
    if extra is not None:
        s.add(extra)
    r = s.check()
    return 'sat' if r == sat else ('unsat' if r == unsat else 'unknown')


def implica(premisas, conclusion):
    """True si premisas + axiomas ⊢ conclusión (la negación es insatisfacible)."""
    return estado(premisas, Not(conclusion)) == 'unsat'


def main():
    res = {}
    for k in range(len(NOMBRES) + 1):
        for c in itertools.combinations(NOMBRES, k):
            res[frozenset(c)] = estado(c)
    desconocidos = [sorted(c) for c, r in res.items() if r == 'unknown']
    if desconocidos:
        print('ATENCIÓN: Z3 no decidió', len(desconocidos), 'conjuntos'); sys.exit(1)
    unsat_ = [c for c, r in res.items() if r == 'unsat']
    mus = [c for c in unsat_ if all(res[c - {x}] == 'sat' for x in c)]
    sat_ = [c for c, r in res.items() if r == 'sat']
    mss = [c for c in sat_ if all(res[c | {x}] == 'unsat' for x in NOMBRES if x not in c)]

    WH = WH1  # P(H) al despertar = P(H1)
    chequeos = {
        # H-A: el núcleo tercerista
        'H-A  {IND,COND-L,E1} ⊢ P(H)=1/3': implica(['IND', 'COND-L', 'E1'], WH == Q(1, 3)),
        'H-A  {IND,COND-L,E1,MITAD} inconsistente': res[frozenset(['IND', 'COND-L', 'E1', 'MITAD'])] == 'unsat',
        "H-A' {COND-L,E1,MITAD,T2>0} inconsistente": res[frozenset(['COND-L', 'E1', 'MITAD', 'T2>0'])] == 'unsat',
        "H-A' {COND-L,E1} ⊢ P(H1)=P(T1)": implica(['COND-L', 'E1'], WH1 == WT1),
        # H-B: modelos de cada posición
        'H-B  tercerista {AZAR,IND,COND-L,E1,T2>0} consistente': res[frozenset(['AZAR', 'IND', 'COND-L', 'E1', 'T2>0'])] == 'sat',
        'H-B  lewisiano {AZAR,NADA-NUEVO,MITAD,IND,COND-L,T2>0} consistente': res[frozenset(['AZAR', 'NADA-NUEVO', 'MITAD', 'IND', 'COND-L', 'T2>0'])] == 'sat',
        'H-B  lewisiano ⊢ P+(H)=2/3': implica(['AZAR', 'NADA-NUEVO', 'MITAD', 'IND', 'COND-L', 'T2>0'], Pp == Q(2, 3)),
        'H-B  doble mitadista {AZAR,NADA-NUEVO,MITAD,IND,E1,T2>0} consistente': res[frozenset(['AZAR', 'NADA-NUEVO', 'MITAD', 'IND', 'E1', 'T2>0'])] == 'sat',
        # H-C: Ackermans
        'H-C  {AZAR,NADA-SUEÑO,SUEÑO-H2>0,COND-D} ⊢ P(H)<1/2': implica(['AZAR', 'NADA-SUEÑO', 'SUEÑO-H2>0', 'COND-D'], WH < mitad),
        'H-C  {AZAR,NADA-SUEÑO,SUEÑO-H2>0,COND-D,MITAD} inconsistente': res[frozenset(['AZAR', 'NADA-SUEÑO', 'SUEÑO-H2>0', 'COND-D', 'MITAD'])] == 'unsat',
        'H-C  §3 completo ⊢ P(H)=1/3': implica(['AZAR', 'NADA-SUEÑO', 'SUEÑO-H2>0', 'COND-D', 'SUEÑO-IND', 'SUEÑO-INDEP'], WH == Q(1, 3)),
    }
    exploratorios = {
        # No pre-registrados: se agregaron tras ver F3 (desviación declarada en el diario, §9 y §10)
        # Auditoría de Gemini Hydrogen (F5): Ackermans §3.1 da dos rutas a P*(M)=1/2.
        'Ruta simetría simple: {AZAR,NADA-SUEÑO,COND-D} + P*(M)=1/2 NO basta para P(H)=1/3':
            estado(['AZAR', 'NADA-SUEÑO', 'COND-D'], And(DH1 + DT1 == mitad, WH1 != Q(1, 3))) == 'sat',
        'Ruta simetría simple + SUEÑO-INDEP ⊢ P(H)=1/3 (ahí §3.2 sí hace falta)':
            estado(['AZAR', 'NADA-SUEÑO', 'COND-D', 'SUEÑO-INDEP'], And(DH1 + DT1 == mitad, WH1 != Q(1, 3))) == 'unsat',
        'H-C  SIN SUEÑO-INDEP: {AZAR,NADA-SUEÑO,SUEÑO-IND,COND-D} ⊢ P(H)=1/3': implica(['AZAR', 'NADA-SUEÑO', 'SUEÑO-IND', 'COND-D'], WH == Q(1, 3)),
        'H-C  SIN NADA-SUEÑO: {SUEÑO-IND,SUEÑO-INDEP,COND-D} ⊢ P(H)=1/3': implica(['SUEÑO-IND', 'SUEÑO-INDEP', 'COND-D'], WH == Q(1, 3)),
        # Salida lewisiana en la variante del sueño
        'Escape lewisiano: {AZAR,NADA-SUEÑO,COND-D,MITAD,IND,COND-L,T2>0} (sin SUEÑO-H2>0 ni SUEÑO-IND) consistente':
            res[frozenset(['AZAR', 'NADA-SUEÑO', 'COND-D', 'MITAD', 'IND', 'COND-L', 'T2>0'])] == 'sat',
        'Escape lewisiano ⊢ P*(H2)=0': implica(['AZAR', 'NADA-SUEÑO', 'COND-D', 'MITAD'], DH2 == 0),
        '{SUEÑO-IND,NADA-SUEÑO,AZAR} ⊢ P*(H2)=1/4 (>0)': implica(['SUEÑO-IND', 'NADA-SUEÑO', 'AZAR'], DH2 == Q(1, 4)),
    }

    lewis = {'NADA-NUEVO', 'MITAD', 'COND-L', 'IND'}
    salidas = [sorted(set(NOMBRES) - c, key=NOMBRES.index) for c in mss if lewis <= c]
    exploratorios['P5  salidas del lewisiano: exactamente 3, todas rechazan E1'] = (
        len(salidas) == 3 and all('E1' in s for s in salidas))
    exploratorios['P5  tercerista completo (rechaza solo NADA-NUEVO y MITAD) es una MSS'] = (
        frozenset(set(NOMBRES) - {'NADA-NUEVO', 'MITAD'}) in mss)

    def ordenar(lista):
        return sorted((sorted(c, key=NOMBRES.index) for c in lista), key=lambda c: (len(c), c))

    salida = {
        'principios': {n: PRINCIPIOS[n][1] for n in NOMBRES},
        'subconjuntos_revisados': len(res),
        'inconsistentes': len(unsat_), 'consistentes': len(sat_),
        'MUS': ordenar(mus), 'MSS': ordenar(mss),
        'chequeos': chequeos,
        'exploratorios': exploratorios,
        'salidas_lewisianas_rechazan': sorted(salidas),
    }
    with open(os.path.join(SAL, 'f3_mapa.json'), 'w', encoding='utf-8') as f:
        json.dump(salida, f, ensure_ascii=False, indent=1)

    lineas = ['# F3: mapa de consistencia (generado por z3/mapa_principios.py)', '',
              f'Subconjuntos revisados: {len(res)} · consistentes: {len(sat_)} · inconsistentes: {len(unsat_)}', '',
              f'## Choques mínimos (MUS): {len(mus)}', '']
    lineas += [f'{i+1}. {{{", ".join(c)}}}' for i, c in enumerate(ordenar(mus))]
    lineas += ['', f'## Posiciones coherentes máximas (MSS): {len(mss)}', '']
    for i, c in enumerate(ordenar(mss)):
        fuera = [n for n in NOMBRES if n not in c]
        lineas.append(f'{i+1}. rechaza {{{", ".join(fuera)}}}')
    lineas += ['', '## Chequeos del pre-registro', '']
    lineas += [f'- {"SÍ" if v else "NO"}: {k}' for k, v in chequeos.items()]
    lineas += ['', '## Chequeos exploratorios (agregados después de ver F3; no pre-registrados)', '']
    lineas += [f'- {"SÍ" if v else "NO"}: {k}' for k, v in exploratorios.items()]
    with open(os.path.join(SAL, 'f3_mus_mss.md'), 'w', encoding='utf-8') as f:
        f.write('\n'.join(lineas) + '\n')
    print('\n'.join(lineas))


if __name__ == '__main__':
    main()
