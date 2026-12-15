"""Consolida los fragmentos de las familias A y B, genera el resumen y un archivo Lean que
comprueba EXACTAMENTE (norm_num) el Dutch book mínimo hallado contra cada agente que cae.
Salidas: resultados/r1_resumen.json, resultados/r1_resumen.md, lean/SleepingBeauty/Libros.lean
"""
import glob, importlib.util, json, os
from fractions import Fraction as F
AQUI = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('motor', os.path.join(AQUI, 'motor.py'))
M = importlib.util.module_from_spec(spec); spec.loader.exec_module(M)
RES = os.path.join(AQUI, '..', 'resultados')

def cargar(fam):
    fr = sorted(glob.glob(os.path.join(RES, 'variantes', f'{fam}_frag_*.json')))
    if not fr:
        return None
    tot = {'familia': fam, 'fragmentos': len(fr), 'variantes': 0, 'simetricas': 0, 'agentes': {}}
    for f in fr:
        d = json.load(open(f))
        tot['variantes'] += d['variantes']; tot['simetricas'] += d.get('simetricas', 0)
        for a, r in d['agentes'].items():
            t = tot['agentes'].setdefault(a, {'caidas': 0, 'ejemplo': None})
            t['caidas'] += r['caidas']
            e = r['ejemplo']
            if e and (t['ejemplo'] is None or (e['tamano'], json.dumps(e['variante'])) < (t['ejemplo']['tamano'], json.dumps(t['ejemplo']['variante']))):
                t['ejemplo'] = e
    return tot

def variante_de(e):
    return [(F(ch), tuple(tuple(d) for d in desp)) for ch, desp in e['variante']]

def lean_frac(q):
    q = F(q)
    return f'({q.numerator}/{q.denominator} : ℚ)' if q.denominator != 1 else f'({q.numerator} : ℚ)'

def lean_libro(nombre, e):
    regla, dec = nombre.split('+', 1)
    v = variante_de(e)
    n, N = M.celdas_de(v)
    nn = dict(n); nn['S'] = [1] * len(v)
    X = {('S' if k == 'S' else tuple(k.split('·'))): [F(z) for z in zs] for k, zs in e['libro'].items()}
    sigma = M.simetria(v)
    W = range(len(v))
    conds = []
    for c, xs in X.items():
        cred = M.credibilidad(regla, v, c, n, N)
        if dec == 'CDT' or c == 'S':
            terms = [f'{lean_frac(cred[w])} * {lean_frac(xs[w])}' for w in W]
        elif dec == 'EDT-celda' or sigma is None:
            terms = [f'{lean_frac(cred[w] * nn[c][w])} * {lean_frac(xs[w])}' for w in W]
        else:
            orb = [c] if M.swap_celda(c) == c or M.swap_celda(c) not in nn else [c, M.swap_celda(c)]
            terms = [f'{lean_frac(cred[w] * nn[cc][w])} * {lean_frac(X[cc][w])}' for w in W for cc in orb]
        conds.append('0 ≤ ' + ' + '.join(terms))
    for w in W:
        conds.append(' + '.join(f'{lean_frac(nn[c][w])} * {lean_frac(X[c][w])}' for c in X) + ' ≤ -1')
    ident = nombre.replace('+', '_').replace('-', '_')
    desc = '; '.join(f'mundo {i}: chance {ch}, despertares {list(map(list, d))}' for i, (ch, d) in enumerate(v))
    return f'/-- Dutch book contra {nombre}. Variante: {desc}. -/\ntheorem libro_{ident} :\n    ' + ' ∧\n    '.join(conds) + ' := by\n  norm_num\n'

out, md = {}, ['# Ronda 2, línea 1: Dutch books en todas las variantes (generado por variantes/resumir.py)', '']
lean = ['import Mathlib', '', '/-! Dutch books mínimos hallados por el motor (Z3) y comprobados de forma exacta por Lean.',
        'Cada teorema dice: cada apuesta tiene valor ≥ 0 para el agente, y la suma pierde ≥ 1 en todos los mundos. -/', '',
        'namespace SleepingBeauty.Libros', '']
for fam in ('A', 'B'):
    t = cargar(fam)
    if t is None:
        continue
    out[fam] = t
    md += [f'## Familia {fam}: {t["variantes"]} variantes únicas ({t["simetricas"]} con simetría a↔b), {t["fragmentos"]} fragmentos', '',
           '| Agente | Variantes donde cae | Ejemplo mínimo (despertares) |', '|---|---:|---|']
    for a in [f'{r}+{d}' for r, d in M.AGENTES]:
        r = t['agentes'][a]
        md.append(f'| {a} | {r["caidas"]} | {r["ejemplo"]["tamano"] if r["ejemplo"] else "— (nunca cae)"} |')
    md.append('')
    if fam == 'A':
        for a in [f'{r}+{d}' for r, d in M.AGENTES]:
            e = t['agentes'][a]['ejemplo']
            if e:
                assert M.verificar_libro(variante_de(e), tuple(a.split('+', 1)), e['libro'])
                lean.append(lean_libro(a, e))
lean.append('end SleepingBeauty.Libros')
json.dump(out, open(os.path.join(RES, 'r1_resumen.json'), 'w'), indent=1, ensure_ascii=False)
open(os.path.join(RES, 'r1_resumen.md'), 'w').write('\n'.join(md) + '\n')
open(os.path.join(AQUI, '..', 'lean', 'SleepingBeauty', 'Libros.lean'), 'w').write('\n'.join(lean) + '\n')
print('\n'.join(md))
