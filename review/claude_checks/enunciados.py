"""Auditoría Claude: extrae el enunciado Lean de cada teorema citado en matriz_principal, por casilla.
Uso: python3 enunciados.py [F!|FD|P|FA] > salida.md"""
import json, re, glob, sys, os
BASE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'problems', 'philosophy-surprise-exam')
src = {}
for f in glob.glob(os.path.join(BASE, 'lean', 'SurpriseExam', '*.lean')):
    t = open(f, encoding='utf-8').read()
    for m in re.finditer(r"^(?:private |protected )?theorem ([A-Za-z0-9_'.]+)(.*?):=", t, re.M | re.S):
        src[m.group(1)] = (os.path.basename(f), t[:m.start()].count('\n') + 1, ' '.join(m.group(2).split()))
ab = {'PASA': 'P', 'FALLO POR DISEÑO': 'FD', 'FALLO DESCUBIERTO': 'F!', 'FUERA DE ALCANCE': 'FA'}
m = json.load(open(os.path.join(BASE, 'resultados', 'matriz_principal.json')))['matriz']
filtro = sys.argv[1] if len(sys.argv) > 1 else None
for fila, r in m.items():
    for c, x in r.items():
        v = ab[x['veredicto']]
        if filtro and v != filtro: continue
        print(f"\n### {fila} / {c} — {v} {x.get('condicion','')}\nnota: {x.get('nota','')}\ncita: {x.get('cita_diseno','')}")
        for th in x['teoremas']:
            n = th.split('.')[-1]
            f, l, s = src.get(n, ('?', 0, 'NO ENCONTRADO'))
            print(f"- `{n}` ({f}:{l}): {s[:700]}")
