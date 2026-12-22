"""Auditoría Claude: recalcula, con código propio, los pares incomparables de matriz_principal.
Definición propia (sin leer el generador): una variante es consistente si su C1 no es FD ni F!.
Dos variantes consistentes i, j son estrictamente incomparables si existe una prueba donde i pasa y
j falla (FD o F!), y otra donde j pasa e i falla. FA no cuenta como fallo ni como pase."""
import json, itertools, os, sys
BASE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'problems', 'philosophy-surprise-exam')
d = json.load(open(os.path.join(BASE, 'resultados', 'matriz_principal.json')))
M = d['matriz']; fam = {v['id']: v['familia'] for v in d['variantes']}
CS = ['C1','C2','C3','C4','C5','C6','C7','C8','C9','C10a','C10b']
P = lambda f, c: M[f][c]['veredicto'] == 'PASA'
F = lambda f, c: M[f][c]['veredicto'] in ('FALLO POR DISEÑO', 'FALLO DESCUBIERTO')
def consistente(f): return not F(f, 'C1')
def incomp(i, j, cs):
    return any(P(i,c) and F(j,c) for c in cs) and any(P(j,c) and F(i,c) for c in cs)
def analiza(filas, misma_familia=True):
    cons = [f for f in filas if consistente(f)]
    pares = [(i,j) for i,j in itertools.combinations(cons,2) if (misma_familia or fam[i]!=fam[j]) and incomp(i,j,CS)]
    loo = [p for p in pares if all(incomp(p[0],p[1],[c for c in CS if c!=x]) for x in CS)]
    fams = sorted({fam[f] for f in cons})
    fp = [(a,b) for a,b in itertools.combinations(fams,2) if any(incomp(i,j,CS) for i in cons for j in cons if fam[i]==a and fam[j]==b)]
    return cons, pares, loo, fams, fp
for nombre, filas in [('16 filas', list(M)), ('15 filas (sin F3-MIX)', [f for f in M if f!='F3-MIX'])]:
    for mf in (True, False):
        cons, pares, loo, fams, fp = analiza(filas, mf)
        print(f"{nombre} | incluye pares de la misma familia={mf}: consistentes={len(cons)}, pares={len(pares)}, LOO={len(loo)}, pares de familias={len(fp)}/{len(fams)*(len(fams)-1)//2}")
    print('   LOO:', loo)
