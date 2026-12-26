#!/usr/bin/env python3
"""Apéndices del paper de biestabilidad, sacados de los datos de Lean y de los catálogos (no a mano): paper-biestabilidad/app_min.tex (las 10, 78 y 173 redes mínimas de dos y tres
reacciones, lean/CSTR3/Tab3.lean), app_medio.tex (las 67 excluidas por el punto medio) y tab_medio.tex (las 67 por reactivos). Uso: python3 scripts/paper_biestabilidad.py"""
import ast,re,sys
from collections import Counter
sys.path.insert(0,'scripts')
from base import RX
from cuenta import balance
N='ABC'; cx=lambda c:'+'.join((str(k) if k>1 else '')+N[i] for i,k in enumerate(c) if k) or '0'
red=lambda n:r";\ \allowbreak ".join(cx(RX[r][0])+r" \to "+cx(RX[r][1]) for r in n)
s=open('lean/CSTR3/Tab3.lean').read(); G=[ast.literal_eval('['+re.search(r'def '+n+r' : List \(List ℕ\) := \[(.*?)\]\s*\n\n',s,re.S).group(1)+']') for n in ('min2','min3a','min3b')]
assert [len(g) for g in G]==[10,78,173]
o=[]; j=0
for t,g in zip(('dos','atomos','nuevas'),G):
    o.append(r"\grupo%s"%t)
    for n in g: j+=1; o.append(r"\at{%d}{%s}"%(j,red(n)))
open('paper-biestabilidad/app_min.tex','w').write("\n".join(o)+"\n")
L={int(l.split()[0]):list(map(int,l.split()[1:])) for l in open('catalog/redes4.txt')}; M=[int(l.split()[0]) for l in open('catalog/redes_medio4.txt') if l.strip()[:1].isdigit()]; assert len(M)==67
open('paper-biestabilidad/app_medio.tex','w').write("\n".join(r"\at{%d}{%s}"%(i,red(L[i])) for i in M)+"\n")
C=Counter(tuple(sorted((cx(RX[r][0]) for r in L[i]),key=lambda x:(len(x),x))) for i in M); assert sum(C.values())==67
open('paper-biestabilidad/tab_medio.tex','w').write("\n".join("$%s$ & %d\\\\"%(",\\ ".join(k),v) for k,v in C.most_common())+"\n\\bottomrule\n")
u=lambda n:sum(any(RX[r][q][i] for r in n for q in (0,1)) for i in range(3)); W=[L[int(l.split('|')[0])] for l in open('catalog/biestables4.txt')]
balance("paper_biestabilidad, app_min (redes de Tab3.lean -> entradas del apéndice)",sum(map(len,G)),j,{}); balance("paper_biestabilidad, app_medio (redes por examinar -> entradas del apéndice)",len(L),len(M),{"no son del punto medio":len(set(L)-set(M))})
print("mínimas por número de especies que usan: dos reacciones",Counter(map(u,G[0])),"| tres",Counter(map(u,G[1]+G[2])),"| cuatro, sin los 154 átomos",Counter(map(u,W)))
