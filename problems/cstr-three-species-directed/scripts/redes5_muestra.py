#!/usr/bin/env python3
"""Muestra al azar de redes de cinco reacciones, para la pregunta: ¿hay redes biestables mínimas de cinco reacciones además de los átomos?
Se queda con las que: contienen un átomo; no son átomos; no contienen ninguna red biestable conocida de 2, 3 o 4 reacciones; tienen dos o más reactivos
distintos de dos moléculas; y en las que las tres especies cambian. Es una muestra: orienta, no demuestra.
Uso: python3 scripts/redes5_muestra.py lista cuantas semilla salida.txt         -> una red por línea (números de reacción)
     python3 scripts/redes5_muestra.py certifica salida.txt candidatos [...]    -> testigos con fracciones, en catalog/biestables5_muestra.txt"""
import sys,json,itertools,random
from collections import Counter
from base import *
from cuenta import balance
C=lambda f:json.load(open("catalog/"+f)); AT=C("atomos.json"); BI={b["id"] for b in C("biestables.json")}
def cuatro(): return [l.split() for l in open("catalog/redes4.txt")]
def malas():
    R3={x["id"]:x["r"] for x in C("redes3.json")}; R4={int(l[0]):tuple(map(int,l[1:])) for l in cuatro()}
    X=[a["r"] for a in AT if a["id"] in BI and len(a["r"])<=4]+[R3[x["id"]] for x in C("biestables3.json")]+[R4[int(l.split("|")[0])] for l in open("catalog/biestables4.txt")]
    return set().union(*[orbit(x) for x in X])
if __name__=="__main__":
    if sys.argv[1]=="lista":
        N,sem,sal=int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]; B=malas(); T=set().union(*[orbit(a["r"]) for a in AT]); g=random.Random(sem); c=Counter(); o=[]; vis=set()
        while len(o)<N:
            n=tuple(sorted(g.sample(range(84),5))); c["sorteadas"]+=1; f=frozenset(n)
            if f in vis: c["sorteada dos veces"]+=1; continue
            vis.add(f)
            if f in T: c["átomos"]+=1; continue
            S=[frozenset(s) for k in (2,3,4) for s in itertools.combinations(n,k)]
            if not any(s in T for s in S): c["sin átomo"]+=1; continue
            if any(s in B for s in S): c["con subred biestable"]+=1; continue
            if len({RX[r][0] for r in n if sum(RX[r][0])==2})<=1: c["un solo reactivo bimolecular"]+=1; continue
            if any(not any(D[r][e] for r in n) for e in range(3)): c["una especie no cambia"]+=1; continue
            o.append(n)
        open(sal,"w").write("".join(" ".join(map(str,n))+"\n" for n in o)); balance("redes5_muestra lista (redes sorteadas -> muestra por examinar)",c.pop("sorteadas"),len(o),c)
    else:
        import biestables4 as b4
        L=[tuple(map(int,l.split())) for l in open(sys.argv[2])]; o={}; can=set(); nl=0; c=Counter()
        for f in sys.argv[3:]:
            for l in open(f):
                t=l.split()
                nl+=1
                if not float(t[1])>0: c['el buscador no halló dos estados estables (puntaje <= 0)']+=1
                elif int(t[0]) in o: c['red que ya tenía testigo']+=1
                else:
                    can.add(int(t[0])); w=b4.cert(L[int(t[0])-1],[float(x) for x in t[2:]])
                    if w: o[int(t[0])]=w
                    else: c['candidato que no pasa la aritmética exacta']+=1
        balance('redes5_muestra certifica (líneas del buscador -> testigos exactos)',nl,len(o),c); balance('  redes de la muestra -> con testigo',len(L),len(o),{'candidato numérico sin testigo exacto':len(can-set(o)),'sin candidato (no decidida)':len(L)-len(can|set(o))})
        assert all(b4.ok(L[i-1],{c:[str(x) for x in v] for c,v in w.items()}) for i,w in o.items())
        open("catalog/biestables5_muestra.txt","w").writelines(" ".join(map(str,L[i-1]))+" | "+" | ".join(" ".join(map(str,o[i][a])) for a in "ykud")+"\n" for i in sorted(o))
        print("muestra:",len(L),"| candidatos:",len(can),"| con testigo exacto:",len(o),"| clases distintas:",len({canon(L[i-1]) for i in o}))
