#!/usr/bin/env python3
"""Biestabilidad de todas las redes de tres reacciones (calculado con aritmética exacta; no está en Lean).
Una red biestable contiene un átomo. Con tres reacciones quedan: las que contienen un átomo biestable de dos (son biestables, por herencia), las que son
átomos (ya decididas) y las que contienen solo átomos no biestables de dos. De estas últimas, las de un solo reactivo bimolecular no son biestables
(teorema de Lean) y las otras están en catalog/redes3.json: aquí se certifican las biestables con fracciones, y catalog/conos3.jsonl tiene el certificado
de que las demás no lo son (scripts/verifica_conos.py 4 catalog/conos3.jsonl catalog/redes3.json), menos 31 que tienen una prueba común
(scripts/redes3_cubica.py) y 75 en las que una especie no participa, que se deciden en scripts/redes3_planas.py.
Uso: biestables3.py lista                -> rehace catalog/redes3.json
     biestables3.py salida1 ...          -> certifica candidatos de busca_cono.py y los agrega a catalog/biestables3.json
     biestables3.py comprueba            -> rehace todo salvo los conos (0 a 1 minuto) y da el recuento"""
import sys,json,os
from fractions import Fraction as F
from biestables import cert,hurwitz,m
from base import *
AT=json.load(open("catalog/atomos.json")); B={b["id"] for b in json.load(open("catalog/biestables.json"))}
reac=lambda n:len({RX[r][0] for r in n if sum(RX[r][0])==2})
def lista():
    dos=[a for a in AT if len(a["r"])==2]; b2=set().union(*[orbit(a["r"]) for a in dos if a["id"] in B]); at={canon(a["r"]) for a in AT}
    p={canon(tuple(a["r"])+(x,)) for a in dos if a["id"] not in B for x in range(84) if x not in a["r"]}
    p=sorted(n for n in p if not any(b<=set(n) for b in b2)); assert not at&set(p)
    return len(p),[{"id":i+1,"red":"; ".join(rname(r) for r in n),"r":list(n)} for i,n in enumerate(n for n in p if reac(n)>1)]
def ok(N,w):
    y,k,u,d=[[F(x) for x in w[a]] for a in "ykud"]
    return min(y+k+u+d)>0 and y!=[1]*3 and all(u[i]-d[i]*z[i]+sum(kk*D[r][i]*m(z,RX[r][0]) for kk,r in zip(k,N))==0 for z in ([F(1)]*3,y) for i in range(3)) and hurwitz(N,k,d,[F(1)]*3) and hurwitz(N,k,d,y)
if __name__=="__main__":
    tot,L=lista(); fr="catalog/redes3.json"; fb="catalog/biestables3.json"
    if sys.argv[1]=="lista": json.dump(L,open(fr,"w"),ensure_ascii=False,indent=0); print(tot,"redes,",len(L),"con dos o más reactivos bimoleculares"); sys.exit()
    assert json.load(open(fr))==L; T={b["id"]:b for b in json.load(open(fb))} if os.path.exists(fb) else {}
    if sys.argv[1]!="comprueba":
        for f in sys.argv[1:]:
            for l in open(f):
                t=l.split()
                if not t or t[0]=="#" or int(t[0]) in T or float(t[1])<=0: continue
                w=cert(L[int(t[0])-1]["r"],[float(x) for x in t[2:]])
                if w: T[int(t[0])]={"id":int(t[0]),"red":L[int(t[0])-1]["red"],**{a:[str(x) for x in v] for a,v in w.items()}}
        json.dump([T[i] for i in sorted(T)],open(fb,"w"),ensure_ascii=False,indent=0)
    assert all(ok(L[i-1]["r"],w) for i,w in T.items())
    C={json.loads(l)[0] for l in open("catalog/conos3.jsonl")} if os.path.exists("catalog/conos3.jsonl") else set(); assert not C&set(T)
    from redes3_cubica import prueba
    from redes3_planas import inerte,decide
    P={x["id"]:decide(x["r"],x["id"] in T) for x in L if inerte(x["r"]) is not None}; assert {str(i):p for i,p in P.items()}==json.load(open("catalog/planas3.json")) and not C&set(P)
    pn={i for i in P if P[i] in ("plana","cubica")}
    Q={x["id"] for x in L if x["id"] not in C and x["id"] not in T and x["id"] not in P and prueba(x["r"])}; assert sorted(Q)==json.load(open("catalog/cubica3.json"))
    a3=[a for a in AT if len(a["r"])==3]; b3=sum(a["id"] in B for a in a3)
    print(f"redes de tres reacciones con solo átomos no biestables de dos: {tot}; un reactivo: {tot-len(L)}; biestables: {len(T)}; con certificado de conos: {len(C)}; con la prueba de la cúbica: {len(Q)}; de dos especies, no biestables: {len(pn)}; sin decidir: {len(L)-len(T)-len(C)-len(Q)-len(pn)}")
    print(f"biestables mínimas de tres reacciones: {b3} átomos + {len(T)} = {b3+len(T)}")
