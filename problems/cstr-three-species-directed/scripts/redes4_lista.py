#!/usr/bin/env python3
"""Redes de cuatro reacciones que hay que examinar, salvo permutación: multiestacionarias (contienen un átomo), que no son átomos de cuatro, sin subred
biestable de dos o tres reacciones, y con dos o más reactivos distintos de dos moléculas. Escribe catalog/redes4.txt (id y cuatro números de reacción).
Uso: python3 scripts/redes4_lista.py"""
import json,itertools
from collections import Counter
from base import *
from cuenta import balance
AT=json.load(open("catalog/atomos.json")); B={b["id"] for b in json.load(open("catalog/biestables.json"))}; R3={x["id"]:x["r"] for x in json.load(open("catalog/redes3.json"))}
b=set().union(*[orbit(a["r"]) for a in AT if a["id"] in B and len(a["r"])<=3]+[orbit(R3[x["id"]]) for x in json.load(open("catalog/biestables3.json"))])
at=set().union(*[orbit(a["r"]) for a in AT if len(a["r"])<=4]); a23=[x for x in at if len(x)<4]; a4={x for x in at if len(x)==4}
bi=[sum(x)==2 for x,_ in RX]
def subs(n): return (frozenset(s) for k in (2,3) for s in itertools.combinations(n,k))
c=Counter(); o=[]; a23=set(a23)
for n in itertools.combinations(range(84),4):
    if any(tuple(sorted(q[i] for i in n))<n for q in PR): continue
    c["redes"]+=1; f=frozenset(n)
    if f in a4: c["átomos de cuatro"]+=1; continue
    S=list(subs(n))
    if not any(s in a23 for s in S): c["sin átomo"]+=1; continue
    if any(s in b for s in S): c["con subred biestable"]+=1; continue
    if len({RX[r][0] for r in n if bi[r]})<=1: c["un solo reactivo de dos moléculas"]+=1; continue
    ina=[j for j in range(3) if not any(D[r][j] or RX[r][0][j] for r in n)]; sin=[j for j in range(3) if not any(D[r][j] for r in n)]
    c["por examinar"]+=1; c[" una especie no aparece"]+=bool(ina); c[" una especie aparece y no cambia"]+=bool(sin) and not ina; o.append(n)
open("catalog/redes4.txt","w").write("".join(f"{i+1} {' '.join(map(str,n))}\n" for i,n in enumerate(o)))
balance("redes4_lista (redes de 4 reacciones salvo permutación -> redes por examinar)",c["redes"],len(o),{k:v for k,v in c.items() if k!="redes" and k!="por examinar" and k[0]!=" "})
print("de las que salen:",{k.strip():v for k,v in c.items() if k[0]==" "})
