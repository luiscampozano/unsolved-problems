#!/usr/bin/env python3
"""Regiones del espacio u = log(lambda) donde el orden de los 10 monomios queda fijo, salvo S3 y u -> -u.
Escribe catalog/regiones.json: representante, signos y rayos extremos enteros de cada cono."""
import itertools, json, random
from math import gcd
cx=[c for c in itertools.product(range(3),repeat=3) if sum(c)<=2]
planes=set()
for a,b in itertools.combinations(cx,2):
    d=[x-y for x,y in zip(a,b)]; g=gcd(gcd(d[0],d[1]),d[2]); d=[x//g for x in d]
    if next(x for x in d if x)<0: d=[-x for x in d]
    planes.add(tuple(d))
planes=sorted(planes)
sg=lambda u:tuple((lambda v:(v>0)-(v<0))(sum(p*q for p,q in zip(pl,u))) for pl in planes)
def cross(a,b):
    c=(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]); g=gcd(gcd(c[0],c[1]),c[2])
    return tuple(x//g for x in c) if g else None
rays=set()
for a,b in itertools.combinations(planes,2):
    c=cross(a,b)
    if c: rays|={c,tuple(-x for x in c)}
rays=sorted(rays); rs={r:sg(r) for r in rays}
random.seed(1); cells={}
for _ in range(400000):
    u=[random.gauss(0,1) for _ in range(3)]; s=sg(u); cells.setdefault(s,u)
def imgs(u):
    for p in itertools.permutations(range(3)):
        for e in (1,-1): yield tuple(e*u[i] for i in p)
seen=set(); out=[]
for s,u in cells.items():
    if s in seen: continue
    orb={sg(v):v for v in imgs(u)}
    # representante: más componentes positivas, y u ordenado de mayor a menor
    best=max(orb.values(),key=lambda v:(sum(x>0 for x in v),v[0]>v[1],v[1]>v[2],v[0]>v[2])); seen|=set(orb)
    b=sg(best); R=[r for r in rays if all(x==0 or x==y for x,y in zip(rs[r],b))]
    out.append({"signos":b,"rayos":R,"orbita":len(orb)})
out.sort(key=lambda o:(-sum(x>0 for x in [sum(r[i] for r in o["rayos"]) for i in range(3)]),o["signos"]))
json.dump({"planos":planes,"regiones":out},open("catalog/regiones.json","w"))
print("planos",len(planes),"regiones",len(cells),"salvo simetría",len(out),"rayos por región",sorted(len(o["rayos"]) for o in out))
for i,o in enumerate(out): print(i,o["rayos"],o["orbita"])
