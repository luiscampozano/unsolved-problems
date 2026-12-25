#!/usr/bin/env python3
"""Estratos: los 20 conos de catalog/regiones.json y todas sus caras (2 rayos) y aristas (1 rayo), sin repetir.
Un rayo (0,0,0) indica variable que no se usa. Escribe catalog/estratos.txt."""
import json,itertools
R=[[tuple(r) for r in o["rayos"]] for o in json.load(open("catalog/regiones.json"))["regiones"]]
for c in R:
    for r in c: assert r[0]>=r[1]>=r[2] and r[1]>=0,(c,r)   # todos en el mismo dominio fundamental
L=[c for c in R]
for n in (2,1):
    L+=sorted({t for c in R for t in itertools.combinations(sorted(c),n)},reverse=True)
L=[list(c)+[(0,0,0)]*(3-len(c)) for c in L]
open("catalog/estratos.txt","w").write("\n".join(" ".join(str(x) for r in c for x in r) for c in L)+"\n")
print("estratos",len(L),[sum(1 for c in L if sum(map(any,c))==n) for n in (3,2,1)])
