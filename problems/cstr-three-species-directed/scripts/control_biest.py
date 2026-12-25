#!/usr/bin/env python3
"""Control de la búsqueda de biestables: escribe las 162 redes biestables mínimas de dos especies (trabajo anterior) con los
índices de tres especies. Uso: control_biest.py salida.txt ; después src/biest.cpp sobre ese archivo debe encontrar las 162."""
import json,re,sys
from base import *
def cx(t):
    v=[0,0,0]
    for w in t.strip().split("+"):
        m=re.fullmatch(r"(\d*)([ABC])",w.strip())
        if m: v["ABC".index(m[2])]+=int(m[1] or 1)
    return tuple(v)
M=json.load(open("../cstr-bistability-two-species/catalog/minimal.json"))
N=[[IDX[tuple(cx(x) for x in r.split("->"))] for r in m["network"].split(";")] for m in M]
open(sys.argv[1],"w").write("".join(" ".join(map(str,sorted(n)))+"\n" for n in N))
AT=[a["r"] for a in json.load(open("catalog/atomos.json"))]; T={canon(n) for n in N}
print("redes",len(N),"| átomos que están en la lista de biestables de dos especies:",sum(canon(a) in T for a in AT))
