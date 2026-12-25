#!/usr/bin/env python3
"""Coteja con los 11 átomos de dos reacciones reversibles de Joshi y Shiu (2013), figura 3, tal como están transcritos en el README del
primer trabajo (../cstr-multistationarity). Deben ser los átomos con la noción E que caben en dos pares reversibles."""
import json,re
from base import *
AT=json.load(open("catalog/atomos.json")); E={canon(e["r"] if isinstance(e,dict) else e) for e in json.load(open("catalog/atomos_E.json"))["atomos_E"]}
par={r:min(r,IDX.get((b,a),r)) for r,(a,b) in enumerate(RX)}
dos={canon(a["r"]) for a in AT if len({par[r] for r in a["r"]})<=2}
def cx(s):
    v=[0,0,0]
    for w in s.replace(" ","").split("+"):
        m=re.fullmatch(r"(\d*)([ABC])",w)
        if m: v["ABC".index(m[2])]+=int(m[1] or 1)
    return tuple(v)
t=next(l for l in open("../cstr-multistationarity/README.md") if "Cross-check with Joshi & Shiu" in l)
J={canon([IDX[tuple(cx(x) for x in r.split("→"))] for r in n.split(";")]) for n in re.findall(r"`([^`]*→[^`]*)`",t)}
print("átomos (R) en dos pares:",len(dos),"| con la noción E:",len(dos&E),"| de Joshi y Shiu:",len(J),"| iguales:",dos&E==J)
