#!/usr/bin/env python3
"""Control: las redes biestables mínimas de tres reacciones que usan solo dos especies deben ser las 44 del trabajo anterior
(../cstr-bistability-two-species/catalog/minimal.json), red por red. Uso: python3 scripts/control_dos_especies.py"""
import json
from base import *
from redes3_planas import inerte
def lee(t):
    c=[]
    for x in t.split("->"):
        x=x.strip(); v=[0,0,0]
        if x!="0":
            for y in x.split("+"): y=y.strip(); v["ABC".index(y[-1])]+=int(y[:-1] or 1)
        c.append(tuple(v))
    return RX.index(tuple(c)) if isinstance(RX,list) else next(i for i in range(84) if tuple(map(tuple,RX[i]))==tuple(c))
V={tuple(canon([lee(r) for r in x["network"].split(";")])) for x in json.load(open("../cstr-bistability-two-species/catalog/minimal.json")) if len(x["set"])==3}
L={x["id"]:x["r"] for x in json.load(open("catalog/redes3.json"))}; B={b["id"] for b in json.load(open("catalog/biestables.json"))}
M={tuple(canon(L[b["id"]])) for b in json.load(open("catalog/biestables3.json")) if inerte(L[b["id"]]) is not None}|{tuple(canon(a["r"])) for a in json.load(open("catalog/atomos.json")) if len(a["r"])==3 and a["id"] in B and inerte(a["r"]) is not None}
print("trabajo anterior:",len(V),"| aquí:",len(M),"| iguales:",V==M)
