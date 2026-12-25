#!/usr/bin/env python3
"""Genera las tablas del paper desde el catálogo. Uso, desde la carpeta del problema: python3 scripts/tablas.py"""
import json
from base import *
AT=json.load(open("catalog/atomos.json")); B={b["id"] for b in json.load(open("catalog/biestables.json"))}
def red(ns): return ";\\ \\allowbreak ".join(f"{cname(RX[i][0])} \\to {cname(RX[i][1])}" for i in ns)
NB={int(i) for i in json.load(open("catalog/no_biestables.json"))}
marca=lambda a:"$^{*}$" if a["id"] in B else "$^{\\circ}$" if a["id"] in NB else ""
# tabla de los 22 átomos de dos reacciones
f=[f"{a['id']}{marca(a)} & ${red(a['r'])}$" for a in AT if len(a["r"])==2]; h=(len(f)+1)//2
open("paper/tab22.tex","w").write("\n".join(f[i]+" & "+(f[i+h] if i+h<len(f) else "&")+r"\\" for i in range(h))+"\n\\bottomrule\n")
# lista completa
s=""
for n in range(2,6):
    s+=f"\\bloque{{{n}}}{{{sum(len(a['r'])==n for a in AT)}}}\n"
    s+="".join(f"\\at{{{a['id']}{marca(a)}}}{{{red(a['r'])}}}\n" for a in AT if len(a["r"])==n)
open("paper/app_atoms.tex","w").write(s)
T={(n,k):sum(len(a["r"])==n and len({c for c in a["red"] if c in "ABC"})==k for a in AT) for n in range(2,6) for k in (2,3)}
print("átomos por tamaño y especies",T); print("no biestables por tamaño",[sum(len(a["r"])==n and a["id"] in NB for a in AT) for n in range(2,6)]); print("biestables por tamaño",[sum(len(a["r"])==n and a["id"] in B for a in AT) for n in range(2,6)])
