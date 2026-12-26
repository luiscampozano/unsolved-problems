#!/usr/bin/env python3
"""Pone las cifras finales en RESULTADOS-BIESTABILIDAD.md (y las marcas de reproducir.sh) desde los archivos, para no copiarlas a mano.
Uso: PYTHONPATH=scripts python3 scripts/resultados4.py plantilla.md"""
import sys,json,gzip,subprocess
s=open(sys.argv[1]).read(); B=sum(1 for _ in open("catalog/biestables4.txt")); C=sum(1 for _ in gzip.open("catalog/conos4.jsonl.gz")); P=len(json.load(open("catalog/polinomio4.json"))); N=sum(1 for _ in open("catalog/no_decididas4.txt")); assert B+C+P+N+1220==26724
f=lambda n:f"{n:,}".replace(",","\u00a0"); T=B+154
tot=f"son exactamente **{f(T)}**" if N==0 else f"son al menos **{f(T)}** y a lo sumo {f(T+N)}"
for a,b in {"@B@":f(B),"@C@":f(C),"@P@":f(P),"@N@":f(N),"@T@":f(T),"@TOTAL@":tot}.items(): s=s.replace(a,b)
open("RESULTADOS-BIESTABILIDAD.md","w").write(s); r=open("reproducir.sh").read().replace("@B@",str(B)).replace("@T@",f"= {T}"); open("reproducir.sh","w").write(r); print(tot)
