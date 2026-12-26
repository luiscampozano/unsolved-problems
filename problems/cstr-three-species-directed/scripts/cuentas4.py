#!/usr/bin/env python3
"""Cuenta global de las redes de cuatro reacciones: cada una de las de catalog/redes4.txt debe estar en exactamente un grupo. Escribe catalog/no_decididas4.txt con las que no
están en ninguno. Los grupos se leen de los archivos publicados; que cada testigo o certificado sea correcto lo comprueban biestables4.py, verifica_conos4.py, polinomio4.py y verifica_medio.py.
Uso: python3 scripts/cuentas4.py            junta F1 F2 ... -> además arma catalog/conos4.jsonl.gz con esos archivos de certificados"""
import sys,json,gzip
from collections import Counter
from base import *
from cuenta import balance
from redes4_planas import plana
L={int(l.split()[0]):tuple(map(int,l.split()[1:])) for l in open("catalog/redes4.txt")}; FC="catalog/conos4.jsonl.gz"
if sys.argv[1:2]==["junta"]:
    o={}; nl=0; q=Counter()
    for f in sys.argv[2:]:
        for l in open(f):
            nl+=1; i=json.loads(l)[0]
            if i in o: q["certificado repetido de la misma red (se queda el primero)"]+=1
            else: o[i]=l
    with gzip.GzipFile(FC,"wb",mtime=0) as g: g.write("".join(o[i] for i in sorted(o)).encode())
    balance("cuentas4 junta (líneas -> certificados distintos)",nl,len(o),q)
B={int(l.split("|")[0]) for l in open("catalog/biestables4.txt")}; C=[json.loads(l)[0] for l in gzip.open(FC,"rt")]; assert len(C)==len(set(C)); C=set(C); P={int(i) for i in json.load(open("catalog/polinomio4.json"))}; PL={i:plana(n) for i,n in L.items()}
M={json.loads(l)[0] for l in gzip.open("catalog/medio4.jsonl.gz","rt")}   # criterio del punto medio; que cada red esté completa lo exige verifica_medio.py
F={i for i,p in PL.items() if p is False}; assert not M&(B|C|P|F) and M<=set(L); assert {i for i,p in PL.items() if p}<=B and not B&(C|P|F) and not F&(C|P) and (B|C|P|F)<=set(L)
N=sorted(set(L)-B-C-P-F-M); open("catalog/no_decididas4.txt","w").write("".join(f"{i} {' '.join(map(str,L[i]))}\n" for i in N))
balance("redes de cuatro reacciones por examinar -> biestables mínimas",len(L),len(B),{"no biestable: certificado por conos":len(C),"no biestable: solo por el polinomio (además de los conos)":len(P-C),"no biestable: dos especies, catálogo en Lean":len(F),"no biestable: criterio del punto medio":len(M),"NO DECIDIDA (catalog/no_decididas4.txt)":len(N)})
print("con los dos métodos, conos y polinomio:",len(P&C)); bi={b["id"] for b in json.load(open("catalog/biestables.json"))}; a=sum(len(x["r"])==4 and x["id"] in bi for x in json.load(open("catalog/atomos.json")))
print(f"biestables mínimas de cuatro reacciones con testigo exacto: {a} átomos + {len(B)} = {a+len(B)}"+("" +" (total exacto)" if not N else f"; el total exacto está entre {a+len(B)} y {a+len(B)+len(N)}"))
