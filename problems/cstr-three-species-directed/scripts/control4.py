#!/usr/bin/env python3
"""Controles del método de cuatro reacciones (parte 2b), a ciegas: aplica el mismo buscador (src/biest4.cpp) y la misma certificación exacta a
 (a) las redes de tres reacciones con dos o más reactivos bimoleculares y solo átomos no biestables de dos: debe hallar 173 (con los 78 átomos, 251);
 (b) los 515 átomos de cuatro reacciones: debe hallar 154, los mismos que catalog/biestables.json;
 y los certificados con pesos a las que quedan: deben salir para las 305 y 361 restantes que tienen las tres especies activas.
Uso: python3 scripts/control4.py ruta_del_ejecutable_biest4 carpeta_temporal"""
import sys,json,subprocess,os
from collections import Counter
from base import *
import biestables4 as b4
from biestables3 import ok
from redes4_planas import plana,autonoma,reduce_,fija
from cuenta import balance
exe,tmp=sys.argv[1:3]
A=json.load(open("catalog/atomos.json")); BA={b["id"] for b in json.load(open("catalog/biestables.json"))}; B3={b["id"] for b in json.load(open("catalog/biestables3.json"))}
casos={"tres":([(x["id"],tuple(x["r"])) for x in json.load(open("catalog/redes3.json"))],B3),"atomos":([(a["id"],tuple(a["r"])) for a in A if len(a["r"])==4],BA)}
for nom,(L,B) in casos.items():
    f=f"{tmp}/{nom}.txt"; open(f,"w").write("".join(" ".join(map(str,n))+"\n" for _,n in L)); h={}
    for sd,sem in (("1",21),("2",22),("3",23)):
        ya=f"{tmp}/{nom}.ya"; open(ya,"w").write("\n".join(map(str,h)))
        ps=[subprocess.Popen([exe,f,"20","300",str(sem),str(p),"2"],env={**os.environ,"SD":sd,"SALTA":ya},stdout=subprocess.PIPE,text=True) for p in range(2)]
        for p in ps:
            for l in p.communicate()[0].splitlines():
                t=l.split()
                if float(t[1])>1e-9:
                    w=b4.cert(L[int(t[0])-1][1],[float(x) for x in t[2:]])
                    if w and ok(L[int(t[0])-1][1],w): h[int(t[0])]=w
    H={L[i-1][0] for i in h}; E={i for i,_ in L if i in B}
    print(nom,"| redes:",len(L),"| biestables halladas:",len(H),"| esperadas:",len(E),"| iguales:",H==E,"| esperadas y NO halladas:",sorted(E-H),"| halladas y no esperadas:",sorted(H-E))
    q=[(i,n) for i,n in L if i not in H]; pl=[(i,n) for i,n in q if fija(n) is not None]; print("  no biestables con una especie que no cambia:",len(pl),"| confirmadas con el catálogo de dos especies:",sum(not plana(n) for _,n in pl))
    r=[(i,n) for i,n in q if fija(n) is None]; json.dump(r,open(f"{tmp}/{nom}.json","w")); print("  por certificar:",len(r),"| autónoma con red reducida biestable:",sum(autonoma(n) for _,n in r))
    balance(f"control4, {nom} (redes -> biestables halladas)",len(L),len(H),{"una especie no cambia, no biestables por el catálogo de dos especies":sum(not plana(n) for _,n in pl),"una especie no cambia, biestables según el catálogo y no halladas":sum(bool(plana(n)) for _,n in pl),"sin hallar, pasan al buscador de certificados":len(r)})
