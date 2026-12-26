#!/usr/bin/env python3
"""Redes de cuatro reacciones que se reducen a dos especies. Usa el catálogo completo de dos especies (../cstr-bistability-two-species/catalog/minimal.json,
demostrado en Lean en ese trabajo): una red de dos especies es biestable si y solo si contiene una de esas redes mínimas, salvo cambiar A por B.
 plana(n): si una especie e no cambia en ninguna reacción, los dos estados tienen el mismo valor de e, que se absorbe en las constantes. e+X -> e+Y pasa a
   X -> Y; si queda una entrada 0 -> A o una salida A -> 0 se suma a u o a d. La red es biestable si y solo si lo es la reducida.
 autonoma(n): si e es autónoma (toda reacción que la cambia tiene solo e en el reactivo) y los dos estados coinciden en e, igual: las otras dos especies
   forman la red reducida, y e tiene un estado estable propio. Es el único caso de coincidencia que hay que mirar (Lean: uncoincide).
Uso: python3 scripts/redes4_planas.py  -> recuento de catalog/redes4.txt y control con las 100 redes mínimas de cuatro reacciones de dos especies."""
import json
from functools import lru_cache
from base import *
CXI={c:i for i,c in enumerate(CX)} if not isinstance(CX,dict) else CX
def lee(t):
    c=[]
    for x in t.split("->"):
        v=[0,0]
        if x.strip()!="0":
            for y in x.split("+"): y=y.strip(); v["AB".index(y[-1])]+=int(y[:-1] or 1)
        c.append(tuple(v))
    return tuple(c)
sw=lambda s:frozenset((a[::-1],b[::-1]) for a,b in s)
MIN2=[frozenset(lee(r) for r in x["network"].split(";")) for x in json.load(open("../cstr-bistability-two-species/catalog/minimal.json"))]; MIN2=set(MIN2)|{sw(s) for s in MIN2}
@lru_cache(None)
def dos(s): return any(m<=s for m in MIN2)
def reduce_(n,e):
    f=[j for j in range(3) if j!=e]; o=set()
    for r in n:
        a,b=[tuple(z[j] for j in f) for z in RX[r]]
        if a==b or {sum(a),sum(b)}=={0,1}: continue
        o.add((a,b))
    return frozenset(o)
def fija(n): return next((e for e in range(3) if not any(D[r][e] for r in n)),None)
def aut(n): return [e for e in range(3) if all(RX[r][0][j]==0 for r in n if D[r][e] for j in range(3) if j!=e)]
def plana(n):
    """None si las tres especies cambian; si no, True/False: biestable"""
    e=fija(n); return None if e is None else dos(reduce_(n,e))
def autonoma(n): return any(dos(reduce_(n,e)) for e in aut(n))
if __name__=="__main__":
    from collections import Counter
    L=[tuple(map(int,l.split()[1:])) for l in open("catalog/redes4.txt")]; c=Counter(); M=set()
    for n in L:
        p=plana(n)
        if p is None: c["tres especies cambian; autónoma con red reducida biestable" if autonoma(n) else "tres especies cambian"]+=1
        else:
            e=fija(n); inv=not any(RX[r][0][e] or D[r][e] for r in n); c[("sin la especie" if inv else "especie que no cambia")+(", biestable" if p else ", no biestable")]+=1
            if inv and p: M.add(canon(n))
    from cuenta import balance
    balance("redes4_planas (redes por examinar -> redes en que cambian las tres especies)",len(L),c["tres especies cambian"],{"decidida con el catálogo de dos especies: "+k if k[:4]!="tres" else k:v for k,v in c.items() if k!="tres especies cambian"})
    B={b["id"] for b in json.load(open("catalog/biestables.json"))}; A={canon(a["r"]) for a in json.load(open("catalog/atomos.json")) if len(a["r"])==4 and a["id"] in B and any(not any(D[r][e] or RX[r][0][e] for r in a["r"]) for e in range(3))}
    print("dos especies, mínimas de cuatro reacciones: aquí",len(M)+len(A),"(",len(A),"átomos ) | trabajo anterior",sum(len(m)==4 for m in MIN2 if sorted(m)<=sorted(sw(m))))
