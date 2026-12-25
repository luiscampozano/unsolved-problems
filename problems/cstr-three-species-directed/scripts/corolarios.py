#!/usr/bin/env python3
"""Consecuencias de la lista de átomos: redes reversibles mínimas y tamaño máximo de una red sin átomo.
Uso, desde la carpeta del problema: python3 scripts/corolarios.py [segundos para el programa entero]"""
import json,sys,itertools
from collections import Counter
import numpy as np
from base import *
AT=json.load(open("catalog/atomos.json"))
IM={frozenset(IDX[(tuple(a[s[i]] for i in range(3)),tuple(b[s[i]] for i in range(3)))] for a,b in (RX[r] for r in q["r"])) for q in AT for s in PERMS}
print("imágenes",len(IM))
par={r:min(r,IDX.get((RX[r][1],RX[r][0]),r)) for r in range(84)}
sinrev=[r for r in range(84) if (RX[r][1],RX[r][0]) not in IDX]
print("reacciones cuya inversa es de flujo:",len(sinrev)); P=sorted(set(par.values())); print("pares reversibles",len(P))
G={frozenset(par[r] for r in n) for n in IM}
M=[g for g in G if not any(frozenset(q) in G for t in range(1,len(g)) for q in itertools.combinations(g,t))]
def orb(g): return min(tuple(sorted(par[IDX[(tuple(RX[r][0][s[i]] for i in range(3)),tuple(RX[r][1][s[i]] for i in range(3)))]] for r in g)) for s in PERMS)
O=sorted({orb(g) for g in M},key=lambda t:(len(t),t)); print("redes reversibles mínimas (R), salvo permutar:",len(O),sorted(Counter(map(len,O)).items()))
def esp(g): return sum(any(RX[r][0][i]+RX[r][1][i] for r in g) for i in range(3))
print("  por especies",sorted(Counter((len(o),esp(o)) for o in O).items()))
json.dump([list(o) for o in O],open("catalog/reversibles_min.json","w"))
from scipy.optimize import milp,LinearConstraint,Bounds
from scipy.sparse import lil_matrix
def maximo(C,vars_,T):
    ix={v:i for i,v in enumerate(vars_)}; A=lil_matrix((len(C),len(ix)))
    for i,c in enumerate(C):
        for r in c: A[i,ix[r]]=1
    s=milp(-np.ones(len(ix)),constraints=LinearConstraint(A.tocsr(),-np.inf,[len(c)-1 for c in C]),bounds=Bounds(0,1),integrality=np.ones(len(ix)),options={"time_limit":T})
    return s.message,None if s.x is None else round(-s.fun),-s.mip_dual_bound if s.mip_dual_bound is not None else None,None if s.x is None else [v for v in vars_ if s.x[ix[v]]>.5]
T=float(sys.argv[1]) if len(sys.argv)>1 else 40
print("máximo de pares reversibles sin átomo:",maximo(M,P,T))
print("máximo de reacciones sin átomo:",maximo(list(IM),list(range(84)),T))
