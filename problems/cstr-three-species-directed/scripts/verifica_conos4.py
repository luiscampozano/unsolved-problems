#!/usr/bin/env python3
"""Verifica con enteros los certificados con pesos de las redes de cuatro reacciones (los produce no_biestables4.py). Usa verifica_conos.py, no el programa
que los produjo. Cada red de la lista debe cumplir: (1) las tres especies cambian (si no, un certificado puede ser vacío); (2) cada cono abierto tiene
un certificado correcto; (3) si dos estados coinciden en una especie autónoma, la red reducida de dos especies no es biestable (redes4_planas.py).
Uso: python3 scripts/verifica_conos4.py procesos certificados.jsonl[.gz] [parte partes]"""
import sys,gzip,json,os
ARG=sys.argv[:]; sys.argv=[ARG[0]]
import verifica_conos as vc
from verifica_conos import *
from redes4_planas import plana,autonoma,aut
R4={int(l.split()[0]):tuple(map(int,l.split()[1:])) for l in open(os.environ.get("REDES4","catalog/redes4.txt"))}
tf=lambda it:tuple((tuple(e),c) for e,c in it)
def red(l):
    i,ce=json.loads(l); N=R4[i]
    if any(not any(D[r][e] for r in N) for e in range(3)): return i,"una especie no cambia"
    if autonoma(N): return i,"especie autónoma con red reducida biestable"
    mapa={(frozenset(n),k):(n,h) for n,k,h in ce}; vis=set(); hojas=0; con=0
    try:
        for q in PR:
            s=frozenset(q[r] for r in N)
            if s in vis: continue
            vis.add(s); mk=sum(1<<r for r in s); da={}
            for k in range(20):
                if any(mk&~S==0 for S in PESOS[k]): continue
                assert (s,k) in mapa,"falta un cono"
                n,h=mapa[s,k]; n=tuple(n)
                if n not in da: da[n]=datos(n)
                cubre([[(tf(it),q_) for it,q_ in x[2]] for x in h])
                for z,Cw,asu,der in h:
                    C,w=Cw; hip={tf(it):q_ for it,q_ in asu}
                    for it,q_,pr in der: deduce(tf(it),q_,pr,hip,k)
                    hoja(da[n],k,z,tuple(C),{**hip,**{tf(it):q_ for it,q_,_ in der}},tuple(w) if w else (0,0,0,-1)); hojas+=1; con+=bool(w and tuple(w)!=(0,0,0,-1))
        assert hojas or aut(N),"certificado vacío sin especie autónoma"   # sin conos posibles, los dos estados coinciden siempre en una especie autónoma
    except AssertionError as e: return i,"MAL: "+str(e)
    vc.FAC.clear() if len(vc.FAC)>100000 else None
    return i,(hojas,con)
if __name__=="__main__":
    from multiprocessing import Pool
    f=ARG[2]; ls=(gzip.open(f,"rt") if f.endswith("gz") else open(f)).readlines(); pa,ps=map(int,ARG[3:5]) if len(ARG)>3 else (0,1); ls=ls[pa::ps]
    with Pool(int(ARG[1])) as P: R=P.map(red,ls,chunksize=8)
    mal=[x for x in R if isinstance(x[1],str)]; assert len({i for i,_ in R})==len(R)
    from cuenta import balance; balance('verifica_conos4 (certificados leídos -> correctos)',len(ls),len(R)-len(mal),{'certificado MAL':len(mal)})
    print("redes con certificado correcto:",len(R)-len(mal),"de",len(R),"| hojas:",sum(x[1][0] for x in R if x not in mal),"| con pesos no triviales:",sum(x[1][1] for x in R if x not in mal),"| sin conos (solo caso autónomo):",sum(x[1][0]==0 for x in R if x not in mal),"| mal:",mal[:10])
    sys.exit(bool(mal))
