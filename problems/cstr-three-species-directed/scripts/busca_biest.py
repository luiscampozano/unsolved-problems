#!/usr/bin/env python3
"""Segunda búsqueda numérica de biestables, para los átomos que src/biest.cpp no resuelve. Solo propone; scripts/biestables.py certifica con fracciones.
Optimización por poblaciones: desde el testigo del átomo se perturban log(y) y log(k), se descartan los puntos sin entradas y salidas positivas
y se conservan los 200 con mejor margen de Routh-Hurwitz en los dos estados a la vez.
Uso: python3 scripts/busca_biest.py ids.txt semilla parte partes [muestras=25000] [reinicios=9]   (ids.txt: un número por línea)
Salida, igual que biest.cpp: id margen log(y1..y3) log(k1..kn). Margen > 0: candidato. Las líneas con # son los que no llegaron, con su mejor margen."""
import json,sys
from fractions import Fraction as F
import numpy as np
from base import *
f,sem,pa,ps=sys.argv[1],*map(int,sys.argv[2:5]); m=int(sys.argv[5]) if len(sys.argv)>5 else 25000; NREP=int(sys.argv[6]) if len(sys.argv)>6 else 9
rng=np.random.default_rng(sem); AT={a['id']:a for a in json.load(open('catalog/atomos.json'))}
for i in [int(x) for x in open(f)][pa::ps]:
    N=AT[i]['r']; n=len(N); A=np.array([RX[r][0] for r in N]); Dl=np.array([D[r] for r in N],float); w=AT[i]['testigo']; best=(9,)
    c0=np.concatenate([np.log([float(F(v)) for v in w['y']]),np.log([float(F(v)) for v in w['k']])])[None]
    for rep in range(NREP):
        c=c0
        for it in range(16):
            P=c[rng.integers(len(c),size=m)]+rng.normal(size=(m,3+n))*rng.choice([.01,.05,.3,1,3],size=(m,1)); l=np.exp(P[:,:3]); k=np.exp(P[:,3:])
            mo=np.exp(P[:,:3]@A.T); d=(k*(mo-1))@Dl/(l-1); u=d-k@Dl; ok=(d>0).all(1)&(u>0).all(1)&(abs(l-1)>1e-2).all(1)&(abs(P)<12).all(1)
            if not ok.any(): break
            P,l,k,mo,d=P[ok],l[ok],k[ok],mo[ok],d[ok]; t=np.zeros(len(P))-9
            for z,mm in ((np.ones_like(l),np.ones_like(mo)),(l,mo)):
                J=np.einsum('sr,ri,sr,rj->sij',k,Dl,mm,A.astype(float))/z[:,None,:]; J[:,range(3),range(3)]-=d
                a1=-np.trace(J,axis1=1,axis2=2); a3=-np.linalg.det(J); a2=(a1**2-np.einsum('sij,sji->s',J,J))/2; e=np.abs(J).sum((1,2))
                t=np.maximum(t,np.maximum(np.maximum(-a1/e,-a3/e**3*27),-(a1*a2-a3)/e**3*27))
            j=np.argsort(t)[:200]; c=P[j]
            if t[j[0]]<best[0]: best=(t[j[0]],P[j[0]])
    if best[0]<9: print(('' if best[0]<-1e-9 else '# ')+f'{i} {-best[0]:.3e}',*('%.10g'%v for v in best[1]),flush=True)
