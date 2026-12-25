#!/usr/bin/env python3
"""Contraste independiente (numérico, no es prueba): busca al azar dos estados estables en TODAS las redes de tres reacciones con solo átomos no
biestables de dos (892), sin mirar cómo se decidieron, y compara con catalog/biestables3.json. Uso: contraste3.py [procesos]  (alrededor de un minuto)"""
import sys,json
import numpy as np
from base import *
from biestables3 import AT,B,orbit,canon
from redes3_planas import inerte
dos=[a for a in AT if len(a["r"])==2]; b2=set().union(*[orbit(a["r"]) for a in dos if a["id"] in B])
NET=sorted(n for n in {canon(tuple(a["r"])+(x,)) for a in dos if a["id"] not in B for x in range(84) if x not in a["r"]} if not any(b<=set(n) for b in b2))
def busca(t):
    n=NET[t]; g=np.random.default_rng(t); N=30000; A=np.array([RX[r][0] for r in n],float); Dl=np.array([D[r] for r in n],float); c=inerte(n); best=-1.; bp=None; ev=0
    for it in range(26):
        if it%13<5 or bp is None: p=g.uniform(-1,1,(N,6))*np.array([10,10,10,0,13,13])
        else: p=bp+g.normal(0,1,(N,6))*np.array([1,1,1,0,1,1])*2.0**(1-(it%13-5))
        if c is not None: p[:,c]=1.
        l=np.exp(p[:,:3]); k=np.exp(p[:,3:]); mo=np.exp(p[:,:3]@A.T); f1=k@Dl; f2=(k*mo)@Dl; d=(f2-f1)/(l-1)
        if c is not None: d[:,c]=1.
        u=d-f1; esc=abs(d)+abs(f1)+1e-300; m=np.minimum((d/esc).min(1),(u/esc).min(1))
        for z,w in ((np.ones_like(l),k),(l,k*mo)):
            J=np.einsum('sr,ri,rj->sij',w,Dl,A)/z[:,None,:]; J[:,range(3),range(3)]-=d; dd=abs(J[:,range(3),range(3)])+1e-300; J=J/dd[:,:,None]   # filas positivas: no cambia el signo del det
            J0=J*dd[:,:,None]; e=dd.max(1); J0=J0/e[:,None,None]
            tr=-np.trace(J0,axis1=1,axis2=2); mi=lambda i,j:J0[:,i,i]*J0[:,j,j]-J0[:,i,j]*J0[:,j,i]; a2=mi(0,1)+mi(0,2)+mi(1,2); de=-np.linalg.det(J); a3=-np.linalg.det(J0)
            pm=np.abs(J).prod(2).max(1)+1; m=np.minimum(m,np.minimum(de/pm,np.minimum(tr,(tr*a2-a3)/(abs(tr*a2)+abs(a3)+1e-300))))
        m=np.nan_to_num(m,nan=-1.); q=int(m.argmax()); ev+=int((m>1e-7).sum())
        if it%13==0: loc=-1.
        if m[q]>loc: loc=m[q]; bp=p[q].copy()
        best=max(best,float(m[q]))
    return t,best,ev
if __name__=="__main__":
    from multiprocessing import Pool
    T={b["id"] for b in json.load(open("catalog/biestables3.json"))}; L={tuple(canon(x["r"])):x["id"] for x in json.load(open("catalog/redes3.json"))}
    with Pool(int(sys.argv[1]) if len(sys.argv)>1 else 4) as P: R=P.map(busca,range(len(NET)),chunksize=4)
    bi=lambda t:L.get(tuple(canon(NET[t]))) in T
    h=[t for t,_,e in R if e]; mal=[(NET[t],b,e) for t,b,e in R if e and not bi(t)]
    print(f"redes: {len(R)} | con dos estados estables encontrados al azar: {len(h)} | de las {len(T)} biestables: {sum(bi(t) for t in h)} | CONTRADICCIONES: {len(mal)}"); print(*mal[:10],sep="\n")
