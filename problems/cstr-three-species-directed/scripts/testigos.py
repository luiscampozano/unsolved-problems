#!/usr/bin/env python3
"""Uso: testigos.py lam.txt atomos.json. Da a cada red de lam.txt (salida de src/lam.cpp) un testigo racional exacto.
Testigo: x=(1,1,1), y=lam (racional), k, entradas u y salidas d positivos, con f(x)=f(y)=0 exacto."""
import sys,json
from fractions import Fraction as F
from base import *
import numpy as np
from scipy.optimize import linprog
def mono(l,a):
    r=F(1)
    for x,e in zip(l,a): r*=x**e
    return r
def exact(N,lam,k):
    """devuelve (u,d) si k sirve en lam (si lam_i=1: hace falta que F_i coincida) o None"""
    u=[];d=[]
    for i in range(3):
        f1=sum(k[r]*D[r][i] for r in N); f2=sum(k[r]*D[r][i]*mono(lam,RX[r][0]) for r in N)
        if lam[i]==1:
            if f1!=f2: return None
            di=max(F(0),f1)+1
        else: di=(f2-f1)/(lam[i]-1)
        ui=di-f1
        if di<=0 or ui<=0: return None
        u.append(ui);d.append(di)
    return u,d
def check(N,w):
    lam=[F(x) for x in w["y"]];k={r:F(v) for r,v in zip(N,w["k"])};u=[F(x) for x in w["u"]];d=[F(x) for x in w["d"]]
    if lam==[1,1,1] or min(lam)<=0 or min(k.values())<=0 or min(u)<=0 or min(d)<=0: return False
    for z in ([F(1)]*3,lam):
        for i in range(3):
            if u[i]-d[i]*z[i]+sum(k[r]*mono(z,RX[r][0])*D[r][i] for r in N)!=0: return False
    return True
def tryl(N,lam):
    A=[];b=[];Ae=[];n=len(N)
    for i in range(3):
        if lam[i]==1:
            Ae.append([float(D[r][i]*(mono(lam,RX[r][0])-1)) for r in N]+[0]);continue
        z=lam[i]-1
        c1=[float(D[r][i]*(mono(lam,RX[r][0])-1)/z) for r in N];c2=[float(D[r][i]*(mono(lam,RX[r][0])-lam[i])/z) for r in N]
        A+= [[-x for x in c1]+[1],[-x for x in c2]+[1]]; b+=[0,0]
    for j in range(n): A.append([-1.0*(t==j) for t in range(n)]+[1]);b.append(0)
    s=linprog([0]*n+[-1],A_ub=A,b_ub=b,A_eq=[[1]*n+[0]]+Ae,b_eq=[1]+[0]*len(Ae),bounds=[(0,None)]*n+[(None,None)])
    if s.status!=0 or s.x[-1]<=1e-7: return None
    kk=s.x[:-1]/min(s.x[:-1])
    for den in (1,2,3,4,6,12,30,120,1000,100000):
        k={r:F(round(v*den),den) for r,v in zip(N,kk)}
        if min(k.values())<=0: continue
        e=exact(N,lam,k)
        if e: return k,e
    return None
def job(line):
    a,l,_=line.split("|"); N=tuple(int(x) for x in a.split()); lam=[F(x) for x in l.split()]
    g=tryl(N,lam)
    if not g: return N,None
    k,(u,d)=g; w={"y":[str(x) for x in lam],"k":[str(k[r]) for r in N],"u":[str(x) for x in u],"d":[str(x) for x in d]}
    assert check(N,w); return N,w
if __name__=="__main__":
    from multiprocessing import Pool
    from collections import Counter
    with Pool(4) as p: W=p.map(job,list(open(sys.argv[1])),chunksize=8)
    out=[{"id":i+1,"r":list(s),"red":" ; ".join(rname(r) for r in s),"testigo":w} for i,(s,w) in enumerate(W)]
    json.dump(out,open(sys.argv[2],"w"),ensure_ascii=False,indent=0)
    print("átomos",len(W),sorted(Counter(len(s) for s,_ in W).items()),"con testigo exacto",sum(w is not None for _,w in W),"sin:",[s for s,w in W if not w][:12],
      "| estados iguales en alguna especie:",sum(1 for _,w in W if w and "1" in w["y"]))
