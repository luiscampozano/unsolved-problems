#!/usr/bin/env python3
"""Átomos que NO son biestables, con aritmética exacta (calculado; no está en Lean).
Con x=(1,1,1), y=l, v=l-1, sean M=J(x)+J(y), D=J(y)-J(x). Como el campo es cuadrático, M v=0, así que det(M+sD)=c1 s+c2 s^2+c3 s^3.
Si los dos estados son estables, 8 det J(x) y 8 det J(y) (s=-1 y s=1) son negativos, y entonces c2<0. Si c2>=0 no es biestable.
 1. Si D tiene rango <=1 siempre, c2=c3=0 (un solo complejo reactivo bimolecular, o efectos netos paralelos).
 2. Si no: en cada región de l donde el átomo no está excluido por un peso, c2·|producto de v_i| es un polinomio en X,Y,Z>1 y K>0; con
    X=1+p, Y=1+q, Z=1+r se comprueba que ningún coeficiente es negativo.
Uso: python3 scripts/no_biestables.py [procesos]   -> catalog/no_biestables.json (alrededor de un minuto con 4 procesos)"""
import os,json,sys
from math import comb
from functools import lru_cache
import numpy as np
from flint import fmpz_mpoly_ctx,Ordering
from base import *
C=fmpz_mpoly_ctx.get(["l0","l1","l2","k0","k1","k2","k3","k4","d0","d1","d2"],Ordering.lex); G=C.gens(); L=G[:3]; K=G[3:8]; DD=G[8:]
W=json.load(open("catalog/pesos.json")); EST=W["estratos"]; REG={}
for w in W["pesos"]: REG.setdefault(w["region"],[]).append(sum(1<<r for r in w["S"]))
def rango1(N):
    q=[r for r in N if sum(RX[r][0])==2]
    return len({RX[r][0] for r in q})<=1 or all(D[q[0]][i]*D[r][j]==D[q[0]][j]*D[r][i] for r in q for i in range(3) for j in range(3))
def dm(a,j,z):
    if a[j]==0: return C.constant(0)
    t=C.constant(a[j])
    for i in range(3):
        for _ in range(a[i]-(i==j)): t=t*z[i]
    return t
U=[C.constant(1)]*3
@lru_cache(None)
def binom(n): return np.array([[comb(a,b) for b in range(n+1)] for a in range(n+1)],dtype=object)
def matrices(N):
    M=[[C.constant(0)]*3 for _ in range(3)]; Q=[[C.constant(0)]*3 for _ in range(3)]
    for k,r in zip(K,N):
        for j in range(3):
            a=dm(RX[r][0],j,U); b=dm(RX[r][0],j,L)
            for i in range(3):
                if D[r][i]: M[i][j]=M[i][j]+k*D[r][i]*(a+b); Q[i][j]=Q[i][j]+k*D[r][i]*(b-a)
    return M,Q
def c2(N,E): return c2n(N,E).to_dict()
def c2n(N,E):
    M,Q=matrices(N); v=[l-1 for l in L]; no=[i for i in range(3) if i not in E]
    cof=lambda i,j:Q[(i+1)%3][(j+1)%3]*Q[(i+2)%3][(j+2)%3]-Q[(i+1)%3][(j+2)%3]*Q[(i+2)%3][(j+1)%3]
    V=C.constant(1)
    for i in no: V=V*v[i]
    P=C.constant(0)
    for i in range(3):
        ci=cof(i,i)
        if i in E: P=P+(M[i][i]-2*DD[i])*ci*V
        else:
            o=C.constant(1)
            for j in no:
                if j!=i: o=o*v[j]
            for j in range(3):
                if j!=i and j not in E: P=P-ci*M[i][j]*v[j]*o
        for j in range(3):
            if j!=i: P=P+M[i][j]*cof(i,j)*V
    return P
def nonneg(P,R,E,sg):
    por={}
    for e,c in P.items():
        ex=tuple(sum(R[k][i]*e[i] for i in range(3)) for k in range(3)); g=por.setdefault(e[3:],{}); g[ex]=g.get(ex,0)+sg*int(c)
    for g in por.values():
        g={e:c for e,c in g.items() if c}
        if all(c>0 for c in g.values()): continue
        mn=[min(e[i] for e in g) for i in range(3)]; mx=[max(e[i] for e in g)-mn[i] for i in range(3)]
        A=np.zeros([m+1 for m in mx],dtype=object)
        for e,c in g.items(): A[tuple(e[i]-mn[i] for i in range(3))]=c
        for ax in range(3): A=np.moveaxis(np.tensordot(A,binom(mx[ax]),axes=([ax],[0])),-1,ax)
        if (A<0).any(): return False
    return True
def decide(N):
    if rango1(N): return "rango1"
    vis={}
    for q in PR:
        n=tuple(q[r] for r in N)
        if frozenset(n) in vis: continue
        vis[frozenset(n)]=1; m=sum(1<<r for r in n); cach={}
        for k,R in enumerate(EST):
            if any(m&~s==0 for s in REG[k]): continue
            sg=1; E=[]
            for i in range(3):
                t=[R[j][i] for j in range(3)]
                if not any(t): E.append(i)
                elif min(t)<0: sg=-sg
            E=tuple(E)
            if E not in cach: cach[E]=c2(n,E)
            if not nonneg(cach[E],R,E,sg): return None
    return "signo"
def uno(a): return a["id"],decide(a["r"])
if __name__=="__main__":
    from multiprocessing import Pool
    from collections import Counter
    AT=json.load(open("catalog/atomos.json")); B={b["id"] for b in json.load(open("catalog/biestables.json"))}
    with Pool(int(sys.argv[1]) if len(sys.argv)>1 else 4) as P: R=dict(P.map(uno,AT,chunksize=4))
    R={i:r for i,r in R.items() if r}; una=sum(len({RX[r][0] for r in a["r"] if sum(RX[r][0])==2})<=1 for a in AT)
    f="catalog/no_biestables.json"
    if os.path.exists(f): R={**{int(i):r for i,r in json.load(open(f)).items() if r in ("lp","mano")},**R}   # los de no_biestables_lp.py se conservan
    print("choques con los biestables:",len(set(R)&B)); assert not set(R)&B
    json.dump({str(i):R[i] for i in sorted(R)},open(f,"w"),indent=0)
    print("no biestables:",len(R),dict(Counter(R.values())),"| con un solo reactivo bimolecular (en Lean):",una,"| sin decidir:",len(AT)-len(R)-len(B))
