#!/usr/bin/env python3
"""Polinomio de det J(x)+det J(y) que usa no_biestables_conos.py (solo biblioteca, no se ejecuta).
Con x=(1,1,1), y=l, v=l-1, sean M=J(x)+J(y), D=J(y)-J(x). Como el campo es cuadrático, M v=0, así que det(M+sD)=c1 s+c2 s^2+c3 s^3 y
8(det J(x)+det J(y))=2 c2. Si los dos estados son estables, los dos determinantes son negativos y c2<0. c2n da c2 por el producto de los v_i."""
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
