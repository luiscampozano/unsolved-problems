#!/usr/bin/env python3
"""Para los átomos cuyo testigo tiene un jacobiano con determinante 0, busca otro testigo racional exacto con los dos no nulos.
Escribe catalog/nodegenerados.json. Uso: python3 scripts/nodegenerados.py"""
import json,random
from fractions import Fraction as F
from base import *
random.seed(3); AT=json.load(open("catalog/atomos.json"))
def m(z,a): return z[0]**a[0]*z[1]**a[1]*z[2]**a[2]
def det(N,k,d,z):
    J=[[-d[i] if i==j else F(0) for j in range(3)] for i in range(3)]
    for r,kk in zip(N,k):
        a=RX[r][0]
        for j in range(3):
            if a[j]:
                for i in range(3): J[i][j]+=kk*m(z,a)*a[j]/z[j]*D[r][i]
    return J[0][0]*(J[1][1]*J[2][2]-J[1][2]*J[2][1])-J[0][1]*(J[1][0]*J[2][2]-J[1][2]*J[2][0])+J[0][2]*(J[1][0]*J[2][1]-J[1][1]*J[2][0])
I=[F(1)]*3; out=[]; fallan=[]
for a in AT:
    N=a["r"]; w={x:[F(v) for v in a["testigo"][x]] for x in "ykud"}
    if det(N,w["k"],w["d"],I)!=0!=det(N,w["k"],w["d"],w["y"]): continue
    for t in range(4000):
        e=random.choice([10,20,50]); q=lambda v:v*(1+F(random.randint(-3,3),e))
        l=[q(v) for v in w["y"]]; k=[q(v) for v in w["k"]]; u=[];d=[]
        if l==I: continue
        for i in range(3):
            f1=sum(kk*D[r][i] for kk,r in zip(k,N)); f2=sum(kk*D[r][i]*m(l,RX[r][0]) for kk,r in zip(k,N))
            if l[i]==1:
                if f1!=f2: break
                di=max(F(0),f1)+random.randint(1,5)
            else: di=(f2-f1)/(l[i]-1)
            u.append(di-f1); d.append(di)
        if len(d)<3 or min(u+d+k+l)<=0: continue
        if det(N,k,d,I)!=0!=det(N,k,d,l): out.append({"id":a["id"],"red":a["red"],**{x:[str(v) for v in y] for x,y in (("y",l),("k",k),("u",u),("d",d))}}); break
    else: fallan.append((a["id"],a["red"]))
json.dump(out,open("catalog/nodegenerados.json","w"),ensure_ascii=False,indent=0); print("arreglados",len(out),"sin arreglar",fallan)
