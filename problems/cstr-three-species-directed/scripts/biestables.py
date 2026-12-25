#!/usr/bin/env python3
"""Certifica con fracciones los candidatos de src/biest.cpp. Uso: biestables.py salida1 [salida2 ...]
Un átomo es biestable si se comprueban, exactos: k,u,d>0, dos estados x=(1,1,1), y, y Routh-Hurwitz (a1>0, a3>0, a1*a2>a3) en ambos."""
import sys,json,math
from fractions import Fraction as F
from collections import Counter
from base import *
AT=json.load(open("catalog/atomos.json"))
def m(z,a): return z[0]**a[0]*z[1]**a[1]*z[2]**a[2]
def hurwitz(N,k,d,z):
    J=[[-d[i] if i==j else F(0) for j in range(3)] for i in range(3)]
    for r,kk in zip(N,k):
        a=RX[r][0]; v=kk*m(z,a)
        for j in range(3):
            if a[j]:
                for i in range(3): J[i][j]+=v*a[j]/z[j]*D[r][i]
    a1=-(J[0][0]+J[1][1]+J[2][2]); mi=lambda i,j:J[i][i]*J[j][j]-J[i][j]*J[j][i]
    a2=mi(0,1)+mi(0,2)+mi(1,2)
    a3=-(J[0][0]*(J[1][1]*J[2][2]-J[1][2]*J[2][1])-J[0][1]*(J[1][0]*J[2][2]-J[1][2]*J[2][0])+J[0][2]*(J[1][0]*J[2][1]-J[1][1]*J[2][0]))
    return a1>0 and a3>0 and a1*a2>a3
def cert(N,p):
    for dg in (2,3,4,6,9,12):
        q=lambda x:F(f"{math.exp(x):.{dg}g}")
        l=[q(x) for x in p[:3]]; k=[q(x) for x in p[3:]]; u=[];d=[]
        if 1 in l: continue
        for i in range(3):
            f1=sum(kk*D[r][i] for kk,r in zip(k,N)); f2=sum(kk*D[r][i]*m(l,RX[r][0]) for kk,r in zip(k,N))
            d.append((f2-f1)/(l[i]-1)); u.append(d[-1]-f1)
        if min(u+d+k+l)>0 and hurwitz(N,k,d,[F(1)]*3) and hurwitz(N,k,d,l): return {"y":l,"k":k,"u":u,"d":d}
if __name__=="__main__":
    try: B={b["id"]:b for b in json.load(open("catalog/biestables.json"))}
    except FileNotFoundError: B={}
    cand=0
    for f in sys.argv[1:]:
        for L in open(f):
            t=L.split()
            if not t or t[0]=="#": continue
            i=int(t[0])
            if float(t[1])<=0 or i in B: continue
            cand+=1; w=cert(AT[i-1]["r"],[float(x) for x in t[2:]])
            if w: B[i]={"id":i,"red":AT[i-1]["red"],**{a:[str(x) for x in v] for a,v in w.items()}}
    json.dump([B[i] for i in sorted(B)],open("catalog/biestables.json","w"),ensure_ascii=False,indent=0)
    print("candidatos nuevos",cand,"| certificados en total",len(B),"| por número de reacciones",sorted(Counter(len(AT[i-1]["r"]) for i in B).items()))
