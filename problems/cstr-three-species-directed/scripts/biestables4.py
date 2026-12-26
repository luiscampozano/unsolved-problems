#!/usr/bin/env python3
"""Redes de cuatro reacciones (catalog/redes4.txt): certifica con fracciones los candidatos de src/biest.cpp y src/biest4.cpp.
Uso: biestables4.py salida1 [salida2 ...]  -> agrega a catalog/biestables4.txt una línea por red:  id | y | k | u | d  (fracciones)
     biestables4.py comprueba              -> vuelve a comprobar todas las líneas sin usar los candidatos."""
import sys,math,os
from fractions import Fraction as F
from biestables import hurwitz,m
from biestables3 import ok
from base import *
from collections import Counter
from cuenta import balance
L=[tuple(map(int,l.split()[1:])) for l in open("catalog/redes4.txt")]; FB="catalog/biestables4.txt"
def cert(N,p):
    fijas=[not any(D[r][i] for r in N) for i in range(3)]
    for dg in (2,3,4,6,9,12):
        q=lambda x:F(f"{math.exp(x):.{dg}g}")
        l=[F(1) if f else q(x) for f,x in zip(fijas,p[:3])]; k=[q(x) for x in p[3:]]; u=[];d=[]
        if any(x==1 and not f for x,f in zip(l,fijas)): continue
        for i in range(3):
            if fijas[i]: d.append(F(1)); u.append(F(1)); continue
            f1=sum(kk*D[r][i] for kk,r in zip(k,N)); f2=sum(kk*D[r][i]*m(l,RX[r][0]) for kk,r in zip(k,N))
            d.append((f2-f1)/(l[i]-1)); u.append(d[-1]-f1)
        if min(u+d+k+l)>0 and hurwitz(N,k,d,[F(1)]*3) and hurwitz(N,k,d,l): return {"y":l,"k":k,"u":u,"d":d}
def uno(x): i,p=x; return i,cert(L[i-1],p)
def lee(): return {int(a[0]):{c:v.split() for c,v in zip("ykud",a[1:])} for a in (l.split("|") for l in open(FB))} if os.path.exists(FB) else {}
def rev(x): return ok(L[x[0]-1],x[1])
if __name__=="__main__":
    from multiprocessing import Pool
    B=lee()
    with Pool(4) as P:
        if sys.argv[1]!="comprueba":
            c={}; nl=0; q=Counter(); ant=len(B)
            for f in sys.argv[1:]:
                for l in open(f):
                    t=l.split()
                    nl+=1
                    if not t or t[0]=="#": q["línea vacía o comentario"]+=1
                    elif not float(t[1])>0: q["el buscador no halló dos estados estables (puntaje <= 0)"]+=1
                    elif int(t[0]) in B: q["red que ya tenía testigo"]+=1
                    else: c.setdefault(int(t[0]),[]).append([float(x) for x in t[2:]])
            sin=set(c)
            for i,w in P.imap(uno,[(i,p) for i in c for p in c[i]],chunksize=20):
                if w: B[i]={a:[str(x) for x in v] for a,v in w.items()}; sin.discard(i)
            balance('biestables4 (líneas del buscador -> candidatos nuevos)',nl,sum(map(len,c.values())),q); balance('biestables4 (redes candidatas -> testigos exactos nuevos)',len(c),len(B)-ant,{'ningún candidato pasa la aritmética exacta: '+' '.join(map(str,sorted(sin)[:20])):len(sin)})
            open(FB,"w").writelines(f"{i} | "+" | ".join(" ".join(B[i][a]) for a in "ykud")+"\n" for i in sorted(B)); print("candidatos:",len(c),"sin certificado exacto:",len(sin))
        assert all(P.map(rev,sorted(B.items()),chunksize=50)); print("redes de cuatro reacciones con testigo exacto comprobado:",len(B))
