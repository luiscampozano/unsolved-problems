#!/usr/bin/env python3
"""Lee los pesos numéricos de src/pesos.cpp y los rehace exactos.
En la región con rayos r1,r2,r3: lam_i = X^r1i Y^r2i Z^r3i con X,Y,Z >= 1. Pesos w (salida_i, entrada_i) polinomios enteros en X,Y,Z.
Condición por reacción: sum_i s_i d_i [w_out,i (t-1) + w_in,i (t-lam_i)] <= 0, t = lam^a.
Prueba: con X=1+p, Y=1+q, Z=1+r el polinomio (cambiado de signo) solo tiene coeficientes >= 0."""
import sys,json,itertools
from flint import fmpz_mpoly_ctx,Ordering
from base import *
ctx=fmpz_mpoly_ctx.get(("p","q","r"),Ordering.lex); X=[g for g in ctx.gens()]; ONE=ctx.constant(1)
regs=[ [tuple(map(int,l.split()[3*i:3*i+3])) for i in range(3)] for l in open("catalog/estratos.txt")]
def nonneg(P): return all(c>=0 for c in P.coeffs())
def shift(P): return P.compose(X[0]+1,X[1]+1,X[2]+1,ctx=ctx)
def region(ray):
    sg=[(lambda v:(v>0)-(v<0))(sum(ray[j][i] for j in range(3))) for i in range(3)]  # 0 si lam_i = 1 en el estrato
    ex=lambda a:[sum(ray[j][i]*a[i] for i in range(3)) for j in range(3)]
    rows={}
    for r in range(84):
        a=RX[r][0]; ents=[]
        for i in range(3):
            e=[0,0,0]; e[i]=1
            ents.append((sg[i]*D[r][i],ex(a),(0,0,0))); ents.append((sg[i]*D[r][i],ex(a),ex(e)))
        lo=[min([0]+[x[1][j] for x in ents if x[0]]+[x[2][j] for x in ents if x[0]]) for j in range(3)]
        mon=lambda e:X[0]**(e[0]-lo[0])*X[1]**(e[1]-lo[1])*X[2]**(e[2]-lo[2])
        rows[r]=[c*(mon(p)-mon(q)) if c else 0*ONE for c,p,q in ents]
    return sg,rows
def null(A):
    """vector nulo de una matriz 5x6 de polinomios por menores (Laplace con memoria)"""
    from functools import lru_cache
    @lru_cache(None)
    def det(i,cols):
        if i==5: return ONE
        s=0*ONE; sgn=1
        for c in cols:
            if A[i][c]!=0:
                m=det(i+1,tuple(x for x in cols if x!=c))
                if m!=0: s+=sgn*A[i][c]*m
            sgn=-sgn
        return s
    w=[(-1)**j*det(0,tuple(x for x in range(6) if x!=j)) for j in range(6)]
    g=0*ONE
    for x in w: g=g.gcd(x)
    return [x//g for x in w]
def dot(w,v): 
    s=0*ONE
    for a,b in zip(w,v):
        if a!=0 and b!=0: s+=a*b
    return s
if __name__=="__main__":
    pre=sys.argv[1]; out=[]; bad=0; tot=0; lost=0; maxdeg=0; maxt=0
    for k,ray in enumerate(regs):
        sg,rows=region(ray); L=[]
        for l in open(f"{pre}_{k}.txt"):
            if l[0]!="P": continue
            t,s=l[2:].split("|"); t=list(map(int,t.split())); s=list(map(int,s.split()))
            A=[[ONE if j==c else 0*ONE for j in range(6)] if c<6 else rows[c-6] for c in t]
            w=null(A); ws=[shift(x) for x in w]
            if not all(nonneg(x) for x in ws):
                w=[-x for x in w]; ws=[-x for x in ws]
            okw=all(nonneg(x) for x in ws) and any(w[2*i]!=0 or w[2*i+1]!=0 for i in range(3) if sg[i])
            fail=[r for r in s if not nonneg(-shift(dot(w,rows[r])))]
            ok=[r for r in range(84) if nonneg(-shift(dot(w,rows[r])))] if okw else []
            tot+=1; maxdeg=max(maxdeg,max(x.total_degree() for x in w if x!=0)); maxt=max(maxt,max(len(x.coeffs()) for x in ws))
            if not okw or fail: bad+=1; print("región",k,"peso",len(L),"signo w",okw,"reacciones sin probar",[rname(r) for r in fail][:6],"w",[str(x) for x in w])
            L.append({"tenso":t,"w":[str(x) for x in w],"S":ok,"falta":fail,"okw":okw})
        out.append({"rayos":ray,"signos":sg,"pesos":L})
    json.dump(out,open(sys.argv[2],"w"),indent=0)
    print("pesos",tot,"con problema",bad,"grado máx",maxdeg,"términos máx",maxt)
