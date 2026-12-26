#!/usr/bin/env python3
"""Redes en que todos los reactivos de dos moléculas contienen una misma especie e. Fijado el valor a de e, los balances son lineales en las otras dos:
G(a) (1, y, z)' = 0, con G(a) de 3 x 3. Sea p(a) = det G(a). En un estado estacionario (a,y,z):
  1. p(a) = 0 y p'(a) = det J (salvo el signo, fijo, de ordenar las columnas): p' = tr(adj(G) G') y adj(G) = (1,y,z)' w', con w la primera fila de adj(G).
  2. Si det J no es 0, el núcleo de G(a) tiene dimensión uno: hay un solo estado con ese valor de a.
  3. Dos estados estables tienen det J < 0 los dos, luego valores distintos de a con p' del mismo signo, y entre ellos p tiene otra raíz: tres raíces positivas.
  4. Regla de Descartes: si, para cualesquiera constantes positivas, los coeficientes de p tienen a lo sumo dos cambios de signo, no hay tres raíces positivas.
Los signos se leen de los coeficientes de p como polinomios en k, u, d: todos los términos del mismo signo, o signo desconocido.
  5. Si los signos no bastan: tres cambios de signo piden cuatro coeficientes con signos alternos. Se descarta cada patrón con una identidad: si q_1, ..., q_m son los
     coeficientes de signo desconocido, multiplicados por el signo supuesto (así que q_i > 0), se dan A_i con coeficientes >= 0, no todos nulos, y
     A_1 q_1 + ... + A_m q_m con todos los coeficientes <= 0: contradicción.
En Lean: CSTR3/Desc.lean, para los reactivos A, A+B, 2B y B+C, que son los de las 54 redes del catálogo (scripts/lean_polinomio.py).
Uso: PYTHONPATH=scripts python3 scripts/polinomio4.py             -> aplica 4 a todas las redes (control: ninguna biestable debe quedar descartada)
     PYTHONPATH=scripts python3 scripts/polinomio4.py ids.txt     -> aplica 4 y 5 a esas redes y agrega las descartadas a catalog/polinomio4.json
     PYTHONPATH=scripts python3 scripts/polinomio4.py comprueba   -> vuelve a comprobar catalog/polinomio4.json con enteros"""
import sys,json,itertools
from base import *
import numpy as np
from fractions import Fraction as Fr
from math import lcm
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from flint import fmpz_mpoly_ctx, Ordering
X=fmpz_mpoly_ctx.get(['a','u0','u1','u2','d0','d1','d2','k0','k1','k2','k3'],'lex'); g=X.gens(); a=g[0]; u=g[1:4]; d=g[4:7]; k=g[7:11]
def comunes(n): return [e for e in range(3) if all(sum(RX[r][0][j] for j in range(3) if j!=e)<=1 for r in n)]
def matriz(n,e):
    o=[j for j in range(3) if j!=e]; G=[[X.constant(0)]*3 for _ in range(3)]   # columnas: 1 y las otras dos especies
    for i in range(3):
        G[i][0]=G[i][0]+u[i]
        if i==e: G[i][0]=G[i][0]-d[i]*a
        else: G[i][1+o.index(i)]=G[i][1+o.index(i)]-d[i]
        for t,r in enumerate(n):
            R=RX[r][0]; c=next((1+q for q,j in enumerate(o) if R[j]),0); G[i][c]=G[i][c]+k[t]*D[r][i]*a**R[e]
    return G
def det(M): return M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0])
def signos(n,e):
    co={}
    for x,c in det(matriz(n,e)).to_dict().items(): co.setdefault(int(x[0]),[]).append(int(c))
    return [1 if min(co[h])>0 else -1 if max(co[h])<0 else None for h in sorted(co)]
def cambios(s):
    """máximo número de cambios de signo, dando a cada signo desconocido el peor valor (o cero)"""
    m=0
    for v in itertools.product(*[[x] if x else [1,-1,0] for x in s]):
        w=[x for x in v if x]; m=max(m,sum(x!=y for x,y in zip(w,w[1:])))
    return m
def descarta(n): return next((e for e in comunes(n) if cambios(signos(n,e))<=2),None)
def casi(n):
    """(e,t): el único reactivo de dos moléculas sin la especie e es el de la reacción t"""
    for e in range(3):
        q=[t for t,r in enumerate(n) if sum(RX[r][0][j] for j in range(3) if j!=e)==2]
        if len(q)==1: yield e,q[0]
def polin(n,e,t0):
    """(Delta, p) como polinomios en a: Delta=det 2x2 de las filas sin el término sobrante; p = Delta*(g . z) + k D Q(z), z=(Delta,Y,Z)"""
    o=[j for j in range(3) if j!=e]; G=[[X.constant(0)]*3 for _ in range(3)]
    for i in range(3):
        G[i][0]=G[i][0]+u[i]
        if i==e: G[i][0]=G[i][0]-d[i]*a
        else: G[i][1+o.index(i)]=G[i][1+o.index(i)]-d[i]
        for t,r in enumerate(n):
            if t==t0: continue
            R=RX[r][0]; c=next((1+q for q,j in enumerate(o) if R[j]),0); G[i][c]=G[i][c]+k[t]*D[r][i]*a**R[e]
    v=D[n[t0]]; i0=min((i for i in range(3) if v[i]),key=lambda i:abs(v[i])); f=[i for i in range(3) if i!=i0]
    A,B=[[v[i0]*x-v[i]*y for x,y in zip(G[i],G[i0])] for i in f]
    z=[A[1]*B[2]-A[2]*B[1],A[2]*B[0]-A[0]*B[2],A[0]*B[1]-A[1]*B[0]]; R=RX[n[t0]][0]; Q=X.constant(1)
    for q,j in enumerate(o): Q=Q*z[1+q]**R[j]
    return z[0],z[0]*sum((x*y for x,y in zip(G[i0],z)),X.constant(0))+k[t0]*v[i0]*Q
def tabla(p):
    co={}
    for x,c in p.to_dict().items(): co.setdefault(int(x[0]),{})[tuple(map(int,x[1:]))]=int(c)
    return co
def sig(co): return [1 if min(co[h].values())>0 else -1 if max(co[h].values())<0 else None for h in sorted(co)]
def deltas(n):
    """[(e, t, Delta)]: los determinantes de 2x2 Delta(a) (a = cantidad de e) de signo fijo, tomado positivo. t: reacción sobrante, o -1. En cada estado
    p'(a) = c Delta(a) det J, con c constante; por eso Delta(x), Delta(y) son buenos pesos en los certificados por conos (no_biestables4.py)."""
    o=[]
    for e in comunes(n):
        G=matriz(n,e); f=[i for i in range(3) if i!=e]; o.append((e,-1,G[f[0]][1]*G[f[1]][2]-G[f[0]][2]*G[f[1]][1]))
    for e,t in casi(n): o.append((e,t,polin(n,e,t)[0]))
    r=[]
    for e,t,De in o:
        s=sig(tabla(De))
        if s and None not in s and len(set(s))==1: r.append((e,t,De*s[0]))
    return r
def coefs(n,e):
    co={}
    for x,c in det(matriz(n,e)).to_dict().items(): co.setdefault(int(x[0]),{})[tuple(map(int,x[1:]))]=int(c)
    return co
def imposible(ps,gmax=4,tope=6000):
    """ps: polinomios q_i (dict) que se suponen > 0. Busca A_i con coeficientes >= 0, no todos nulos, y sum A_i q_i con todos los coeficientes <= 0."""
    for D_ in range(0,gmax+1):
        # monomios multiplicadores: solo los que llevan un termino positivo de un q a uno negativo de otro
        mon=set(); neg=[[e for e,c in q.items() if c<0] for q in ps]; pos=[[e for e,c in q.items() if c>0] for q in ps]
        A=[{(0,)*10} for _ in ps] if D_==0 else A2; A2=[set(a) for a in A]
        for i,q in enumerate(ps):
            for m in A[i]:
                for e in pos[i]:
                    t=tuple(x+y for x,y in zip(m,e))
                    for j in range(len(ps)):
                        for f in neg[j]:
                            w=tuple(x-y for x,y in zip(t,f)); mn=tuple(max(0,-x) for x in w)
                            if sum(mn)==0: A2[j].add(w)
                            elif sum(mn)<=1: A2[j].add(tuple(x+y for x,y in zip(w,mn))); A2[i].add(tuple(x+y for x,y in zip(m,mn)))
        A2=[{m for m in a if sum(m)<=4} for a in A2]
        cols=[(i,m) for i in range(len(ps)) for m in sorted(A2[i])]
        if len(cols)>tope: break
        idx={}; I=[];J=[];V=[]
        for j,(i,m) in enumerate(cols):
            for e,c in ps[i].items(): I.append(idx.setdefault(tuple(x+y for x,y in zip(m,e)),len(idx))); J.append(j); V.append(float(c))
        r=linprog(np.ones(len(cols)),A_ub=coo_matrix((V,(I,J))).tocsr(),b_ub=np.zeros(len(idx)),A_eq=np.ones((1,len(cols))),b_eq=[1],bounds=(0,None),method='highs-ds')
        if r.x is None: continue
        for den in (1,2,3,4,6,8,12,24,60,120,840,10**4,10**6):
            x=[Fr(float(v)/max(r.x)).limit_denominator(den) for v in r.x]; ac={}
            for j,(i,m) in enumerate(cols):
                if x[j]:
                    for e,c in ps[i].items(): t=tuple(a+b for a,b in zip(m,e)); ac[t]=ac.get(t,0)+x[j]*c
            if any(x) and max(ac.values())<=0:
                w=lcm(*[v.denominator for v in x]); return [[i,list(m),int(v*w)] for (i,m),v in zip(cols,x) if v]
    return None
def patrones(s):
    """subconjuntos de cuatro grados con signos alternos compatibles con los conocidos"""
    for h in itertools.combinations(range(len(s)),4):
        for q in (1,-1):
            p=[q,-q,q,-q]
            if all(s[a] is None or s[a]==b for a,b in zip(h,p)): yield h,p
def supuestos(co,s,h,p): return [{x:c*q for x,c in co[sorted(co)[t]].items()} for t,q in zip(h,p) if s[t] is None]
def prueba(n,e,sal=6000):
    """lista de [grados, signos, A] para cada patrón, o None"""
    co=coefs(n,e); s=signos(n,e); o=[]
    for h,p in patrones(s):
        A=imposible(supuestos(co,s,h,p),tope=sal)
        if A is None: return None
        o.append([list(h),p,A])
    return o
def vale(n,e,pr):
    if e not in comunes(n): return False
    co=coefs(n,e); s=signos(n,e); dados={(tuple(h),tuple(p)):A for h,p,A in pr}
    for h,p in patrones(s):
        q=supuestos(co,s,h,p); A=dados.get((h,tuple(p)))
        if not A or any(c<=0 or min(m)<0 for _,m,c in A): return False
        ac={}
        for i,m,c in A:
            for x,v in q[i].items(): t=tuple(a+b for a,b in zip(m,x)); ac[t]=ac.get(t,0)+c*v
        if max(ac.values())>0: return False
    return True
if __name__=="__main__":
    from cuenta import balance
    F="catalog/polinomio4.json"; L={int(l.split()[0]):tuple(map(int,l.split()[1:])) for l in open("catalog/redes4.txt")}; B={int(l.split("|")[0]) for l in open("catalog/biestables4.txt")}
    if len(sys.argv)<2:
        c=[i for i in L if comunes(L[i])]; o=[i for i in c if descarta(L[i]) is not None]
        balance('polinomio4, solo signos (redes por examinar -> descartadas como no biestables)',len(L),len(o),{'sin una especie común a los reactivos: el método no aplica':len(L)-len(c),'con especie común, pero los signos no bastan (no decide)':len(c)-len(o)})
        print("redes:",len(L),"| con especie común:",len(c),"| descartadas solo por signos:",len(o),"| biestables con especie común:",len(B&set(c)),"| biestables descartadas por error:",len(B&set(o))); assert not B&set(o)
    else:
        import os
        o=json.load(open(F)) if os.path.exists(F) else {}
        if sys.argv[1]!="comprueba":
            ids=list(map(int,open(sys.argv[1]))); ya=sum(str(i) in o for i in ids)
            for i in ids:
                for e in comunes(L[i]):
                    if str(i) not in o and (r:=prueba(L[i],e,int(os.environ.get("TOPE",6000)))) is not None: o[str(i)]=[e,r]
            sc=sum(str(i) not in o and not comunes(L[i]) for i in ids); r_=sum(str(i) not in o for i in ids)-sc; balance('polinomio4 (redes -> descartes nuevos)',len(ids),len(ids)-ya-sc-r_,{'ya estaba descartada':ya,'sin especie común: el método no aplica':sc,'no se halló identidad: sigue pendiente':r_})
            json.dump(dict(sorted(o.items(),key=lambda x:int(x[0]))),open(F,"w"),separators=(",",":"))
        mal=[i for i,(e,r) in o.items() if not vale(L[int(i)],e,r)]; print("redes descartadas por el polinomio:",len(o),"| solo por signos:",sum(not r for _,r in o.values()),"| mal:",mal,"| biestables entre ellas:",len(B&{int(i) for i in o})); assert not mal and not B&{int(i) for i in o}
