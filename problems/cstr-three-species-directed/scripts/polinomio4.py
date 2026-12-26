#!/usr/bin/env python3
"""Redes en que todos los reactivos de dos moléculas contienen una misma especie e. Fijado el valor a de e, los balances son lineales en las otras dos:
G(a) (1, y, z)' = 0, con G(a) de 3 x 3. Sea p(a) = det G(a). En un estado estacionario (a,y,z):
  1. p(a) = 0 y p'(a) = det J (salvo el signo, fijo, de ordenar las columnas): p' = tr(adj(G) G') y adj(G) = (1,y,z)' w', con w la primera fila de adj(G).
  2. Si det J no es 0, el núcleo de G(a) tiene dimensión uno: hay un solo estado con ese valor de a.
  3. Dos estados estables tienen det J < 0 los dos, luego valores distintos de a con p' del mismo signo, y entre ellos p tiene otra raíz: tres raíces positivas.
  4. Regla de Descartes: si, para cualesquiera constantes positivas, los coeficientes de p tienen a lo sumo dos cambios de signo, no hay tres raíces positivas.
Los signos se leen de los coeficientes de p como polinomios en k, u, d: todos los términos del mismo signo, o signo desconocido.
Uso: PYTHONPATH=scripts python3 scripts/polinomio4.py [ids.txt] -> escribe catalog/polinomio4.json con las redes descartadas (todas, o solo las del archivo)"""
import sys,json,itertools
from base import *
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
if __name__=="__main__":
    L={int(l.split()[0]):tuple(map(int,l.split()[1:])) for l in open("catalog/redes4.txt")}; ids=[int(x) for x in open(sys.argv[1])] if len(sys.argv)>1 else sorted(L)
    c=[i for i in ids if comunes(L[i])]; o={i:e for i in c for e in [descarta(L[i])] if e is not None}; B={int(l.split("|")[0]) for l in open("catalog/biestables4.txt")}
    print("redes:",len(ids),"| con especie común:",len(c),"| descartadas:",len(o),"| biestables con especie común:",len(B&set(c)),"| biestables descartadas por error:",len(B&set(o)))
    assert not B&set(o); json.dump({str(i):e for i,e in o.items()},open("catalog/polinomio4.json","w"),indent=0)
