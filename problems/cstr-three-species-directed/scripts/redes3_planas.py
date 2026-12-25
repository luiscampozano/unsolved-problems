#!/usr/bin/env python3
"""Las 75 redes de tres reacciones (catalog/redes3.json) en las que una especie no participa: son redes de dos especies, y los certificados por
conos no sirven para ellas (la especie ausente tiene siempre cociente 1). Cada una se decide aquí de una de estas tres formas, con aritmética exacta:
 biestable : ejemplo con fracciones en catalog/biestables3.json (lo comprueba biestables3.py);
 plana     : si x, y son estacionarios y v=y-x, el campo cuadrático cumple (J(x)+J(y))v=0; con dos especies eso da
             det J(x)+det J(y) = det(J(y)-J(x))/2.  Además J(y)-J(x)=sum k_r D_r g_r^T sobre las reacciones bimoleculares, con
             g(2A)=(2v1,0), g(A+B)=(v2,v1), g(2B)=(0,2v2), así que det(J(y)-J(x))=sum k_r k_s det(D_r,D_s) det(g_r,g_s) sobre pares, donde
             det(g_2A,g_AB)=2v1^2, det(g_AB,g_2B)=2v2^2, det(g_2A,g_2B)=4v1v2. Si esa suma es <= 0 no puede haber dos estados con det J > 0;
 cubica    : la prueba de redes3_cubica.py.
Uso: python3 scripts/redes3_planas.py          -> decide las 75 y escribe catalog/planas3.json
     python3 scripts/redes3_planas.py candidatos.json  -> además certifica candidatos numéricos [[id,especies,margen,puntos,[log l1,log l2,log k2,log k3]],...]"""
import json,sys,math
from fractions import Fraction as F
from base import *
def inerte(n):
    e=[j for j in range(3) if not any(D[r][j] or RX[r][0][j] for r in n)]; return e[0] if len(e)==1 else None
def signo_plano(n):
    """True si det(J(y)-J(x)) <= 0 siempre"""
    c=inerte(n); A,B=[j for j in range(3) if j!=c]; b=[r for r in n if sum(RX[r][0])==2]; orden=lambda r:RX[r][0][B]   # 2A:0, A+B:1, 2B:2
    for i,r in enumerate(b):
        for s in b[i+1:]:
            p,q=(r,s) if orden(r)<orden(s) else (s,r)
            if orden(p)==orden(q): continue
            t=D[p][A]*D[q][B]-D[p][B]*D[q][A]
            if t>0 or (t and orden(q)-orden(p)==2): return False
    return True
def testigo(n,p):
    from biestables import hurwitz,m
    c=inerte(n); E=[j for j in range(3) if j!=c]
    for dg in (2,3,4,6,9,12):
        q=lambda x:F(f"{math.exp(x):.{dg}g}"); l=[F(1)]*3; l[E[0]],l[E[1]]=q(p[0]),q(p[1]); k=[F(1),q(p[2]),q(p[3])]; u=[F(1)]*3; d=[F(1)]*3
        if 1 in (l[E[0]],l[E[1]]): continue
        for i in E:
            f1=sum(kk*D[r][i] for kk,r in zip(k,n)); f2=sum(kk*D[r][i]*m(l,RX[r][0]) for kk,r in zip(k,n)); d[i]=(f2-f1)/(l[i]-1); u[i]=d[i]-f1
        if min(u+d+k+l)>0 and hurwitz(n,k,d,[F(1)]*3) and hurwitz(n,k,d,l): return {a:[str(x) for x in v] for a,v in (("y",l),("k",k),("u",u),("d",d))}
def decide(n,biest):
    from redes3_cubica import prueba
    return "biestable" if biest else "plana" if signo_plano(n) else "cubica" if prueba(n) else None
if __name__=="__main__":
    L={x["id"]:x for x in json.load(open("catalog/redes3.json"))}; fb="catalog/biestables3.json"; T={b["id"]:b for b in json.load(open(fb))}
    P=[i for i in sorted(L) if inerte(L[i]["r"]) is not None]
    if len(sys.argv)>1:
        for i,_,mar,_,p in json.load(open(sys.argv[1])):
            if mar<=1e-9 or i in T: continue
            w=testigo(L[i]["r"],p)
            if w: T[i]={"id":i,"red":L[i]["red"],**w}
            else: print("sin testigo exacto:",i,L[i]["red"])
        json.dump([T[i] for i in sorted(T)],open(fb,"w"),ensure_ascii=False,indent=0)
    R={i:decide(L[i]["r"],i in T) for i in P}; json.dump({str(i):R[i] for i in P},open("catalog/planas3.json","w"),indent=0)
    from collections import Counter
    print("redes de dos especies:",len(P),dict(Counter(map(str,R.values()))),"| sin decidir:",[i for i in P if not R[i]])
