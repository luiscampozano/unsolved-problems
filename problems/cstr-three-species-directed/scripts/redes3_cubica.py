#!/usr/bin/env python3
"""Redes de tres reacciones  A -> 2A ; A+B -> (algo sin A ni B) ; tercera reacción de reactivo 2B o B+C : no son biestables.
Prueba común (la del átomo 113). Con b fijo, los estados estacionarios son lineales en (a,c): a=Na/D, c=Nc/D. Sea P(b)=D(b)·f_B(a(b),b,c(b)).
En un estado estacionario det J = P'(b), así que dos estados estables distintos dan dos raíces b1<b2 de P con P'<0. Este programa comprueba,
con álgebra exacta, para cada red:  (1) P tiene grado <= 3;  (2) det J = P'(b) en los estados estacionarios;  (3) con m = k0-dA, la ecuación de A
es a(k1 b - m) = (algo positivo);  (4) si m > 0, entonces b1,b2 > z = m/k1 y P(z) <= 0;  (5) si m <= 0, f_B(a(b),b,c(b)) = P/D decrece en b > 0.
Los balances son lineales en (a,c). Dos estados con el mismo b darían una recta de estados, donde J es singular; por eso b1 y b2 son distintos.
Conclusión. Caso (5): hay una sola raíz. Caso (4): si el coeficiente cúbico L es >= 0, P no puede bajar en sus dos raíces; si L < 0, la tercera
raíz queda entre b1 y b2 y entonces P(z) > 0, contradicción.
Uso: python3 scripts/redes3_cubica.py  -> escribe catalog/cubica3.json"""
import json,sympy as sp
from base import *
a,b,c,m=sp.symbols("a b c m"); K=sp.symbols("k0 k1 k2",positive=True); dA,dB,dC,uA,uB,uC=sp.symbols("dA dB dC uA uB uC",positive=True); mu=sp.symbols("mu",positive=True); Z=(a,b,c)
def neg(e):
    """todos los coeficientes <= 0 (variables positivas)"""
    e=sp.expand(e); return e==0 or all(q<=0 for q in sp.Poly(e,*sorted(e.free_symbols,key=str)).coeffs())
def prueba(n):
    n=sorted(n)
    if rname(n[0])!="A → 2A" or RX[n[1]][0]!=(1,1,0) or RX[n[2]][0] not in ((0,2,0),(0,1,1)): return False
    f=[u-d*z for u,d,z in zip((uA,uB,uC),(dA,dB,dC),Z)]
    for k,r in zip(K,n):
        w=k*a**RX[r][0][0]*b**RX[r][0][1]*c**RX[r][0][2]
        for i in range(3): f[i]+=D[r][i]*w
    g=[sp.expand(x.subs(K[0],m+dA)) for x in f]; M=sp.Matrix([[sp.diff(g[i],x) for x in (a,c)] for i in (0,2)]); w=sp.Matrix([g[i].subs({a:0,c:0}) for i in (0,2)]); De=sp.expand(M.det())
    assert all(sp.Poly(x,a,c).total_degree()<=1 for x in g)   # lineales en (a,c)
    t=sp.symbols("t",positive=True); assert neg(-De.subs(b,(m+K[1]*t)/K[1]).subs(m,sp.Symbol("mp",positive=True)))   # D>0 si b>m/k1>0
    s=M.adjugate()*(-w); P=sp.expand(sp.cancel(De*g[1].subs({a:s[0]/De,c:s[1]/De}))); PP=sp.Poly(P,b)          # (1)
    if PP.degree()>3: return False
    J=sp.Matrix(g).jacobian(Z); sol={uA:sp.solve(g[0],uA)[0],uB:sp.solve(g[1],uB)[0],uC:sp.solve(g[2],uC)[0]}     # u en función del estado
    if sp.expand((J.det()-sp.diff(P,b)).subs(sol,simultaneous=True))!=0: return False                             # (2)
    h=sp.expand(g[0]-a*(m-K[1]*b))
    if h.has(a) or h.has(m) or not neg(-h) or not h.subs({b:0,c:0,uA:1})>0: return False                                                          # (3)
    mp=sp.symbols("mp",positive=True); q=sp.expand(P.subs(b,mp/K[1]).subs(m,mp)*K[1]**3)
    N=sp.expand(De*sp.diff(P,b)-sp.diff(De,b)*P); D0=[sp.expand(De.subs(m,x)) for x in (-mu,0)]
    return neg(q) and all(neg(-x) and x!=0 for x in D0) and all(neg(N.subs(m,x)) for x in (-mu,0))                # (4) y (5)
if __name__=="__main__":
    L=json.load(open("catalog/redes3.json")); hechas={json.loads(l)[0] for l in open("catalog/conos3.jsonl")}|{x["id"] for x in json.load(open("catalog/biestables3.json"))}; o=[]
    from redes3_planas import inerte
    for x in L:
        if x["id"] in hechas or inerte(x["r"]) is not None: continue   # las de dos especies: redes3_planas.py
        r=prueba(x["r"]); print(x["id"],x["red"],"no biestable" if r else "-- sin prueba"); o+=[x["id"]] if r else []
    json.dump(o,open("catalog/cubica3.json","w")); print("redes con la prueba de la cúbica:",len(o),"| átomo 113:",prueba([8,46,66]))
