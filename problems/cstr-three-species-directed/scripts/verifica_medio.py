#!/usr/bin/env python3
"""Comprueba, con enteros y sin nada en común con punto_medio.py salvo las tablas de reacciones, los certificados del criterio del punto medio (docs/METODO-PUNTO-MEDIO.md).
Todo se rehace desde la definición: estados x = 1 - s w, y = 1 + s w; d_i sale de restar los balances de x e y; u_i, del balance de y, y se comprueba que también cumple el de x;
S, de sumar det(J(x)-D) + det(J(y)-D) como polinomio en s, w, k. Un certificado vale si h S - suma c·m·H H H tiene todos los coeficientes >= 0 y h es no nulo con coeficientes >= 0.
Se rechaza toda red con una especie autónoma (excepción de KB.uncoincide, Lean). Además se comprueba que las celdas cubren todo: 4 octantes x 6 órdenes por red, y en cada corte las dos mitades.
Uso: PYTHONPATH=scripts python3 scripts/verifica_medio.py certificados.jsonl[.gz] [redes.txt] [parte partes]     (si se da redes.txt, exige que todas estén completas)"""
import sys,json,gzip
from collections import defaultdict,Counter
from fractions import Fraction
from math import gcd
from flint import fmpz_mpoly_ctx
from base import RX
from cuenta import balance
R=fmpz_mpoly_ctx.get(['w0','w1','w2','s','k0','k1','k2','k3'],'lex'); g=R.gens(); w,s,k=g[:3],g[3],g[4:]
C=fmpz_mpoly_ctx.get(['t0','t1','t2','T','k0','k1','k2','k3'],'lex'); c=C.gens()
SIG=[(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1)]; PER=[(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]
def der(f,j):
    o={}
    for e,x in f.items():
        if e[j]: q=list(e); q[j]-=1; o[tuple(q)]=o.get(tuple(q),0)+x*e[j]
    return o
def autonoma(n):
    """especies que solo cambian por reacciones en que no entra ninguna otra (o que no cambian): ahí los dos estados pueden coincidir y el criterio no dice nada"""
    return [e for e in range(3) if all(RX[r][0][e]==RX[r][1][e] or all(RX[r][0][j]==0 for j in range(3) if j!=e) for r in n)]
class Red:
    """polinomios de la red, en w, s, k (w con signo)"""
    def __init__(z,n):
        z.n=n; F=[]                       # F[i]: {exponente del estado: polinomio en k}
        for i in range(3):
            f=defaultdict(lambda:R.constant(0))
            for q,r in enumerate(n):
                a,b=RX[r]
                if b[i]!=a[i]: f[tuple(a)]+=(b[i]-a[i])*k[q]
            F.append(dict(f))
        def en(f,v):
            o=R.constant(0)
            for e,x in f.items(): o+=x*v[0]**e[0]*v[1]**e[1]*v[2]**e[2]
            return o
        y=[1+s*w[i] for i in range(3)]; x=[1-s*w[i] for i in range(3)]; fy=[en(f,y) for f in F]; fx=[en(f,x) for f in F]
        z.A=[]; z.U=[]                    # A_i = d_i w_i ; U_i = u_i w_i
        for i in range(3):
            a=fy[i]-fx[i]; b=a//(2*s); assert b*2*s==a and all(e[3]==0 for e in b.to_dict()); z.A.append(b); u=b*y[i]-w[i]*fy[i]; assert u==b*x[i]-w[i]*fx[i]; z.U.append(u)
        tot=R.constant(0); dif=R.constant(0)
        for sg_,v in ((-1,x),(1,y)):
            M=[[w[i]*en(der(F[i],j),v)-(z.A[i] if i==j else 0) for j in range(3)] for i in range(3)]
            dt=M[0][0]*M[1][1]*M[2][2]+M[0][1]*M[1][2]*M[2][0]+M[0][2]*M[1][0]*M[2][1]-M[0][2]*M[1][1]*M[2][0]-M[0][1]*M[1][0]*M[2][2]-M[0][0]*M[1][2]*M[2][1]; tot+=dt; dif+=sg_*dt
        z.S=tot//(2*s*s); assert z.S*2*s*s==tot and all(e[3]==0 for e in z.S.to_dict())      # det(x)+det(y), por w0 w1 w2, = 2 s^2 S
        z.R=dif//(2*s); assert z.R*2*s==dif and all(e[3]%2==0 for e in z.R.to_dict())       # det(y) = s R + s^2 S, det(x) = -s R + s^2 S (por w0 w1 w2)
        z.Q=[]
        for i in range(3):
            f=R.constant(0)
            for q,r in enumerate(n):
                a,b=RX[r]
                if sum(a)==2: m=[j for j in range(3) for _ in range(a[j])]; f+=(b[i]-a[i])*k[q]*w[m[0]]*w[m[1]]
            z.Q.append(f)
def lleva(f,W,num,den,mm=None):
    """sustituye w_i = W_i(t), s^2 = num/den y quita el denominador (positivo)"""
    d=f.to_dict(); m=max([e[3] for e in d],default=0); assert all(e[3]%2==0 for e in d); m//=2; m=m if mm is None else mm; o=C.constant(0); P={}
    for e,x in d.items():
        q=tuple(map(int,e[:4]))
        if q not in P: P[q]=W[0]**q[0]*W[1]**q[1]*W[2]**q[2]*num**(q[3]//2)*den**(m-q[3]//2)
        o+=int(x)*P[q]*C.from_dict({(0,0,0,0)+tuple(map(int,e[4:])):1})
    return o
def coefs(f): return [int(x) for x in f.to_dict().values()]
def reduce(f):
    """quita el contenido entero y las potencias de t0,t1,t2,T (positivas)"""
    if f==0: return f
    E=[tuple(map(int,e)) for e in f.to_dict()]; q=C.constant(gcd(*coefs(f)))
    for h in range(4): q*=c[h]**min(e[h] for e in E)
    return f//q
def reduceS(f,conk=True):
    """quita además el factor común en t, T si tiene todos los coeficientes del mismo signo (se toma positivo) y las potencias de k"""
    if f==0: return f
    B=defaultdict(dict)
    for e,x in f.to_dict().items(): e=tuple(map(int,e)); B[e[4:]][e[:4]+(0,0,0,0)]=int(x)
    q=C.constant(0)
    for b in B.values(): q=q.gcd(C.from_dict(b))
    v=coefs(q)
    if max(v)<0: q=-q
    elif min(v)<0: q=C.constant(1)
    f=f//q
    if conk:
        for h in range(4): f=f//c[4+h]**min(e[h] for e in B)
    return f
def arbol(z,sg,m,V,al,be,ram,A,cu):
    """recorre el árbol; lanza AssertionError si algo no cuadra"""
    if isinstance(A,list) and A[0]=='W':
        i,j=A[1]; assert i!=j and {i,j}<={0,1,2} and len(A)==4; p=[a+b for a,b in zip(V[i],V[j])]; q=gcd(*p); p=tuple(a//q for a in p); X=list(V);Y=list(V); X[i]=p; Y[j]=p
        arbol(z,sg,m,X,al,be,ram,A[2],cu); arbol(z,sg,m,Y,al,be,ram,A[3],cu); cu['cortes']+=1; return
    if isinstance(A,list) and A[0]=='T': assert len(A)==3; h=(al+be)/2; arbol(z,sg,m,V,al,h,ram,A[1],cu); arbol(z,sg,m,V,h,be,ram,A[2],cu); cu['cortes']+=1; return
    if isinstance(A,list) and A[0]=='Q': assert len(A)==4 and A[1] in (0,1,2) and A[1] not in ram; arbol(z,sg,m,V,al,be,{**ram,A[1]:1},A[2],cu); arbol(z,sg,m,V,al,be,{**ram,A[1]:-1},A[3],cu); cu['cortes']+=1; return
    assert 0<=al<be<=1; W=[sum((V[h][i]*c[h] for h in range(3)),C.constant(0)) for i in range(3)]
    for i in range(3): assert coefs(W[m]-W[i])==[] or min(coefs(W[m]-W[i]))>=0          # w_m es la mayor, luego theta w_m^2 recorre (0,1)
    w_=[sg[i]*W[i] for i in range(3)]; L=al.denominator*be.denominator; num=int(al*L)+int(be*L)*c[3]; den=(1+c[3])*L*W[m]**2; S=reduceS(sg[0]*sg[1]*sg[2]*lleva(z.S,w_,num,den))
    if A=='0': assert S==0; cu['S nulo']+=1; return
    assert A[0] in ('H','G') and len(A)==2; H={i:c[4+i] for i in range(4)}
    for i in range(3):
        H[4+i]=reduce(sg[i]*lleva(z.A[i],w_,num,den)); H[7+i]=reduce(sg[i]*lleva(z.U[i],w_,num,den))
        if i in ram: H[10+i]=ram[i]*reduce(lleva(z.Q[i],w_,num,den))
    h,P=A[1]
    if A[0]=='G':          # si los dos determinantes son negativos, S < -|R|/s < -w_m |R|, luego S + w_m R y S - w_m R son negativos
        e_=sg[0]*sg[1]*sg[2]; a=lleva(z.S,w_,num,den,1); b=lleva(z.R,w_,num,den,1); G=[reduceS(e_*(a+q*W[m]*b),False) for q in (1,-1)]; assert len(h)==2; hh=h[0]+h[1]
    else: G=[S]; hh=h; h=[h]
    assert hh and all(x>0 for _,x in hh) and all(x>0 for *_,x in P) and all(min(e)>=0 for e,_ in hh) and all(min(e)>=0 for _,e,_ in P)
    N=sum((f*C.from_dict({tuple(e)+(0,0,0,0):x for e,x in q}) for f,q in zip(G,h) if q),C.constant(0)); J=defaultdict(dict)
    for q,e,x in P: e=tuple(e)+(0,0,0,0); J[tuple(q)][e]=J[tuple(q)].get(e,0)+x
    for q,d in J.items():
        f=C.from_dict(d)
        for i in q: f*=H[i]
        N-=f
    assert N==0 or min(coefs(N))>=0; cu['identidades'+(' con dos pesos' if A[0]=='G' else '')]+=1; cu['productos']+=len(P)
def celda(z,o,p,A,cu):
    q=PER[p]; arbol(z,SIG[o],q[2],[(1,1,1),tuple(int(i!=q[0]) for i in range(3)),tuple(int(i==q[2]) for i in range(3))],Fraction(0),Fraction(1),{},A,cu)
def main():
    F=sys.argv[1]; pa,ps=(int(sys.argv[3]),int(sys.argv[4])) if len(sys.argv)>4 else (0,1); T=[json.loads(l) for l in (gzip.open(F,'rt') if F.endswith('.gz') else open(F))]; ids=sorted({t[0] for t in T}); mios=set(ids[pa::ps]); cu=Counter(); hay=defaultdict(set); red={}; mal=0; Z={}; ley=0
    for i,n,o,p,A in T:
        if i not in mios: continue
        ley+=1
        if i not in Z: Z.clear(); Z[i]=Red(n); red.setdefault(i,n)
        try: assert red[i]==n and not autonoma(n),'red distinta o con especie autónoma'; celda(Z[i],o,p,A,cu); hay[i].add((o,p))
        except (AssertionError,KeyError,ZeroDivisionError) as e: mal+=1; print("MAL",i,o,p,repr(e)[:100])
    com=[i for i in mios if len(hay[i])==24]; print(f"verifica_medio, parte {pa} de {ps}: celdas leídas {ley} | correctas {ley-mal} | mal {mal} | redes completas (24 celdas) {len(com)} de {len(mios)} | {dict(cu)}")
    balance("verifica_medio (celdas del archivo -> correctas)",len(T),ley-mal,{"mal":mal,"de otra parte":len(T)-ley}); balance("verifica_medio (redes de esta parte -> con las 24 celdas)",len(mios),len(com),{"incompletas":len(mios)-len(com)})
    if len(sys.argv)>2 and sys.argv[2]!='-':
        N={int(l.split()[0]):list(map(int,l.split()[1:])) for l in open(sys.argv[2]) if l.strip()}; q=[i for i in sorted(N)[pa::ps]] if ps==1 else [i for i in N if i in mios]; f=[i for i in q if i not in com or red[i]!=N[i]]; print(f"redes pedidas {len(q)} | probadas {len(q)-len(f)} | faltan {len(f)}: {f[:80]}"); mal+=len(f)
    sys.exit(1 if mal else 0)
if __name__=="__main__": main()
