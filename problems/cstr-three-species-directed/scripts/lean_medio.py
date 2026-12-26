#!/usr/bin/env python3
"""Pasa los certificados del criterio del punto medio (catalog/medio4.jsonl.gz) a Lean: archivos lean/CSTR3/N4_*.lean y NoFour.lean, que comprueba CSTR3/MidT.lean (cellOK).
Cambios de forma, sin cambiar la prueba: se deshacen los factores positivos que el buscador quita de S y de las formas, se pone t0 = 1 y k0 = 1 (S es homogéneo), los generadores de los cortes no se dividen
por su máximo común divisor y los cortes por el signo de Q_i se bajan por debajo de los otros. Lean no confía en nada de esto: rehace S y las formas y comprueba la identidad.
Uso: PYTHONPATH=scripts python3 scripts/lean_medio.py [carpeta de salida] [redes por archivo]"""
import sys,json,gzip
from collections import defaultdict,Counter
from fractions import Fraction
from math import gcd
import verifica_medio as v
from cuenta import balance
from verifica_medio import C,c,SIG,PER,RX
def tie(a): return tuple(map(int,a))
def pol(L): return C.from_dict({tuple(e)+(0,0,0,0):x for e,x in L}) if L else C.constant(0)
def sust(f,G):
    """t_h -> G[h] (formas lineales en t0,t1,t2)"""
    return f.compose(*G,*c[3:],ctx=C) if f!=0 else f
class Hoja:
    def __init__(z,two,h1,h2,P,G): z.two,z.h1,z.h2,z.P,z.G=two,h1,h2,P,G
def hoja(z,sg,m,V,a,b,L,ram,A):
    """identidad con S y las formas completas. Devuelve (dos, h1, h2, {(a,b,c): polinomio en t,T})"""
    if A=='0': return Hoja(False,C.constant(1),C.constant(0),{},None)
    W=[sum((V[h][i]*c[h] for h in range(3)),C.constant(0)) for i in range(3)]; w=[sg[i]*W[i] for i in range(3)]; num=a+b*c[3]; den=(1+c[3])*L*W[m]**2; e=sg[0]*sg[1]*sg[2]
    H={i:c[4+i] for i in range(4)}
    for i in range(3):
        H[4+i]=sg[i]*v.lleva(z.A[i],w,num,den); H[7+i]=2*sg[i]*v.lleva(z.U[i],w,num,den,1)
        if i in ram: H[10+i]=2*ram[i]*v.lleva(z.Q[i],w,num,den)
    red={i:v.reduce(f) for i,f in H.items()}; g={i:(H[i]//red[i] if H[i]!=0 else C.constant(1)) for i in H}
    for i in H: assert red[i]*g[i]==H[i]
    if A[0]=='H': X=[e*v.lleva(z.S,w,num,den)]; Y=[v.reduceS(X[0])]; h=[pol(A[1][0])]
    else: q0=v.lleva(z.S,w,num,den,1); q1=v.lleva(z.R,w,num,den,1); X=[e*(q0+s*W[m]*q1) for s in (1,-1)]; Y=[v.reduceS(x,False) for x in X]; h=[pol(x) for x in A[1][0]]
    gx=[]
    for x,y in zip(X,Y):
        if x==0: gx.append(C.constant(1)); continue
        q=x//y; assert q*y==x and min(v.coefs(q))>0; gx.append(q)
    T=C.constant(1)
    for q in gx: T*=q                                   # factor que se quitó de X (todo el lado derecho se multiplica por él)
    J=defaultdict(lambda:C.constant(0)); G=C.constant(1)
    for q,E,x in A[1][1]: J[tuple(q)]+=C.from_dict({tuple(E)+(0,0,0,0):x})
    pr={q:C.constant(1) for q in J}
    for q in J:
        for i in q: pr[q]*=g[i]
        G=G*pr[q]//G.gcd(pr[q])
    hh=[h[i]*G*(T//gx[i]) for i in range(len(h))]; P=defaultdict(lambda:C.constant(0))
    for q,f in J.items():
        F=f*T*(G//pr[q])
        for ex,x in F.to_dict().items():
            ex=tie(ex); ks=[r for r in range(4) for _ in range(ex[4+r])]; k=tuple(sorted(list(q)+ks)); assert len(k)==3 and x>0; P[k]+=C.from_dict({ex[:4]+(0,0,0,0):int(x)})
    N=sum((f*x for f,x in zip(hh,X)),C.constant(0))
    for (p,q,r),f in P.items(): N-=f*H[p]*H[q]*H[r]
    assert N==0 or min(v.coefs(N))>=0
    # se quita lo común a todos los coeficientes
    al=[f for f in hh+list(P.values()) if f!=0]; q=C.constant(0)
    for f in al: q=q.gcd(f)
    if q!=1 and min(v.coefs(q))>=0 and all(min(v.coefs(f//q))>=0 for f in al): hh=[f//q for f in hh]; P={k:f//q for k,f in P.items()}
    return Hoja(A[0]=='G',hh[0],hh[1] if len(hh)>1 else C.constant(0),dict(P),None)
def arbol(z,sg,m,V,ga,a,b,L,ram,A):
    """devuelve el árbol de Lean; V, generadores del certificado; ga, factor de cada uno en Lean (V_lean = ga V)"""
    if isinstance(A,list) and A[0]=='W':
        i,j=A[1]; l,r=A[2],A[3]
        if i>j: i,j=j,i; l,r=r,l
        p=[ga[i]*x+ga[j]*y for x,y in zip(V[i],V[j])]; p0=[x+y for x,y in zip(V[i],V[j])]; q=gcd(*p0); p0=tuple(x//q for x in p0); f=Fraction(max(p),max(p0)); assert ga[i]==ga[j]==1 or all(x==f*y for x,y in zip(p,p0)),(p,p0); assert all(x==f*y for x,y in zip(p,p0)); f=int(f)
        X=list(V);Y=list(V);X[i]=p0;Y[j]=p0;gx=list(ga);gy=list(ga);gx[i]=f;gy[j]=f
        return ('W',{(0,1):0,(0,2):1,(1,2):2}[i,j],arbol(z,sg,m,X,gx,a,b,L,ram,l),arbol(z,sg,m,Y,gy,a,b,L,ram,r))
    if isinstance(A,list) and A[0]=='T': return ('T',arbol(z,sg,m,V,ga,2*a,a+b,2*L,ram,A[1]),arbol(z,sg,m,V,ga,a+b,2*b,2*L,ram,A[2]))
    if isinstance(A,list) and A[0]=='Q':
        p=arbol(z,sg,m,V,ga,a,b,L,{**ram,A[1]:1},A[2]); n=arbol(z,sg,m,V,ga,a,b,L,{**ram,A[1]:-1},A[3]); return baja(A[1],p,n)
    H=hoja(z,sg,m,V,a,b,L,ram,A); H.G=[ga[h]*c[h] for h in range(3)]; return H
IJ=[(0,1),(0,2),(1,2)]; cn_=Counter()
def refina(X,k,lado):
    """el mismo árbol en una mitad de la celda"""
    if isinstance(X,Hoja):
        i,j=IJ[k]; o=[c[0],c[1],c[2]]
        if lado==0: o[j]=c[i]+c[j]
        else: o[i]=c[i]+c[j]
        return Hoja(X.two,X.h1,X.h2,X.P,[sust(f,o) for f in X.G])
    assert X[0]=='Q',"corte cruzado"; return ('Q',X[1],refina(X[2],k,lado),refina(X[3],k,lado))
def refinaT(X,lado):
    """lo mismo en una mitad del intervalo de theta w_m^2: T = T'/(2+T') en la primera (y las formas U quedan multiplicadas por 2+T'), T = 1+2T' en la segunda"""
    if not isinstance(X,Hoja): assert X[0]=='Q',"corte cruzado"; return ('Q',X[1],refinaT(X[2],lado),refinaT(X[3],lado))
    assert not X.two; gT=lambda f:max((tie(e)[3] for e in f.to_dict()),default=0)
    if lado: q=lambda f:f.compose(*c[:3],1+2*c[3],*c[4:],ctx=C) if f!=0 else f; return Hoja(False,q(X.h1),X.h2,{k:q(f) for k,f in X.P.items()},X.G)
    U=lambda k:sum(7<=x<=9 for x in k); D=max([gT(X.h1)]+[gT(f)+U(k) for k,f in X.P.items()])
    def q(f,m): return sum((C.from_dict({(*tie(e)[:3],0,0,0,0,0):int(x)})*c[3]**tie(e)[3]*(2+c[3])**(m-tie(e)[3]) for e,x in f.to_dict().items()),C.constant(0))
    return Hoja(False,q(X.h1,D),X.h2,{k:q(f,D-U(k)) for k,f in X.P.items()},X.G)
def baja(i,p,n):
    for x,y,o in ((p,n,0),(n,p,1)):
        if isinstance(x,tuple) and x[0] in 'WT':
            if x[0]=='T':
                cn_['cortes Q bajados de un corte T']+=1; q=[]
                for lado in (0,1): a,b=x[1+lado],refinaT(y,lado); q.append(baja(i,a,b) if o==0 else baja(i,b,a))
                return ('T',q[0],q[1])
            cn_['cortes Q bajados']+=1; q=[]
            for lado in (0,1): a,b=x[2+lado],refina(y,x[1],lado); q.append(baja(i,a,b) if o==0 else baja(i,b,a))
            return ('W',x[1],q[0],q[1])
    return ('Q',i,p,n)
# ---- cotas de grado y de norma, iguales a las que calcula Lean (MidR.lean)
class B:
    __slots__=('d','M')
    def __init__(z,d,M): z.d,z.M=d,M
    def __add__(x,y): return B(tuple(map(max,x.d,y.d)),x.M+y.M)
    def __mul__(x,y): return B(tuple(map(int.__add__,x.d,y.d)),x.M*y.M)
Z6=(0,)*6; con=lambda x:B(Z6,abs(x)); var=lambda i:B(tuple(int(j==i) for j in range(6)),1)
def suma(L):
    o=con(0)
    for x in L: o=o+x
    return o
def d3(N,p,q,s): return N[p,0,0]*(N[q,1,1]*N[s,2,2]+con(1)*(N[q,1,2]*N[s,2,1]))+N[p,0,1]*(N[q,1,2]*N[s,2,0]+con(1)*(N[q,1,0]*N[s,2,2]))+N[p,0,2]*(N[q,1,0]*N[s,2,1]+con(1)*(N[q,1,1]*N[s,2,0]))
def cotas(n,V,m,a,b,L,ram,H):
    w=[con(V[0][i])+(con(V[1][i])*var(0)+con(V[2][i])*var(1)) for i in range(3)]; k=[con(1),var(3),var(4),var(5)]; den=((con(1)+var(2))*con(L))*(w[m]*w[m]); num=con(a)+con(b)*var(2); at=[RX[r][0] for r in n]; dl=[[RX[r][1][i]-RX[r][0][i] for i in range(3)] for r in n]; R4=range(4); R3=range(3)
    J={(i,j):suma(con(at[r][j]*dl[r][i])*k[r] for r in R4) for i in R3 for j in R3}; N={(i,j):suma((con(dl[r][i])*k[r])*suma(con(at[r][j]*(at[r][l]-(j==l)))*w[l] for l in R3) for r in R4) for i in R3 for j in R3}; F=[suma(con(dl[r][i])*k[r] for r in R4) for i in R3]
    A=[suma(J[i,j]*w[j] for j in R3) for i in R3]; Q=[suma(N[i,j]*w[j] for j in R3) for i in R3]; PP={}
    for i in R3:
        for j in R3: PP[0,i,j]=w[i]*J[i,j]+(con(1)*A[i] if i==j else con(0)); PP[1,i,j]=w[i]*N[i,j]
    S=d3(PP,0,1,1)+d3(PP,1,0,1)+d3(PP,1,1,0); T=k+A+[con(2)*(den*A[i])+con(1)*(w[i]*(con(2)*(den*F[i])+num*Q[i])) for i in R3]+[con(ram.get(i,0))*Q[i] for i in R3]
    if H.two: R=den*(d3(PP,1,0,0)+d3(PP,0,1,0)+d3(PP,0,0,1))+num*d3(PP,1,1,1); X=[den*S+w[m]*R]*2
    else: X=[S,con(0)]
    def lp(L):
        o=con(0)
        for x,*e in reversed(L): o=B(tuple(e)+(0,0,0),x)+o
        return o
    s=con(0)
    for x,L2 in H.pr:
        u=con(0)
        for y,L1 in L2:
            q=con(0)
            for zz,L0 in L1: q=lp(L0)*T[zz]+q
            u=q*T[y]+u
        s=u*T[x]+s
    t=(lp(H.t1)*X[0]+lp(H.t2)*X[1])+s

    return t

def terminos(f,G):
    """con la sustitución de t y t0 = 1: lista (coeficiente, grado en t1, t2, T)"""
    f=sust(f,G); o=defaultdict(int)
    if f!=0:
        for e,x in f.to_dict().items(): e=tie(e); o[e[1:4]]+=int(x)
    return [(x,*e) for e,x in sorted(o.items())]
est=Counter()
def cierra(T,n,V,m,a,b,L,ram):
    if isinstance(T,tuple):
        if T[0]=='W':
            i,j=IJ[T[1]]; p=tuple(x+y for x,y in zip(V[i],V[j])); X=list(V);Y=list(V);X[i]=p;Y[j]=p; return f"(.W {T[1]} {cierra(T[2],n,X,m,a,b,L,ram)} {cierra(T[3],n,Y,m,a,b,L,ram)})"
        if T[0]=='T': return f"(.T {cierra(T[1],n,V,m,2*a,a+b,2*L,ram)} {cierra(T[2],n,V,m,a+b,2*b,2*L,ram)})"
        return f"(.Q {T[1]} {cierra(T[2],n,V,m,a,b,L,{**ram,T[1]:1})} {cierra(T[3],n,V,m,a,b,L,{**ram,T[1]:-1})})"
    H=T; H.t1=terminos(H.h1,H.G) if H.G else [(1,0,0,0)]; H.t2=terminos(H.h2,H.G) if H.two else []; D=defaultdict(lambda:defaultdict(list))
    for (x,y,z),f in sorted(H.P.items()): D[z][y].append((x,terminos(f,H.G)))
    H.pr=[(z,[(y,L1) for y,L1 in sorted(E.items())]) for z,E in sorted(D.items())]
    t=cotas(n,V,m,a,b,L,ram,H); bit=max(t.M.bit_length(),8); r=[x+1 for x in t.d]; est['hojas']+=1; est['términos']+=sum(len(L0) for _,L2 in H.pr for _,L1 in L2 for _,L0 in L1)+len(H.t1)+len(H.t2); sz=bit
    for x in r: sz*=x
    est['bits']+=sz; est['máx bits']=max(est['máx bits'],sz); est['máx bit']=max(est['máx bit'],bit)
    s=lambda L:str([tuple(x) for x in L]).replace(' ','')
    return f"(.H ⟨{r[0]},{r[1]},{r[2]},{r[3]},{r[4]},{bit}⟩ {str(H.two).lower()} {s(H.t1)} {s(H.t2)} {str(H.pr).replace(' ','')})"
def main():
    out=sys.argv[1] if len(sys.argv)>1 else 'lean/CSTR3'; por=int(sys.argv[2]) if len(sys.argv)>2 else 2; T=defaultdict(dict); red={}
    for l in gzip.open('catalog/medio4.jsonl.gz','rt'): i,n,o,p,A=json.loads(l); T[i][o,p]=A; red[i]=n
    solo=sys.argv[3].split(',') if len(sys.argv)>3 else None; ids=[i for i in sorted(T) if not solo or str(i) in solo]; G=[ids[i:i+por] for i in range(0,len(ids),por)]
    for f,g in enumerate(G):
        s=["import CSTR3.MidC","","/-! # Certificates of the midpoint criterion (generated by scripts/lean_medio.py) -/","","set_option maxRecDepth 1000000","set_option maxHeartbeats 0","","namespace CSTR3.Mid","","open KB",""]
        for i in g:
            n=red[i]; z=v.Red(n); assert len(T[i])==24; s.append(f"/-- Network {i} of `catalog/redes4.txt`. -/\ndef n{i} : List ℕ := {n}")
            for (o,p),A in sorted(T[i].items()):
                q=PER[p]; V=[(1,1,1),tuple(int(x!=q[0]) for x in range(3)),tuple(int(x==q[2]) for x in range(3))]; t=arbol(z,SIG[o],q[2],V,[1,1,1],0,1,1,{},A); est['celdas']+=1
                s.append(f"theorem n{i}_{o}{p} : cellOK n{i} {o} {p} {cierra(t,n,V,q[2],0,1,1,{})} = true := by decide +kernel")
            s.append(f"theorem n{i}_nb : ¬ Bistable (netL n{i}) := by\n  refine not_bistable_mid (by decide +kernel) fun o ho p hp => ?_\n  interval_cases o <;> interval_cases p\n"+"\n".join(f"  · exact ⟨_, n{i}_{o}{p}⟩" for o in range(4) for p in range(6)))
        s+=["","end CSTR3.Mid",""]; open(f"{out}/N4_{f:02d}.lean","w").write("\n".join(s))
    if not solo:
        s=["import CSTR3.Three"]+[f"import CSTR3.N4_{f:02d}" for f in range(len(G))]+["","/-!","# The 67 networks with four reactions excluded by the midpoint criterion (generated by scripts/lean_medio.py)","",
           "This is only a part of the negative half for four reactions: the other excluded networks are checked by programs outside Lean.","-/","","namespace CSTR3","","open Mid KB","",
           "/-- The networks of `catalog/redes_medio4.txt`. -/","def mid4 : List (List ℕ) := ["+", ".join(f"n{i}" for i in ids)+"]","",f"theorem mid4_count : mid4.length = {len(ids)} := by decide +kernel","",
           "/-- **None of them is bistable**, whatever the order of the species. -/","theorem not_bistable_mid4 : ∀ L ∈ mid4, ∀ s : Equiv.Perm (Fin 3), ¬ Bistable ((netL L).image (pmr s)) := by","  intro L hL s","  refine nb_perm ?_ s","  revert L",
           "  simp only [mid4, List.forall_mem_cons]","  exact ⟨"+", ".join(f"n{i}_nb" for i in ids)+", fun _ h => by simp at h⟩","","end CSTR3",""]; open(f"{out}/NoFour.lean","w").write("\n".join(s))
    balance("lean_medio (redes con certificado -> redes en Lean)",len(T),len(ids),{"no pedidas en la línea de órdenes":len(T)-len(ids)}); balance("lean_medio (celdas -> teoremas de celda)",sum(map(len,T.values())),est['celdas'],{"de redes no pedidas":sum(len(T[i]) for i in T if i not in ids)})
    print("redes",len(ids),"| archivos",len(G),"|",dict(est),dict(cn_))
if __name__=="__main__": main()
