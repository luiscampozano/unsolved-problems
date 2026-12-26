#!/usr/bin/env python3
"""Verifica, solo con enteros, los certificados de catalog/conos.jsonl: los átomos de la lista no son biestables. 
Es un segundo control: los mismos certificados se comprueban en Lean (lean/CSTR3/C*.lean).
No busca nada y no usa el programa que los produjo (no_biestables_conos.py), sino solo base.py, los átomos y los pesos.

Qué se verifica. Sean x=(1,1,1), y=l, v_i=l_i-1, s_i=signo(v_i), y (paper, ecuación 2) A_i=d_i v_i, B_i=u_i v_i. En un cono abierto de l, con k>0,
son positivas las n+6 formas lineales en k:   k_r,  s_i A_i,  s_i B_i.   Si los dos estados son estables, F = det J(x)+det J(y) < 0.
Un certificado da n+1 de esas formas, c_0..c_n, y se comprueba con ellas (relajación) una de dos cosas:
  inf: la relación  sum a_j c_j = 0  (a_j = menores) tiene todos los a_j del mismo signo en el cono, alguno no nulo: no hay puntos;
  ok : los k con c_j >= 0 son combinación no negativa de los vectores g_ij (a_i>0>a_j, las demás c nulas) y g_z (a_z=0), y todos los
       coeficientes de F(sum m_p g_p) en los m_p son >= 0 en el cono: F >= 0.
El signo de un polinomio en l se decide por factores: con l_i = X^. Y^. Z^., X=1+p, Y=1+q, Z=1+r todos los coeficientes de un factor tienen
el mismo signo, o el signo es una hipótesis del caso (el árbol de casos cubre los dos signos; los puntos donde el factor vale 0 son límite de
otros), o se deduce de las hipótesis con una identidad  h·f = sum M_t (q_t f_t) + N, con h, M_t, N de coeficientes >= 0 en p,q,r.
Uso: python3 scripts/verifica_conos.py [procesos [certificados.jsonl [redes.json]]]"""
import json,sys,itertools
from math import comb
from functools import lru_cache
from flint import fmpz_mpoly_ctx,Ordering
from base import *
W=json.load(open("catalog/pesos.json")); EST=W["estratos"]; PESOS=[[sum(1<<r for r in w["S"]) for w in W["pesos"] if w["region"]==k] for k in range(20)]
NM=20; Q_=fmpz_mpoly_ctx.get(["l0","l1","l2"]+["m%d"%i for i in range(NM)],Ordering.lex); G=Q_.gens(); L,Mg=G[:3],G[3:]
cte=Q_.constant
def det(M):
    if not M: return cte(1)
    return sum((M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]])*(-1)**j for j in range(len(M)) if M[0][j]!=0),cte(0))
def mono(a): return L[0]**a[0]*L[1]**a[1]*L[2]**a[2]
@lru_cache(None)
def pqr(it,k):
    """coeficientes en p,q,r tras sustituir y quitar el monomio común en X,Y,Z"""
    R=EST[k]; g={}
    for e,c in it:
        x=tuple(sum(R[h][i]*e[i] for i in range(3)) for h in range(3)); g[x]=g.get(x,0)+c
    mn=[min(x[h] for x in g) for h in range(3)]; o={}
    for x,c in g.items():
        x=[x[h]-mn[h] for h in range(3)]
        for a in range(x[0]+1):
            for b in range(x[1]+1):
                for d in range(x[2]+1): o[a,b,d]=o.get((a,b,d),0)+c*comb(x[0],a)*comb(x[1],b)*comb(x[2],d)
    return {e:c for e,c in o.items() if c}
@lru_cache(None)
def sg_directo(it,k):
    v=pqr(it,k).values(); return 1 if min(v)>0 else -1 if max(v)<0 else None
FAC={}
def factores(f):
    s=str(f)
    if s not in FAC:
        c,fs=f.factor(); p=c*cte(1)
        for g,m in fs: p=p*g**m
        assert p==f; FAC[s]=(1 if int(c)>0 else -1,[(tuple(sorted((tuple(map(int,e))[:3],int(x)) for e,x in g.to_dict().items())),m) for g,m in fs])
    return FAC[s]
def signo(f,k,hip):
    if f==0: return 0
    s,fs=factores(f)
    for it,m in fs:
        if m%2==0: continue
        q=sg_directo(it,k) or hip.get(it); assert q in (1,-1),"signo sin justificar"; s*=q
    return s
def por(a,b):
    o={}
    for e,c in a.items():
        for f,d in b.items(): g=tuple(x+y for x,y in zip(e,f)); o[g]=o.get(g,0)+c*d
    return o
def deduce(f,q,pr,hip,k):
    """pr=[h,[M_t]]: comprueba h·(q f) - sum M_t (q_t f_t) >= 0 coeficiente a coeficiente, h no nulo; hip en el mismo orden"""
    h,Ms=[{tuple(e):int(c) for e,c in pr[0]},[{tuple(e):int(c) for e,c in M} for M in pr[1]]]
    assert h and all(c>0 for c in h.values()) and all(c>0 for M in Ms for c in M.values()) and len(Ms)==len(hip)
    o={e:q*c for e,c in por(h,pqr(f,k)).items()}
    for M,(t,qt) in zip(Ms,hip.items()):
        for e,c in por(M,pqr(t,k)).items(): o[e]=o.get(e,0)-qt*c
    assert min(o.values())>=0,"deducción incorrecta"
def datos(n):
    m=len(n); K=[[cte(int(i==j)) for j in range(m)] for i in range(m)]; H=list(K)
    H+=[[(mono(RX[r][0])-1)*D[r][i] for r in n] for i in range(3)]+[[(mono(RX[r][0])-L[i])*D[r][i] for r in n] for i in range(3)]
    # filas i multiplicadas por v_i: v_i J(x)_ij y v_i J(y)_ij, lineales en k
    J=[[[[cte(0)]*m for _ in range(3)] for _ in range(3)] for _ in range(2)]
    for t,r in enumerate(n):
        a=RX[r][0]
        for i in range(3):
            for j in range(3):
                e=list(a); e[j]-=1; dx=cte(a[j]); dy=a[j]*mono(e) if a[j] else cte(0)
                for w,z in ((0,dx),(1,dy)): J[w][i][j][t]=z*D[r][i]*(L[i]-1)-(H[m+i][t] if i==j else 0)
    return m,H,J,n
def pd(a,b): 
    o={}
    for x,c in a.items():
        for y,d in b.items(): z=tuple(sorted(x+y)); o[z]=o.get(z,0)+c*d
    return o
def md(a,b,q=1):
    o=dict(a)
    for x,c in b.items(): o[x]=o.get(x,0)+q*c
    return {x:c for x,c in o.items() if c}
def lista_delta(n):
    """los pesos Delta: para una especie e y a lo sumo una reacción t cuyo reactivo tiene dos moléculas distintas de e, los balances (sin t, combinando filas) son
    lineales en las otras dos especies; Delta es el determinante 2x2 de sus coeficientes. Solo cuentan los que tienen todos los términos del mismo signo."""
    c0=[];c1=[]
    for e in range(3):
        T=[t for t,r in enumerate(n) if sum(RX[r][0])-RX[r][0][e]>=2]; o=[j for j in range(3) if j!=e]
        if len(T)>1: continue
        F=[]
        for i in range(3):   # coeficiente de z_j en el balance i: polinomio (diccionario de monomios) en a, d_i, k_t
            f=[]
            for j in o:
                q={("d%d"%i,):-1} if i==j else {}
                for t,r in enumerate(n):
                    if t not in T and RX[r][0][j]==1 and D[r][i]: q=md(q,{("k%d"%t,)+("a",)*RX[r][0][e]:D[r][i]})
                f.append(q)
            F.append(f)
        if T: v=D[n[T[0]]]; i0=sorted((abs(v[i]),i) for i in range(3) if v[i])[0][1]
        else: v=(0,0,0); i0=e
        fi=[i for i in range(3) if i!=i0]; c=v[i0] if T else 1
        G=[[md({x:c*y for x,y in F[i][q].items()},F[i0][q],-v[i]) for q in (0,1)] for i in fi]
        De=md(pd(G[0][0],G[1][1]),pd(G[0][1],G[1][0]),-1); sg_={y>0 for y in De.values()}
        if len(sg_)==1: (c1 if T else c0).append((e,tuple(o),i0,fi,c,v,T,1 if True in sg_ else -1))
    return c0+c1
def valor_delta(da,X,x,z):
    """Delta en a=z, multiplicado por v_i v_i' (v_i0)^2: filas del balance por v_i = l_i-1, con d_i v_i = A_i"""
    m,H,J,n=da; e,o,i0,fi,c,v,T,q0=x; F=[]
    for i in range(3):
        f=[]
        for j in o:
            q=cte(0)
            for t,r in enumerate(n):
                if i==j: q=q-X[t]*H[m+i][t]
                if t not in T and RX[r][0][j]==1 and D[r][i]: q=q+X[t]*(D[r][i]*(L[i]-1))*z**RX[r][0][e]
            f.append(q)
        F.append(f)
    if T: G=[[F[i][q]*(L[i0]-1)*c-F[i0][q]*(L[i]-1)*v[i] for q in (0,1)] for i in fi]
    else: G=[F[i] for i in fi]
    return (G[0][0]*G[1][1]-G[0][1]*G[1][0])*q0
def con_pesos(da,k,w,X,dt):
    """P det J(x)+Q det J(y) por v0 v1 v2 y otro factor positivo, con k=X. w=(e0,e1,e2,c): si c<0, P=l^e y Q=1 (c=-2: P=1 y Q=0; c=-3: P=0 y Q=1; c>=10: ver lista_delta); si no, P=W(y) l^e y Q=W(x), donde
    W(z)=(u_c + suma de k_r D_rc z^a_r sobre las reacciones con D_rc>0 y sin c en el reactivo)/z_c > 0. Solo lo usan las redes de cuatro reacciones."""
    if w[3]>=10:   # P = Delta(x) l^e, Q = Delta(y), por el factor positivo |v_i v_i'| (v_i0)^2
        x=lista_delta(da[3])[w[3]-10]; q=1
        for i in x[3]: q*=1 if max(EST[k][h][i] for h in range(3))>0 else -1
        assert all(abs(y)<=2 for y in w[:3])
        return (valor_delta(da,X,x,cte(1))*mono([max(y,0) for y in w[:3]])*dt[0]+valor_delta(da,X,x,L[x[0]])*mono([max(-y,0) for y in w[:3]])*dt[1])*q
    m,H,J,n=da; e,c=w[:3],w[3]; P=mono([max(x,0) for x in e]); Q=mono([max(-x,0) for x in e]); assert -3<=c<3 and all(abs(x)<=1 for x in e)
    if c<-1: assert not any(e); return dt[0] if c==-2 else dt[1]   # un solo determinante ya es >= 0
    if c>=0:
        s=1 if max(EST[k][h][c] for h in range(3))>0 else -1; W=[cte(0),cte(0)]   # W(z) z_c |v_c|, con u_c v_c = H[m+3+c]
        for t,r in enumerate(n):
            g=D[r][c] if D[r][c]>0 and RX[r][0][c]==0 else 0; assert g>=0
            for q,mz in ((0,cte(1)),(1,mono(RX[r][0]))): W[q]=W[q]+X[t]*(H[m+3+c][t]+g*(L[c]-1)*mz)*s
        P,Q=P*W[1],Q*W[0]*L[c]
    return P*dt[0]+Q*dt[1]
def hoja(da,k,z,C,hip,w=(0,0,0,-1)):
    m,H,J=da[:3]; R=EST[k]; s=[]
    for i in range(3):
        t=[R[h][i] for h in range(3)]; assert any(t) and (min(t)>=0 or max(t)<=0); s.append(1 if max(t)>0 else -1)
    cs=[1 if a<m else s[(a-m)%3] for a in C]; assert len(set(C))==m+1
    al=[signo(det([H[b] for b in C if b!=a])*(-1)**t,k,hip)*cs[t] for t,a in enumerate(C)]; assert any(al)
    I=[t for t in range(m+1) if al[t]>0]; Jn=[t for t in range(m+1) if al[t]<0]; Z=[t for t in range(m+1) if al[t]==0]
    if z=="inf": assert not I or not Jn; return
    assert z=="ok" and I and Jn; X=[cte(0)]*m
    for p,(i,j) in enumerate([(i,j) for i in I for j in Jn]+[(I[0],t) for t in Z]):
        M=[H[a] for t,a in enumerate(C) if t not in (i,j)]; g=[det([r[:c]+r[c+1:] for r in M])*(-1)**c for c in range(m)]; h=cte(0)
        for x in g: h=h.gcd(x)
        g=[x if x==0 else x//h for x in g]
        for r in M: assert sum((x*y for x,y in zip(r,g)),cte(0))==0
        o=signo(sum((x*y for x,y in zip(H[C[j]],g)),cte(0)),k,hip); assert o
        X=[x+y*(o*cs[j])*Mg[p] for x,y in zip(X,g)]
    dt=[det([[sum((c*x for c,x in zip(J[q][i][j],X)),cte(0)) for j in range(3)] for i in range(3)]) for q in range(2)]
    F=dt[0]+dt[1] if tuple(w)==(0,0,0,-1) else con_pesos(da,k,w,X,dt)
    co={}
    for e,c in F.to_dict().items(): e=tuple(map(int,e)); co.setdefault(e[3:],{})[e[:3]+(0,)*NM]=int(c)
    for d in co.values(): assert signo(Q_.from_dict(d),k,hip)==s[0]*s[1]*s[2],"coeficiente negativo"   # F·v0 v1 v2
def cubre(hs):
    """las hipótesis de las hojas forman un árbol de casos completo"""
    if len(hs)==1 and not hs[0]: return
    f=hs[0][0][0]; assert all(h and h[0][0]==f for h in hs)
    for q in (1,-1):
        x=[h[1:] for h in hs if h[0][1]==q]; assert x; cubre(x)
def atomo(a):
    N,ce=a; mapa={(tuple(n),k):h for n,k,h in ce}; vis=set(); hojas=0
    for q in PR:
        if frozenset(q[r] for r in N) in vis: continue
        im=[n for n in {n for n,_ in mapa}|{tuple(q[r] for r in N)} if set(n)=={q[r] for r in N}]; n=im[0]; vis.add(frozenset(n)); da=None; mk=sum(1<<r for r in n)
        for k in range(20):
            if any(mk&~S==0 for S in PESOS[k]): continue
            ok=[n2 for n2 in im if (n2,k) in mapa]; assert ok,"falta un cono"; n2=ok[0]; h=mapa[n2,k]; assert n2==n or len(im)==1; da=da or datos(n2)
            tf=lambda it:tuple((tuple(e),c) for e,c in it)
            cubre([[(tf(it),q_) for it,q_ in x[2]] for x in h])
            for z,C,asu,der in h:
                hip={tf(it):q_ for it,q_ in asu}
                for it,q_,pr in der: deduce(tf(it),q_,pr,hip,k)
                hoja(da,k,z,tuple(C),{**hip,**{tf(it):q_ for it,q_,_ in der}}); hojas+=1
    return hojas
def frontera(N):
    """Caso en que los dos estados coinciden en alguna especie (los conos piden todas las l_i distintas de 1). Paper, Lema 14: dos
    estados estables se pueden mover, perturbando las constantes, hasta que el conjunto E de especies donde coinciden es vacío (y entonces valen los
    conos) o es autónomo: toda reacción que cambia una especie de E tiene el reactivo en E. En ese caso, si en las demás especies queda a lo sumo un
    reactivo bimolecular, los dos determinantes suman cero. Aquí se comprueba eso para todos los E autónomos."""
    for m in range(1,7):
        E=[i for i in range(3) if m>>i&1]; F=[i for i in range(3) if i not in E]
        if all(all(RX[r][0][j]==0 for j in F) for r in N if any(D[r][e] for e in E)):
            if len({tuple(RX[r][0][i] for i in F) for r in N if any(D[r][i] for i in F) and sum(RX[r][0][i] for i in F)==2})>1: return False
    return True
def uno(l): i,ce=json.loads(l); return i,atomo((AT[i],ce)),frontera(AT[i])
AT={a["id"]:a["r"] for a in json.load(open(sys.argv[3] if len(sys.argv)>3 else "catalog/atomos.json"))}
if __name__=="__main__":
    from multiprocessing import Pool
    ls=open(sys.argv[2] if len(sys.argv)>2 else "catalog/conos.jsonl").readlines()
    assert ls,"archivo vacío"
    with Pool(int(sys.argv[1]) if len(sys.argv)>1 else 4) as P: R=P.map(uno,ls,chunksize=2)
    mal=[i for i,_,f in R if not f]; assert len(R)==len(ls)==len({i for i,_,_ in R}); assert not mal,f"caso frontera sin justificar: {mal}"
    print("átomos con certificado de conos correcto:",len(R),"de",len(ls),"| casos:",sum(h for _,h,_ in R))
