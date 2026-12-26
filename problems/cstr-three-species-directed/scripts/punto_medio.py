#!/usr/bin/env python3
"""Criterio del punto medio (docs/METODO-PUNTO-MEDIO.md). Con reactivos de a lo sumo dos moléculas, det(J(x)-D) + det(J(y)-D) = 2 S / (factor positivo), con S homogéneo en w = (y-x)/2.
Dos estados estables exigen que los dos determinantes sean negativos, luego S < 0. Aquí se busca, en cada celda, una identidad exacta con enteros
     h S = suma c · (monomio en t, T) · (producto de formas H >= 0) + N,      h y N con coeficientes >= 0, h no nulo,
que prueba S >= 0. Las formas H son k_r, d_i |w_i|, u_i |w_i| y, si la celda se parte por ellas, ± Q_i (parte cuadrática del balance i).
El programa lineal (HiGHS) solo propone; la solución se pasa a enteros y se comprueba exacta. La verificación independiente es scripts/verifica_medio.py.
Uso: PYTHONPATH=scripts python3 scripts/punto_medio.py redes.txt salida.jsonl segundos_por_celda parte partes [segundos_total]     (redes.txt: id r1 r2 r3 r4)"""
import sys,os,itertools,time,json
from fractions import Fraction as Fr
from math import lcm,gcd
import numpy as np, highspy
from scipy.sparse import csc_matrix,hstack,vstack
from scipy.linalg import qr
from flint import fmpz_mpoly_ctx,fmpz_mat,fmpq_mat
from base import RX,D
KM=fmpz_mpoly_ctx.get(['t0','t1','t2','T','k0','k1','k2','k3'],'lex'); G=KM.gens(); t=G[:3]; TT=G[3]; kk=G[4:]; cte=KM.constant
OCT=((1,1,1),(1,1,-1),(1,-1,1),(-1,1,1)); ORD=tuple(itertools.permutations(range(3))); GRADOS=eval(os.environ.get('GRADOS','((0,1),(1,1),(2,1),(3,1))'));   # (grado extra en t, en T)
DOS=bool(os.environ.get('DOSPESOS'))   # DOSPESOS=1: usa S + w_m R y S - w_m R en vez de S
UMB=float(os.environ.get('UMBRAL',1e-9))   # holgura negativa que aún se intenta pasar a exacto
def V0(p): return [(1,1,1),tuple(int(i!=p[0]) for i in range(3)),tuple(int(i==p[2]) for i in range(3))]
def det(M): return M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0])
def dic(f): return {tuple(map(int,e)):int(x) for e,x in f.to_dict().items()}
def limpia(f):
    if f==0: return f
    d=dic(f); q=cte(gcd(*d.values()))
    for h in range(4): q=q*G[h]**min(e[h] for e in d)
    return f//q
class Celda:
    """w_i = sg_i · suma t_h V[h][i];  theta = (al + be T)/((1+T) w_m^2)"""
    def __init__(s,n,sg,m,V,al,be,sig):
        W=[sum((V[h][i]*t[h] for h in range(3)),cte(0)) for i in range(3)]; w=[W[i]*sg[i] for i in range(3)]; q=al.denominator*be.denominator
        tn,td=(int(al*q)+int(be*q)*TT,(1+TT)*q*W[m]**2) if al<be else (cte(int(al*q)),q*W[m]**2)
        esp=[[i for i in range(3) for _ in range(RX[r][0][i])] for r in n]; J=range(len(n))
        A=[sum((D[n[j]][i]*kk[j]*sum((w[a] for a in esp[j]),cte(0)) for j in J),cte(0)) for i in range(3)]; f=[sum((D[n[j]][i]*kk[j] for j in J),cte(0)) for i in range(3)]
        Q=[sum((D[n[j]][i]*kk[j]*w[esp[j][0]]*w[esp[j][1]] for j in J if len(esp[j])==2),cte(0)) for i in range(3)]
        H=[kk[j] for j in J]+[limpia(sg[i]*A[i]) for i in range(3)]+[limpia(sg[i]*A[i]*td-W[i]*(f[i]*td+tn*Q[i])) for i in range(3)]+[sig[i]*limpia(Q[i]) if i in sig else cte(0) for i in range(3)]
        s.H=[(c,h) for c,h in enumerate(H) if h!=0]; M=[];N=[]
        for i in range(3):
            a=[cte(0)]*3;b=[cte(0)]*3
            for j in J:
                e=esp[j]; c=D[n[j]][i]*W[i]*kk[j]
                for u,v in enumerate(e): a[v]=a[v]+c; b[v]=b[v]+(c*w[e[1-u]] if len(e)==2 else 0)
            a[i]=a[i]-sg[i]*A[i]; M.append(a); N.append(b)
        S=sum((det([M[r] if r==i else N[r] for r in range(3)]) for i in range(3)),cte(0)); s.S=S
        R1=sum((det([N[r] if r==i else M[r] for r in range(3)]) for i in range(3)),cte(0)); s.G=[]          # det(+-s) = +- s R + s^2 S, con R = a1 + theta a3 (multiplicados por w0 w1 w2)
        for q in (1,-1): s.G.append(s.quita(S*td+q*W[m]*(R1*td+det(N)*tn)))
        if S!=0:
            c={}; g=cte(0)
            for e,x in dic(S).items(): c.setdefault(e[4:],{})[e[:4]+(0,)*4]=x
            for x in c.values(): g=g.gcd(KM.from_dict(x))
            q=[int(x) for x in g.to_dict().values()]; g=g if min(q)>0 else -g if max(q)<0 else cte(1); S=S//g; E=[e[4:] for e in dic(S)]
            for j in J: S=S//kk[j]**min(e[j] for e in E)
            s.S=S
    @staticmethod
    def quita(P):
        """divide por el factor común en t, T (positivo)"""
        if P==0: return P
        c={}; g=cte(0)
        for e,x in dic(P).items(): c.setdefault(e[4:],{})[e[:4]+(0,)*4]=x
        for x in c.values(): g=g.gcd(KM.from_dict(x))
        q=[int(x) for x in g.to_dict().values()]; return P//(g if min(q)>0 else -g if max(q)<0 else cte(1))
def grado(d): return max(sum(e[:3]) for e in d),max(e[3] for e in d)
def programa(o,ex,exT,dos=False):
    H=[(a,h,dic(h)) for a,h in o.H]; Fs=[dic(f) for f in (o.G if dos else [o.S])]; F=Fs[0]; gt=max(grado(f)[0] for f in Fs)+ex; gT=max(grado(f)[1] for f in Fs)+exT; et=[];I=[];J=[];V=[]; gk=sum(next(iter(F))[4:])
    def mete(nom,d,sgn):
        a,b=grado(d)
        if a>gt or b>gT: return
        E=np.array(list(d.keys())); x=np.array(list(d.values()),float)*sgn
        for m0 in range(gt-a+1):
            for m1 in range(gt-a-m0+1):
                for u in range(gT-b+1): mo=(m0,m1,gt-a-m0-m1,u); I.append(E+np.array(mo+(0,)*4)); J.append(np.full(len(x),len(et))); V.append(x); et.append((nom,mo))
    for q,f in enumerate(Fs): mete((q,) if dos else (),f,1)
    nF=len(et); P={():cte(1)}
    for g in range(1,gk+1):
        for q in itertools.combinations_with_replacement(range(len(H)),g):
            if g<gk: P[q]=P[q[:-1]]*H[q[-1]][1]
            elif H[q[-1]][0]>=4: mete(tuple(H[a][0] for a in q),dic(P[q[:-1]]*H[q[-1]][1]),-1)
    I=np.concatenate(I); J=np.concatenate(J); V=np.concatenate(V); us,inv=np.unique(I,axis=0,return_inverse=True); return csc_matrix((V,(inv.ravel(),J)),shape=(len(us),len(et))),et,nF
def resuelve(A,nF,TL,modo):
    """modo 'z': max z<=0 con A x >= z, suma x_F = 1 (hay identidad si z=0). 'v': min suma x con A x >= 0 (solución de vértice, pocos términos). 'i': interior, max suma min(s,cota)"""
    nr,nc=A.shape; h=highspy.Highs(); R=csc_matrix((np.ones(nF),(np.zeros(nF,int),np.arange(nF))),shape=(1,nc)); INF=1e30
    for a,b in (('output_flag',False),('time_limit',float(TL)),('solver','ipm'),('run_crossover','on' if modo=='v' else 'off'),('threads',1),('primal_feasibility_tolerance',1e-9),('dual_feasibility_tolerance',1e-9)): h.setOptionValue(a,b)
    if modo=='z': B=hstack([A,csc_matrix(-np.ones((nr,1)))]); ex=1; c=np.r_[np.zeros(nc),-1.]; lo=np.r_[np.zeros(nc),-1e3]; up=np.r_[np.full(nc,INF),0]
    elif modo=='v': B=A; ex=0; c=np.ones(nc); lo=np.zeros(nc); up=np.full(nc,INF)
    else: B=hstack([A,csc_matrix((-np.ones(nr),(np.arange(nr),np.arange(nr))),shape=(nr,nr))]); ex=nr; c=np.r_[np.full(nc,1e-6),-np.ones(nr)]; lo=np.zeros(nc+nr); up=np.r_[np.full(nc,1e4),np.full(nr,1e-4)]
    B=vstack([B,hstack([R,csc_matrix((1,ex))]) if ex else R]).tocsc(); L=highspy.HighsLp(); L.num_col_=nc+ex; L.num_row_=nr+1; L.col_cost_=c; L.col_lower_=lo; L.col_upper_=up; L.row_lower_=np.r_[np.zeros(nr),1.]; L.row_upper_=np.r_[np.full(nr,INF),1.]
    L.a_matrix_.format_=highspy.MatrixFormat.kColwise; L.a_matrix_.start_=B.indptr; L.a_matrix_.index_=B.indices; L.a_matrix_.value_=B.data; h.passModel(L); h.run(); x=np.array(h.getSolution().col_value)
    if 'Optimal' not in str(h.getModelStatus()) or len(x)==0: return None,None
    return (x[-1] if modo=='z' else 0.),x[:nc]
def exacto(A,mx,x,nF,tol):
    """de la solución numérica x (columnas normalizadas por mx) a enteros y >= 0 con A_ent y >= 0 y suma y_F > 0"""
    M=A.copy(); M.data=np.rint(M.data*np.repeat(mx,np.diff(A.indptr))); B=M.tocsr(); S=x>tol
    for it in range(200):
        AS=A[:,S]; sl=AS@x[S]; Z=np.nonzero(sl<tol*10)[0]; AZ=AS[Z].tocsr(); neg=np.asarray((AZ<0).sum(1)).ravel(); pos=np.asarray((AZ>0).sum(1)).ravel(); mal=(pos==0)&(neg>0)
        if not mal.any(): break
        ix=np.nonzero(S)[0]; S[ix[np.unique(AZ[mal].indices)]]=False
        if not S[:nF].any(): return None
    if not S[:nF].any(): return None
    Z=Z[neg>0]; cs=np.nonzero(S)[0]; y=x[cs]/mx[cs]; piv=np.array([],int); rows=piv
    if len(Z):
        W=A[Z][:,cs].toarray()*np.sqrt(x[cs])[None,:]; _,Rr,pv=qr(W,mode='economic',pivoting=True); d=abs(np.diag(Rr)); r=int((d>1e-9*d[0]).sum()); piv=pv[:r]
        if r==len(cs): return None
        _,_,pr=qr(W[:,piv].T,mode='economic',pivoting=True); rows=Z[pr[:r]]
    nop=np.setdiff1d(np.arange(len(cs)),piv); P=fmpz_mat([[int(z) for z in w] for w in B[rows][:,cs[piv]].toarray()]) if len(piv) else None; C=B[rows][:,cs[nop]].tocsr() if len(piv) else None
    for bits in (0,3,6,10,16,24,34):
        f=2.0**bits/(y[nop].min() if bits==0 else np.median(y[nop])); Y=[0]*len(cs)
        for j in nop: Y[j]=max(int(np.rint(y[j]*f)),0)
        if P is not None:
            b=[-sum(int(C.data[u])*Y[nop[C.indices[u]]] for u in range(C.indptr[i],C.indptr[i+1])) for i in range(len(rows))]
            try: X=P.solve(fmpz_mat([[z] for z in b])); X=X if isinstance(X,fmpq_mat) else fmpq_mat(X)
            except ZeroDivisionError: return None
            sol=[Fr(int(X[i,0].p),int(X[i,0].q)) for i in range(len(piv))]
            if min(sol)<0: continue
            q=lcm(*[z.denominator for z in sol]); Y=[z*q for z in Y]
            for j,z in zip(piv,sol): Y[j]=int(z*q)
        tot={}
        for j,w in zip(cs,Y):
            if w:
                for u in range(M.indptr[j],M.indptr[j+1]): i=M.indices[u]; tot[i]=tot.get(i,0)+w*int(M.data[u])
        if min(tot.values(),default=-1)>=0 and any(w for j,w in zip(cs,Y) if j<nF): g=gcd(*Y); return {int(j):w//g for j,w in zip(cs,Y) if w}
    return None
def hoja(o,ex,exT,TL,dos=False):
    """z, certificado exacto o None"""
    A,et,nF=programa(o,ex,exT,dos); mx=np.maximum.reduceat(abs(A.data),A.indptr[:-1]); An=A.copy(); An.data=A.data/np.repeat(mx,np.diff(A.indptr)); z,x=resuelve(An,nF,TL,'z')
    if z is None or z<-UMB: return z,None
    for modo in ('v','i'):
        _,x=resuelve(An,nF,TL,modo)
        if x is None: continue
        for tol in (1e-8,1e-7,1e-6):
            y=exacto(An,mx,x,nF,tol)
            if y: return 0.,[[[[list(et[j][1]),w] for j,w in y.items() if j<nF and et[j][0]==(q,)] for q in (0,1)] if dos else [[list(et[j][1]),w] for j,w in y.items() if j<nF],[[list(et[j][0]),list(et[j][1]),w] for j,w in y.items() if j>=nF]]
    return -1e-10,None
def cortes(c):
    V,al,be,sig=c
    for i,j in ((0,1),(1,2),(0,2)):
        M=tuple(a+b for a,b in zip(V[i],V[j])); g=gcd(*M); M=tuple(x//g for x in M); A=list(V);B=list(V); A[i]=M; B[j]=M; yield [i,j],(A,al,be,sig),(B,al,be,sig)
    m=(al+be)/2; yield 'T',(V,al,m,sig),(V,m,be,sig)
def busca(n,sg,m,c,prof,st):
    """árbol: '0' (S nulo) | ['H',certificado] | ['G',certificado con dos pesos] | ['Q',i,(Q_i>=0),(Q_i<=0)] | ['W',[i,j],a,b] | ['T',a,b]; None si no sale"""
    o=Celda(n,sg,m,*c); z=None
    if o.S==0: return '0'
    for ex,exT in GRADOS:
        z,y=hoja(o,ex,exT,st['TL'],DOS)
        if y: st['hojas']+=1; return ['G' if DOS else 'H',y]
        if (z is None or z<-1e-2) and ex>0: break
    if prof==0 or time.time()>st['fin']: st['mal'].append((c,z)); return None
    def mide(c):
        o=Celda(n,sg,m,*c)
        if o.S==0: return 0.
        A,et,nF=programa(o,1,1,DOS); mx=np.maximum.reduceat(abs(A.data),A.indptr[:-1]); A.data=A.data/np.repeat(mx,np.diff(A.indptr)); z=resuelve(A,nF,st['TL'],'z')[0]; return -1. if z is None else z
    ops=[]
    for i in range(3):
        if i in c[3]: continue
        q=[(c[0],c[1],c[2],{**c[3],i:s}) for s in (1,-1)]; zz=[mide(a) for a in q]; ops.append((sum(a>-UMB for a in zz),min(zz),['Q',i],q,zz))
        if ops[-1][0]==2: break
    if not ops or max(a[0] for a in ops)<2:
        for nom,a,b in cortes(c):
            zz=[mide(a),mide(b)]; ops.append((sum(q>-UMB for q in zz),min(zz),['T'] if nom=='T' else ['W',nom],[a,b],zz))
            if ops[-1][0]==2: break
    a=max(ops,key=lambda a:a[:2]); R={}
    for j in sorted(range(2),key=lambda j:a[4][j]):
        R[j]=busca(n,sg,m,a[3][j],prof-1,st)
        if R[j] is None: return None
    return a[2]+[R[0],R[1]]
def main():
    from cuenta import balance
    from collections import Counter
    red,sal,seg,pa,ps=sys.argv[1],sys.argv[2],float(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]); FIN=time.time()+(float(sys.argv[6]) if len(sys.argv)>6 else 1e9)
    J=[tuple(map(int,l.split())) for l in open(red) if l.strip()]; J=[(i,n,o,p) for i,*n in J for o in range(4) for p in range(6)][pa::ps]; ya={tuple(json.loads(l)[:1]+json.loads(l)[2:4]) for l in open(sal)} if os.path.exists(sal) else set(); q=Counter(); ok=0
    for i,n,o,p in J:
        if (i,o,p) in ya: q['ya estaba en la salida']+=1; continue
        if time.time()>FIN: q['sin tiempo']+=1; continue
        st=dict(TL=min(20,seg),fin=time.time()+seg,hojas=0,mal=[]); t0=time.time(); r=busca(n,OCT[o],ORD[p][2],(V0(ORD[p]),Fr(0),Fr(1),{}),7,st)
        if r is None: q['sin resolver']+=1; print("NO",i,*n,"octante",OCT[o],"orden",ORD[p],"%.0fs"%(time.time()-t0),[(c[0],str(c[1]),str(c[2]),c[3],z) for c,z in st['mal']],flush=True); continue
        ok+=1; open(sal,'a').write(json.dumps([i,n,o,p,r],separators=(",",":"))+"\n")
    balance(f"punto_medio, parte {pa} de {ps} (celdas -> resueltas)",len(J),ok,q)
if __name__=="__main__": main()
