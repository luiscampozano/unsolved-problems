#!/usr/bin/env python3
"""Átomos que NO son biestables, por conos: busca los certificados que comprueba scripts/verifica_conos.py. 
Están también en Lean: lean_conos.py y lean_regiones.py los pasan a lean/CSTR3/C*.lean y V*.lean.
Fijados los cocientes l, las constantes k posibles forman un cono poliédrico: k_r >= 0, s_i A_i >= 0, s_i B_i >= 0 (paper, ecuación 2). Se eligen
n+1 de esas n+6 desigualdades (así el cono crece); sus rayos son menores, o sea polinomios en l. En ellos det J(x)+det J(y) es una forma cúbica y
basta que sus coeficientes sean >= 0. Los puntos de muestra solo proponen qué desigualdades usar; el signo de cada polinomio se decide EXACTO por
factores, y si un factor no tiene signo fijo en el cono se divide en dos casos o se deduce su signo de los ya supuestos (programación lineal,
redondeada a fracciones y comprobada con enteros).
Uso: python3 scripts/no_biestables_conos.py ids|todos parte partes segundos salida.jsonl   (de 1 a 60 s por átomo; se puede repetir: salta los hechos)
     python3 scripts/no_biestables_conos.py une salida1.jsonl ...    -> catalog/conos.jsonl y catalog/no_biestables.json"""
import sys,os,time,json,itertools
from math import lcm
from collections import Counter
from fractions import Fraction as Fr
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from flint import fmpz_mpoly_ctx,Ordering
from no_biestables import c2n,rango1,REG,EST,binom
from base import *
REDES=os.environ.get('REDES','catalog/atomos.json'); AT={a['id']:a for a in json.load(open(REDES))}   # REDES=catalog/redes3.json: las de tres reacciones que no son átomos
CT=fmpz_mpoly_ctx.get(["l0","l1","l2","t0","t1","t2","t3","t4"],Ordering.lex); GT=CT.gens(); Lt=GT[:3]; Tt=GT[3:]
CM=fmpz_mpoly_ctx.get(["l0","l1","l2"]+["m%d"%i for i in range(12)],Ordering.lex); GM=CM.gens(); Lm=GM[:3]; Mm=GM[3:]
PER=list(itertools.permutations(range(3)))
EST_S=[[1 if min(R[j][i] for j in range(3))>=0 else -1 for i in range(3)] for R in EST]
def mats(n,l):
    m=len(n); A=np.array([RX[r][0] for r in n],float); Dl=np.array([D[r] for r in n],float)
    mo=np.prod(l**A,axis=1); v=l-1; s=np.sign(v)
    a=Dl*(mo-1)[:,None]; b=a-Dl*v  # A_i,B_i por r
    J1=np.einsum('ri,rj->rij',Dl,A); J2=np.einsum('ri,r,rj->rij',Dl,mo,A/l)
    for i in range(3): J1[:,i,i]-=a[:,i]/v[i]; J2[:,i,i]-=a[:,i]/v[i]
    H=np.concatenate([np.eye(m),(a*s).T,(b*s).T])
    return H,J1,J2
def pol(J):  # J: g,3,3 -> tensor simetrico det polarizado
    g=len(J); T=np.zeros((g,g,g))
    for p in PER:
        sg=np.linalg.det(np.eye(3)[list(p)])
        X=sg*np.einsum('a,b,c->abc',J[:,0,p[0]],J[:,1,p[1]],J[:,2,p[2]])
        for q in PER: T+=np.transpose(X,q)
    return T
def cons_poly(n):
    """filas: k_r, |v|d_i, |v|u_i (sin signo) como polinomios en l"""
    m=len(n); H=[[CT.constant(int(i==j)) for j in range(m)] for i in range(m)]
    for w in (0,1):
        for i in range(3):
            f=[]
            for r in n:
                t=CT.constant(1)
                for j in range(3): t=t*Lt[j]**RX[r][0][j]
                f.append((t-(Lt[i] if w else 1))*D[r][i])
            H.append(f)
    return H
def det(M):
    if len(M)==1: return M[0][0]
    o=CT.constant(0)
    for j in range(len(M)):
        if M[0][j]!=0:
            x=M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]); o=o+x if j%2==0 else o-x
    return o
@lru_cache(None)
def sg_irr(items,k):
    R=EST[k]; g={}
    for e,c in items:
        ex=tuple(sum(R[h][i]*e[i] for i in range(3)) for h in range(3)); g[ex]=g.get(ex,0)+c
    g={e:c for e,c in g.items() if c}
    if all(c>0 for c in g.values()): return 1
    if all(c<0 for c in g.values()): return -1
    mn=[min(e[i] for e in g) for i in range(3)]; mx=[max(e[i] for e in g)-mn[i] for i in range(3)]
    A=np.zeros([m+1 for m in mx],dtype=object)
    for e,c in g.items(): A[tuple(e[i]-mn[i] for i in range(3))]=c
    for ax in range(3): A=np.moveaxis(np.tensordot(A,binom(mx[ax]),axes=([ax],[0])),-1,ax)
    if (A>=0).all(): return 1
    if (A<=0).all(): return -1
    return None
def pasa(P):  # c2n(C) -> dict {k-exp: poly l en CT}
    o={}
    for e,c in P.to_dict().items():
        e=tuple(map(int,e)); t=CT.constant(int(c))
        for i in range(3): t=t*Lt[i]**e[i]
        o[e[3:8]]=o.get(e[3:8],CT.constant(0))+t
    return o
def aCM(f): return CM.from_dict({tuple(map(int,e))[:3]+(0,)*12:int(c) for e,c in f.to_dict().items()})
FAC={}
def fact(f):
    k=str(f)
    if k not in FAC:
        c,fs=f.factor(); FAC[k]=(1 if c>0 else -1,[(tuple(sorted((tuple(map(int,e))[:3],int(x)) for e,x in g.to_dict().items())),m) for g,m in fs])
    return FAC[k]
def sg(f,k,asu,unk):
    if f==0: return 0
    s,fs=fact(f)
    for it,m in fs:
        if m%2==0 or len(it)==1: continue
        q=sg_irr(it,k)
        if q is None: q=asu.get(it)
        if q is None: unk.append(it); return None
        s*=q
    return s
def val(it,l): return sum(c*l[0]**e[0]*l[1]**e[1]*l[2]**e[2] for e,c in it)
def polabs(J):
    g=len(J); T=np.zeros((g,g,g))
    for p in PER:
        X=np.einsum('a,b,c->abc',J[:,0,p[0]],J[:,1,p[1]],J[:,2,p[2]])
        for q in PER: T+=np.transpose(X,q)
    return T
class Red:
    def __init__(s,n):
        s.n=n; s.m=len(n); s.P=pasa(c2n(n,())); s.H=cons_poly(n); s.al={}; s.ra={}
    def alfa(s,C):  # signos de la relacion sum al_j c_j=0
        if C not in s.al: s.al[C]=[det([s.H[a] for a in C if a!=j])*(-1)**p for p,j in enumerate(C)]
        return s.al[C]
    def rayo(s,rows):
        if rows not in s.ra:
            M=[s.H[a] for a in rows]; m=s.m
            g=[det([r[:j]+r[j+1:] for r in M])*(-1)**j for j in range(m)]; h=CT.constant(0)
            for x in g: h=h.gcd(x)
            if h!=0: g=[CT.constant(0) if x==0 else x//h for x in g]
            s.ra[rows]=g
        return s.ra[rows]
    def exacto(s,C,k,asu):
        """'inf' si no hay puntos, 'ok' si P>=0, o None con la lista de factores sin signo"""
        sv=EST_S[k]; m=s.m; cs=lambda a:1 if a<m else sv[(a-m)%3]; unk=[]
        al=[sg(x,k,asu,unk) for x in s.alfa(C)]
        if None in al: return None,unk
        # la relacion con c_a' = cs(a) c_a >0
        al=[x*cs(a) for x,a in zip(al,C)]
        if not any(al): return None,[]
        I=[j for j in range(m+1) if al[j]>0]; Jn=[j for j in range(m+1) if al[j]<0]; Z=[j for j in range(m+1) if al[j]==0]
        if not I or not Jn: return 'inf',[]
        i0=I[0]; rays=[(i,j) for i in I for j in Jn]+[(i0,z) for z in Z]
        if len(rays)>12: return None,[]
        gs=[]
        for i,j in rays:
            g=s.rayo(tuple(a for p,a in enumerate(C) if p not in (i,j))); cj=sum((x*y for x,y in zip(s.H[C[j]],g)),CT.constant(0))
            o=sg(cj,k,asu,unk)
            if o is None: return None,unk
            if o==0: return None,[]
            gs.append([x*(o*cs(C[j])) for x in g])
        K_=[sum((aCM(g[r])*Mm[p] for p,g in enumerate(gs)),CM.constant(0)) for r in range(m)]; Q=CM.constant(0); want=sv[0]*sv[1]*sv[2]
        for e,c in s.P.items():
            t=aCM(c)
            for i in range(m):
                if e[i]: t=t*K_[i]**e[i]
            Q=Q+t
        por={}
        for e,c in Q.to_dict().items():
            e=tuple(map(int,e)); por.setdefault(e[3:],{})[e[:3]+(0,)*5]=int(c)
        for te,d in sorted(por.items(),key=lambda x:len(x[1])):
            u=[]; x=sg(CT.from_dict(d),k,asu,u)
            if x is None: unk+=u
            elif x*want<0: return None,[]
        return (None,unk) if unk else ('ok',[])
    def candidatos(s,l,k):
        """numerico en l: subconjuntos C que sirven alli"""
        H,J1,J2=mats(s.n,l); m=s.m; esc=1/np.abs(H[m:]).max(0).clip(1e-300); H=H*esc; J1=J1*esc[:,None,None]; J2=J2*esc[:,None,None]; H=H/np.linalg.norm(H,axis=1)[:,None].clip(1e-300); o=set()
        for C in itertools.combinations(range(m+6),m+1):
            HC=H[list(C)]; al=np.array([(-1)**p*np.linalg.det(np.delete(HC,p,axis=0)) for p in range(m+1)]); z=abs(al)<1e-9
            if z.all(): continue
            I=np.where((al>0)&~z)[0]; Jn=np.where((al<0)&~z)[0]
            if len(I)==0 or len(Jn)==0: o.add((99 if z.any() else 0,C)); continue
            g=[]
            for i,j in [(i,j) for i in I for j in Jn]+[(I[0],j) for j in np.where(z)[0]]:
                M=np.delete(HC,[i,j],axis=0); x=np.array([(-1)**q*np.linalg.det(np.delete(M,q,axis=1)) for q in range(m)]); g.append(x*np.sign(HC[j]@x)/max(np.linalg.norm(x),1e-300))
            g=np.array(g); X=np.einsum('gr,rij->gij',g,J1); Y=np.einsum('gr,rij->gij',g,J2); T=pol(X)+pol(Y); Ta=polabs(np.abs(X))+polabs(np.abs(Y))
            if (T>=-1e-8*Ta-1e-300).all(): o.add((len(g),C))
        return o
@lru_cache(None)
def desp(it,k):
    # coeficientes en p,q,r (X=1+p...) tras quitar el monomio minimo; devuelve (mn, dict)
    R=EST[k]; g={}
    for e,c in it:
        ex=tuple(sum(R[h][i]*e[i] for i in range(3)) for h in range(3)); g[ex]=g.get(ex,0)+c
    mn=[min(e[i] for e in g) for i in range(3)]; mx=[max(e[i] for e in g)-mn[i] for i in range(3)]
    A=np.zeros([m+1 for m in mx],dtype=object)
    for e,c in g.items(): A[tuple(e[i]-mn[i] for i in range(3))]=c
    for ax in range(3): A=np.moveaxis(np.tensordot(A,binom(mx[ax]),axes=([ax],[0])),-1,ax)
    return {tuple(map(int,ix)):int(A[tuple(ix)]) for ix in np.argwhere(A!=0)}
LPC={}; TLP=float(os.environ.get('TLP',8))   # segundos por programa lineal
def implica(hyp,it,s,k):
    """prueba s*it>=0 en el cono k a partir de hyp={it:signo}: h*s*it = sum M_j*(q_j*it_j) + N, con h,M,N de coeficientes >=0 en p,q,r (h no nulo);
    devuelve [h,[M_j]] con coeficientes enteros, o None"""
    key=(tuple(hyp.items()),it,s,k)
    if key in LPC: return LPC[key]
    f=desp(it,k); hs=[{e:q*c for e,c in desp(a,k).items()} for a,q in hyp.items()]; f={e:s*c for e,c in f.items()}
    mf=[max(e[i] for e in f) for i in range(3)]; ok=None
    for ex in (0,1,2):
        cols=[]; top=[mf[i]+ex for i in range(3)]; ch=[]; et=[]; ec=[]
        for mo in itertools.product(range(ex+1),repeat=3): ec.append((-1,mo)); ch.append({tuple(a+b for a,b in zip(e,mo)):-c for e,c in f.items()})
        for t,h in enumerate(hs):
            mh=[max(e[i] for e in h) for i in range(3)]
            if any(mh[i]>top[i] for i in range(3)): continue
            for mo in itertools.product(*[range(top[i]-mh[i]+1) for i in range(3)]): et.append((t,mo)); cols.append({tuple(a+b for a,b in zip(e,mo)):c for e,c in h.items()})
        if not cols: continue
        nh=len(ch); cols=ch+cols; et=ec+et; idx={}; I=[];J_=[];V=[]
        for j,c in enumerate(cols):
            for e,v in c.items(): I.append(idx.setdefault(e,len(idx)));J_.append(j);V.append(v)
        nr=len(idx); nc=len(cols); A0=coo_matrix((np.array(V+[1.]*nr,float),(I+list(range(nr)),J_+list(range(nc,nc+nr)))),shape=(nr,nc+nr)).tocsr()
        r=linprog(np.concatenate([np.full(nc,1e-4),-np.ones(nr)]),A_ub=A0,b_ub=np.zeros(nr),A_eq=coo_matrix(([1.]*nh,([0]*nh,list(range(nh)))),shape=(1,nc+nr)),b_eq=[1.],bounds=[(0,None)]*nc+[(0,.05)]*nr,method='highs',options={'time_limit':TLP})
        if r.x is None: continue
        for den in (1,2,4,12,60,840,10**5,10**7):
            m=[Fr(float(x)).limit_denominator(den) for x in r.x[:nc]]; ac=[Fr(0)]*nr
            for i,j,v in zip(I,J_,V):
                if m[j]: ac[i]-=m[j]*v
            if any(m[:nh]) and min(ac)>=0:
                w=lcm(*[x.denominator for x in m]); ok=[[[mo,int(x*w)] for (t,mo),x in zip(et,m) if t==j and x] for j in range(-1,len(hs))]; ok=[ok[0],ok[1:]]; break
        if ok: break
    LPC[key]=ok; return ok
def muestra(k,asu,rng,ns,tope=4000):
    R=np.array(EST[k],float); o=[]
    for _ in range(tope):
        l=np.exp((rng.exponential(size=3)*rng.choice([.05,.2,.5,1,2]))@R)
        if abs(l-1).min()<1e-2 or max(l.max(),1/l.min())>1e4: continue
        if all(val(it,l)*q>0 for it,q in asu.items()): o.append(l)
        if len(o)>=ns: break
    return o
def caso(red,k,asu,rng,prof=0,der=None):
    """asu: signos supuestos; der: signos deducidos de ellos (con implica)"""
    der=dict(der or {}); ls=muestra(k,asu,rng,30)
    if not ls: return [('SINMUESTRA',dict(asu))]
    c=Counter()
    for l in ls[:6]:
        for x in red.candidatos(l,k): c[x]+=1
    if not c: return [('SINCAND',dict(asu))]
    best=None; nop=set(); orden=sorted(c.items(),key=lambda x:(-x[1],x[0]))[:25]; h=0
    while h<len(orden):
        (r,C),q=orden[h]; todo={**der,**asu}; z,unk=red.exacto(C,k,todo)
        if z: return [(z,C,dict(asu),dict(der))]
        nuevo=False
        for f in dict.fromkeys(unk):
            if f in nop: continue
            sgs={1 if val(f,l)>0 else -1 for l in ls}
            if len(sgs)==1 and asu and implica(asu,f,min(sgs),k): der[f]=min(sgs); nuevo=True
            else: nop.add(f)
        if nuevo: continue
        if unk:
            u=[f for f in dict.fromkeys(unk)]; dos=[f for f in u if len({val(f,l)>0 for l in ls})==2]
            pick=(dos or u)[0]; sc=(not dos,len(u),-q)
            if best is None or sc<best[0]: best=(sc,pick)
        h+=1
    if best is None or prof>=6: return [('FALLA',dict(asu))]
    o=[]
    for q in (1,-1):
        o+=caso(red,k,{**asu,best[1]:q},rng,prof+1,der)
        if o[-1][0] not in ('inf','ok'): return o
    return o
def atomo(N,rng,T=60):
    vis=set(); cert=[]; t0=time.time()
    for q in PR:
        n=tuple(q[r] for r in N)
        if frozenset(n) in vis: continue
        vis.add(frozenset(n)); mm=sum(1<<r for r in n); red=None
        for k in range(20):
            if any(mm&~s==0 for s in REG[k]): continue
            if red is None: red=Red(n)
            for _ in range(5):   # los puntos son al azar: si no sale, otros puntos
                o=caso(red,k,{},rng)
                if o[-1][0] in ('inf','ok'): break
            if o[-1][0] not in ('inf','ok'): return False,(n,k,o[-1][0],len(o[-1][1]))
            cert.append((n,k,o))
            if time.time()-t0>T: return False,'tiempo'
    return True,cert
def forma(i,cert):
    """certificado con las identidades de los signos deducidos"""
    o=[]
    for n,k,hs in cert:
        x=[]
        for z,C,a,d in hs:
            a=dict(a); x.append([z,C,list(a.items()),[[f,q,implica(a,f,q,k)] for f,q in d.items()]]); assert all(y[2] for y in x[-1][3])
        o.append([n,k,x])
    return json.dumps([i,o],separators=(',',':'))
if __name__=="__main__":
    if sys.argv[1]=="une":
        o={}
        for f in ["catalog/conos.jsonl"]*os.path.exists("catalog/conos.jsonl")+sys.argv[2:]:
            for l in open(f): o[json.loads(l)[0]]=l
        open("catalog/conos.jsonl","w").writelines(o[i] for i in sorted(o)); B={b["id"] for b in json.load(open("catalog/biestables.json"))}; assert not B&set(o)
        R={i:"un reactivo" if len({RX[r][0] for r in a["r"] if sum(RX[r][0])==2})<=1 else "conos" for i,a in AT.items() if i in o or len({RX[r][0] for r in a["r"] if sum(RX[r][0])==2})<=1}
        R[113]="prueba propia"   # Atom113.lean y atomo113.py
        assert not B&set(R); json.dump({str(i):R[i] for i in sorted(R)},open("catalog/no_biestables.json","w"),indent=0)
        print("no biestables:",len(R),dict(Counter(R.values())),"| biestables:",len(B),"| sin decidir:",len(AT)-len(R)-len(B)); sys.exit()
    ids=sorted(AT) if sys.argv[1]=="todos" else [int(x) for x in open(sys.argv[1])]; pa,ps,T=map(int,sys.argv[2:5]); rng=np.random.default_rng(4); t0=time.time()
    B={b["id"] for b in json.load(open("catalog/biestables.json"))} if "atomos" in REDES else set(); ids=[i for i in ids if i not in B and len({RX[r][0] for r in AT[i]["r"] if sum(RX[r][0])==2})>1]
    f=sys.argv[5]; hechos={json.loads(l)[0] for l in open(f)} if os.path.exists(f) else set()
    with open(f,"a") as out:
        for i in ids[pa::ps]:
            if i in hechos: continue
            if time.time()-t0>T: break
            t1=time.time(); r,c=atomo(AT[i]["r"],rng,300)
            print(i,"certificado" if r else "NO "+str(c)[:150],"%.1f s"%(time.time()-t1),flush=True)
            if r: out.write(forma(i,[(n,k,[[z,C,list(a.items()),d] for z,C,a,d in o]) for n,k,o in c])+"\n"); out.flush()
