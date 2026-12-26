#!/usr/bin/env python3
"""Certificados por conos de las redes que resisten a conos_dificiles.py. Dos cambios: (1) el certificado se elige con una tabla de muestras fijas del cono; (2) el signo de cada
factor, también condicionado a las hipótesis del caso, se prueba por subdivisión exacta (src/celdas.cpp) y no solo con coeficientes del mismo signo.
Cada hoja: [z, [C, w], hipótesis, deducidos], y cada signo deducido lleva el árbol de celdas, que verifica_conos4.py recorre con programa propio.
Uso: CELDAS=celdas.so MUESTRAS=muestras.so PYTHONPATH=scripts python3 scripts/conos_celdas.py pendientes.txt salida.jsonl segundos parte partes
 pendientes.txt: id cono n0 n1 n2 n3 (numeración de la imagen de la red)"""
import sys; ARG=sys.argv[:]; sys.argv=['x']
import ctypes,signal,time,json,os,itertools
from collections import Counter
import numpy as np
import no_biestables4 as z, no_biestables_conos as nb, signo_celdas as sc
from no_biestables_conos import EST,CT,det
LC=ctypes.CDLL(os.environ["CELDAS"]); LM=ctypes.CDLL(os.environ["MUESTRAS"]); LM.muestras.argtypes=[ctypes.c_void_p,ctypes.c_int,ctypes.c_int,ctypes.c_void_p,ctypes.c_int,ctypes.c_void_p,ctypes.c_int,ctypes.c_void_p]
ES=sorted(itertools.product((-2,-1,0,1,2),repeat=3),key=lambda e:(sum(map(abs,e)),e)); ES=[e for e in ES if sum(map(abs,e))<=3]; NW=2+len(ES)
CS=sorted(itertools.combinations(range(10),5),key=lambda c:sum(1<<a for a in c))
def peso(w): return (0,0,0,-2) if w==0 else (0,0,0,-3) if w==1 else None if not any(ES[w-2]) else tuple(-x for x in ES[w-2])+(-1,)
COSTO=np.array([len(CS)*0+(0 if w<2 else 1+sum(map(abs,ES[w-2]))) for _ in CS for w in range(NW)])
def pide(V,lim=400,prof=30):
    o=[str(len(V))]
    for A in V:
        nz=[(e,int(x)) for e,x in np.ndenumerate(A) if x]; o.append("%d %d %d %d"%(*A.shape,len(nz))); o+=["%d %d %d %d"%(*e,c) for e,c in nz]
    b=ctypes.create_string_buffer(1<<20); r=LC.celdas("\n".join(o).encode(),b,1<<20,lim,prof); return r,b.value.decode()
def identidad(V,TL=2.0):
    """h·V[0] = suma M_j V[j] + N con h, M_j, N de coeficientes >= 0 (h no nulo), o None: [[términos de h],[términos de M_1],...]"""
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    from fractions import Fraction as Fr
    from math import lcm
    D=[{e:int(x) for e,x in np.ndenumerate(A) if x} for A in V]; f=D[0]; mf=[max(e[i] for e in f) for i in range(3)]; esc=[max(map(abs,d.values())) for d in D]
    for ex in (0,1):
        top=[m+ex for m in mf]; et=[]; cols=[]
        for mo in itertools.product(range(ex+1),repeat=3): et.append((-1,mo)); cols.append({tuple(a+b for a,b in zip(e,mo)):-x for e,x in f.items()})
        nh=len(cols)
        for j,h in enumerate(D[1:]):
            mh=[max(e[i] for e in h) for i in range(3)]
            if any(a>b for a,b in zip(mh,top)): continue
            for mo in itertools.product(*[range(a-b+1) for a,b in zip(top,mh)]): et.append((j,mo)); cols.append({tuple(a+b for a,b in zip(e,mo)):x for e,x in h.items()})
        if len(cols)==nh or sum(map(len,cols))>400000: continue
        idx={}; I=[];J_=[];Va=[]; q=[esc[0] if t<0 else esc[t+1] for t,_ in et]
        for j,co in enumerate(cols):
            for e,x in co.items(): I.append(idx.setdefault(e,len(idx))); J_.append(j); Va.append(x/q[j])
        nr,nc=len(idx),len(cols); A0=coo_matrix((np.array(Va+[1.]*nr),(I+list(range(nr)),J_+list(range(nc,nc+nr)))),shape=(nr,nc+nr)).tocsr()
        r=linprog(np.concatenate([np.full(nc,1e-4),-np.ones(nr)]),A_ub=A0,b_ub=np.zeros(nr),A_eq=coo_matrix(([1.]*nh,([0]*nh,list(range(nh)))),shape=(1,nc+nr)),b_eq=[1.],bounds=[(0,None)]*nc+[(0,1e-3)]*nr,method=os.environ.get('LPM','highs'),options={'time_limit':TL})
        if r.x is None: continue
        for den in (60,10**5,10**8):
            m=[Fr(float(x)).limit_denominator(den)*Fr(esc[0],q[j]) for j,x in enumerate(r.x[:nc])]; w=lcm(*[x.denominator for x in m]); m=[int(x*w) for x in m]; ac={}
            for j,co in enumerate(cols):
                if m[j]:
                    for e,x in co.items(): ac[e]=ac.get(e,0)-m[j]*x
            if any(m[:nh]) and min(ac.values(),default=0)>=0: return [[[list(mo),x] for (t,mo),x in zip(et,m) if t==j and x] for j in range(-1,len(V)-1)]
    return None
def arbol(V,prof,lim=60):
    """árbol de celdas con identidades: texto (celdas.cpp) | ["I", identidad] | ["C", corte, izquierda, derecha]; None si no sale; -1 si es falso"""
    r,t=pide(V,lim)
    if r==1: return t
    if r==-1: return -1
    if len(V)>1:
        t=identidad(V)
        if t: return ["I",t]
    if prof==0: return None
    m=None
    for co in range(6):
        c_=sc.CORTES[co]; P=[sc.corta(A,c_) for A in V]; P=[[sc.recorta(x[l]) for x in P] for l in (0,1)]; v=0
        for l in (0,1): v+=min([float((P[l][0]<0).sum())/max(1,(P[l][0]!=0).sum())]+[float((h>0).sum())/max(1,(h!=0).sum()) for h in P[l][1:]])
        v+=0.02*(co>2)
        if m is None or v<m[0]: m=(v,co,P)
    o=["C",m[1]]
    for l in (0,1):
        x=arbol(m[2][l],prof-1,lim)
        if x is None or x==-1: return x
        o.append(x)
    return o
class Cono:
    def __init__(s,n,k,ns=1600,sem=1):
        s.n=tuple(n); s.k=k; s.red=nb.Red(s.n); s.red=z.RedC(s.n) if hasattr(z,'RedC') else s.red; g=np.random.default_rng([sem,k,*n]); s.T=np.exp(g.normal(size=(ns,3))*np.array([1,2,3,1.5])[np.arange(ns)%4][:,None]); s.ten={}; s.vec={}; s.no=set(); s.log=Counter()
        a=(ctypes.c_int*4)(*n); E=np.array(ES,dtype=np.int32); b=np.zeros((ns,len(CS)*NW),dtype=np.uint8); T=np.ascontiguousarray(s.T); LM.muestras(a,4,k,T.ctypes.data,ns,E.ctypes.data,len(ES),b.ctypes.data); s.b=b.astype(bool)
    def tensor(s,it):
        if it not in s.ten: s.ten[it]=sc.tensor(list(it),EST[s.k])
        return s.ten[it]
    def signos(s,it):
        if it not in s.vec:
            A=s.tensor(it); m=max(abs(x) for x in A.flat); W=(A/m).astype(float) if m>10**300 else A.astype(float); P=[s.T[:,h][:,None]**np.arange(A.shape[h]) for h in range(3)]
            f=lambda W:np.einsum('ncb,nb->nc',np.einsum('abc,na->ncb',W,P[0],optimize=True),P[1]); v=(f(W)*P[2]).sum(1); a=(f(abs(W))*P[2]).sum(1); s.vec[it]=np.where(v>1e-10*a,1,np.where(v<-1e-10*a,-1,0)).astype(np.int8)
        return s.vec[it]
    def prueba(s,it,q,asu,lim=400):
        """árbol que prueba q f >= 0 donde se cumplen las hipótesis, o None. it None: que no se cumplen nunca juntas"""
        k=(it,q,tuple(asu.items()))
        if k in s.no: return None
        t=arbol([np.full((1,1,1),-1,dtype=object) if it is None else q*s.tensor(it)]+[c*s.tensor(h) for h,c in asu.items()],3 if asu else 0,lim if not asu else 60)
        if t is None or t==-1: s.no.add(k); s.log['prueba','falso' if t==-1 else 'sin prueba']+=1; return None
        return t
    def hoja(s,x,mask,asu):
        """hoja con el certificado x, o (None, factor que conviene suponer)"""
        C=CS[x//NW]; w=peso(x%NW); usa={}; cam=[]
        class H(dict):
            def get(h,it,d=None):
                if it in asu: return asu[it]
                v=s.signos(it)[mask]; p,n=(v>0).any(),(v<0).any()
                if p==n:
                    if it not in cam: cam.append(it)
                    return None
                usa[it]=1 if p else -1; return usa[it]
        r,u=s.red.exacto((C,w),s.k,H())
        if r is None: s.log['cambia' if cam else 'negativo']+=1; return None,cam
        der=[]
        for it,q in usa.items():
            t=s.prueba(it,q,asu)
            if t is None: return None,[]
            der.append([[[list(e),c] for e,c in it],q,["celdas",t]])
        lis=[[[list(e),c] for e,c in it],0] if 0 else [[[[list(e),c] for e,c in it],q] for it,q in asu.items()]
        return [r,[list(C),None if w is None else list(w)],lis,der],[]
    def nodo(s,mask,asu,prof):
        if asu and mask.sum()<8:
            t=s.prueba(None,1,asu)
            if t is not None: return [["vac",[[],None],[[[[list(e),c] for e,c in it],q] for it,q in asu.items()],[["celdas",t]]]]
        if not mask.any(): s.log['sin muestras']+=1; return None
        cob=s.b[mask].sum(0); tot=int(mask.sum()); ll=np.nonzero(cob==tot)[0]; ll=ll[np.argsort(COSTO[ll],kind='stable')]; pool=Counter(); vis=0
        for x in ll[:s.intentos]:
            h,cam=s.hoja(int(x),mask,asu)
            if h: return [h]
            for f in cam: pool[f]+=1
        if prof==0: s.log['profundidad']+=1; return None
        if not pool or len(ll)==0:   # factores de los mejores certificados parciales
            o=np.argsort(-cob*1000+COSTO,kind='stable')[:12]
            for x in o:
                for f in s.factores(int(x),mask): pool[f]+=1
        m=None; med=lambda M:(lambda c:(c.max(),))(s.b[M].sum(0))[0]/max(1,M.sum()) if M.any() else 1.0
        for f in list(pool)[:60]:
            if f in asu: continue
            v=s.signos(f); a,b=mask&(v>0),mask&(v<0)
            if not a.any() or not b.any(): continue
            q=(med(a)+med(b))-0.002*len(f)+0.02*pool[f]
            if m is None or q>m[0]: m=(q,f,a,b)
        if m is None: s.log['sin corte']+=1; return None
        o=[]
        for q,M in ((1,m[2]),(-1,m[3])):
            r=s.nodo(M,{**asu,m[1]:q},prof-1)
            if r is None: return None
            o+=r
        return o
    def factores(s,x,mask):
        C=CS[x//NW]; o=[]
        for a in s.red.alfa(C):
            if a!=0:
                for it,mu in nb.fact(a)[1]:
                    if mu%2 and len(it)>1: v=s.signos(it)[mask]; o+=[it] if (v>0).any() and (v<0).any() else []
        return o
    intentos=8
def corre(n,k,T,prof=6):
    signal.signal(signal.SIGALRM,z.alarma); t0=time.time(); c=None; r=None; signal.setitimer(signal.ITIMER_REAL,T,1)
    try: c=Cono(n,k); r=c.nodo(np.ones(len(c.T),bool),{},prof); m="resuelto" if r else "no"
    except TimeoutError: m="tiempo"
    signal.signal(signal.SIGALRM,signal.SIG_IGN); signal.setitimer(signal.ITIMER_REAL,0); nb.FAC.clear() if len(nb.FAC)>50000 else None
    return r,m,time.time()-t0,(dict(c.log),int(c.b.all(0).sum()),int((~c.b.any(1)).sum())) if c else {}
if __name__=="__main__":
    from cuenta import balance
    J=[tuple(map(int,l.split())) for l in open(ARG[1])]; F=ARG[2]; T=float(ARG[3]); pa,ps=int(ARG[4]),int(ARG[5]); J=J[pa::ps]; ya={(json.loads(l)[0],tuple(json.loads(l)[1][0]),json.loads(l)[1][1]) for l in open(F)} if os.path.exists(F) else set(); q=Counter(); ok=0
    for i,k,*n in J:
        if (i,tuple(n),k) in ya: q['ya resuelto en '+F]+=1; continue
        r,m,t,lo=corre(n,k,T)
        if r: ok+=1; open(F,'a').write(json.dumps([i,[n,k,r]],separators=(",",":"))+"\n")
        else: q['sin resolver: '+m]+=1
        print(i,k,n,m,len(r) if r else 0,"%.0fs"%t,lo,flush=True)
    balance(f"conos_celdas, parte {pa} de {ps} (conos pendientes -> resueltos)",len(J),ok,q)
