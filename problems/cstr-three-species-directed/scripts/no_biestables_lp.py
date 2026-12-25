#!/usr/bin/env python3
"""Segunda pasada de scripts/no_biestables.py: usa además que entradas y salidas son positivas. (Calculado; no está en Lean.)
Con s_i = signo(l_i-1), son positivas s_i A_i y s_i B_i (paper, ecuación 2). Se factoriza c2·|producto de v_i|, se apartan los factores de signo
conocido en la región y para cada factor restante F se busca escribir
   F = suma de m·(monomio en K)·l^e·(diferencias de monomios en l, positivas en la región)·(uno de esos balances, o el producto de dos) + resto,   m >= 0,
con programación lineal en puntos de muestra; después se redondean los m a fracciones y el resto se comprueba EXACTO: con X=1+p, Y=1+q, Z=1+r
todos sus coeficientes son >= 0 en cada región. Entonces c2 >= 0 y el átomo no es biestable. La programación lineal solo propone.
Uso: python3 scripts/no_biestables_lp.py ids.json parte partes segundos  -> una línea por átomo
     python3 scripts/no_biestables_lp.py une salida1 ...                  -> agrega los decididos al catálogo
     python3 scripts/no_biestables_lp.py comprueba [procesos]             -> vuelve a certificar los del catálogo"""
import sys,json,time,itertools
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from no_biestables import *
rng=np.random.default_rng(5)
LEX=[e for e in itertools.product(range(4),repeat=3) if sum(e)<=4]
def ld(P):
    o={}
    for e,c in P.to_dict().items(): e=tuple(map(int,e)); o.setdefault(e[3:],{})[e[:3]]=int(c)
    return o
def cons(n,E,sv):
    out=[]
    for i in range(3):
        if i in E: continue
        for w in (0,1):
            P=C.constant(0)
            for k,r in zip(K,n):
                if D[r][i]:
                    t=C.constant(1)
                    for j in range(3): t=t*L[j]**RX[r][0][j]
                    P=P+k*(D[r][i]*sv[i])*(t-(L[i] if w else 1))
            if P!=0: out.append((i,P,ld(P)))
    return out
VER=False
def mon(lm,e): return lm[:,0]**e[0]*lm[:,1]**e[1]*lm[:,2]**e[2]
def pmon(e): return L[0]**e[0]*L[1]**e[1]*L[2]**e[2]
def deg(S1): return sum(max(sum(x),sum(y)) for x,y in S1)
def binomios(regs):
    """Diferencias de monomios que son positivas en todas las regiones dadas, sin factor común."""
    o=set()
    for a,b in itertools.permutations(CX,2):
        if all(min(a[i],b[i])==0 for i in range(3)) and all(sum(R[j][i]*(a[i]-b[i]) for i in range(3))>=0 for R in regs for j in range(3)): o.add((a,b))
    return sorted(o)
def ev(d,lm): return sum(c*lm[:,0]**e[0]*lm[:,1]**e[1]*lm[:,2]**e[2] for e,c in d.items())
def pr(a,b):
    o={}
    for k,h in a.items():
        for k2,h2 in b.items():
            q=o.setdefault(tuple(x+y for x,y in zip(k,k2)),{})
            for e,c in h.items():
                for e2,c2_ in h2.items(): z=tuple(x+y for x,y in zip(e,e2)); q[z]=q.get(z,0)+c*c2_
    return {k:{e:c for e,c in h.items() if c} for k,h in o.items() if any(h.values())}
def intenta(Pf,E,sv,regs,n,G):
    for np_ in (0,1,2):
        r=intenta1(Pf,E,sv,regs,n,G,np_)
        if r: return True
    return False
def intenta1(Pf,E,sv,regs,n,G,np_,mas=0):
    P=ld(Pf); mxd=max(sum(e) for g in P.values() for e in g)+mas; DK=max(sum(k) for k in P); nk=len(n)
    m=max(8,(120 if len(P)<12 else 60)//len(regs)); pts=[]
    for R in regs:
        t=rng.exponential(size=(m,3))*rng.choice([.05,.3,1,3],size=(m,3)); pts.append(np.exp(np.maximum(t,1e-3)@np.array(R,float)))
    lm=np.concatenate(pts); lm=lm[(lm.max(1)<1e6)&(lm.min(1)>1e-6)]
    if len(lm)<5: return None
    # generadores: un balance, o el producto de dos
    GG=[(d,g) for _,g,d in G]
    if DK>=2: GG+=[(pr(G[a][2],G[b][2]),G[a][1]*G[b][1]) for a in range(len(G)) for b in range(a,len(G))]
    BI=binomios(regs); dgs=[max(sum(e) for h in d.values() for e in h) for d,_ in GG]; rem=max(mxd-min(dgs),0); MU=[]
    for t in range(np_+1):
        for S1 in itertools.combinations_with_replacement(BI,t):
            if deg(S1)>rem: continue
            vS=np.ones(len(lm))
            for x,y in S1: vS=vS*(mon(lm,x)-mon(lm,y))
            for e in LEX:
                if deg(S1)+sum(e)<=rem: MU.append((S1,e,vS*mon(lm,e)))
    cols=[]; keys={k:i for i,k in enumerate(P)}
    for ig,(d,g) in enumerate(GG):
        gd=max(sum(k) for k in d); r=DK-gd
        if r<0: continue
        gv={k:ev(h,lm) for k,h in d.items()}
        for c in itertools.combinations_with_replacement(range(nk),r):
            ab=tuple(c.count(z) for z in range(nk))+(0,)*(8-nk)
            for k in d: keys.setdefault(tuple(x+y for x,y in zip(ab,k)),len(keys))
            for S1,e,mv in MU:
                if deg(S1)+sum(e)+dgs[ig]<=max(mxd,dgs[ig]): cols.append((ig,ab,S1,e,gv,mv))
    if not cols or len(cols)*len(lm)*len(keys)>3e7: return None
    M=len(lm); A=np.zeros((M*len(keys),len(cols))); b=np.zeros(M*len(keys))
    for k,h in P.items(): b[M*keys[k]:M*(keys[k]+1)]=ev(h,lm)
    for j,(ig,ab,S1,e,gv,mv) in enumerate(cols):
        for k,g in gv.items(): q=keys[tuple(x+y for x,y in zip(ab,k))]; A[M*q:M*(q+1),j]+=g*mv
    s=1/np.maximum(np.maximum(np.abs(A).max(1),np.abs(b)),1e-300)
    A*=s[:,None]; cs=1/np.maximum(np.abs(A).max(0),1e-300); A*=cs
    r=linprog(np.ones(len(cols)),A_ub=A,b_ub=b*s+1e-10,bounds=(0,None),method="highs",options={"time_limit":10})
    if r.x is not None: r.x=r.x*cs
    if VER: print("   LP",r.status,A.shape,[round(float(x),4) for x in r.x if x>1e-7][:14] if r.x is not None else "")
    if r.x is None: return False
    for den in (1,2,6,60):
        m_=[(c,F(float(x)).limit_denominator(den)) for c,x in zip(cols,r.x) if x>1e-7]; dc=1
        for _,x in m_: dc=int(np.lcm(dc,x.denominator))
        Q=Pf*dc
        for (ig,ab,S1,e,_,_),x in m_:
            if x==0: continue
            assert x>0; t=C.constant(int(x*dc))
            for z in range(5): t=t*K[z]**ab[z]
            for z in range(3): t=t*L[z]**e[z]
            for x_,y_ in S1: t=t*(pmon(x_)-pmon(y_))
            Q=Q-t*GG[ig][1]
        Qd=Q.to_dict()
        if all(nonneg(Qd,R,E,1) for R in regs): return True
    return False
def signo(Pf,E,sv,regs,n,G):
    """¿Pf >= 0 en todas esas regiones, con las entradas y salidas positivas? Se factoriza y se decide el signo de cada factor."""
    if Pf==0: return True
    c,fs=Pf.factor(); sg=1 if c>0 else -1; dud=[]
    for f,m in fs:
        if m%2==0: continue
        d=f.to_dict(); e=(-f).to_dict()
        if all(nonneg(d,R,E,1) for R in regs): continue
        if all(nonneg(e,R,E,1) for R in regs): sg=-sg; continue
        dud.append(f)
    if not dud: return sg>0
    if len(dud)==1: return intenta(dud[0]*sg,E,sv,regs,n,G) is True
    for f in dud:
        if intenta(f,E,sv,regs,n,G) is True: continue
        if intenta(-f,E,sv,regs,n,G) is True: sg=-sg; continue
        break
    else: return sg>0
    Q=C.constant(sg)
    for f in dud: Q=Q*f
    return intenta(Q,E,sv,regs,n,G) is True
def decide_lp(N,T=40):
    vis=set(); t0=time.time(); nl=0
    for q in PR:
        n=tuple(q[r] for r in N)
        if frozenset(n) in vis: continue
        vis.add(frozenset(n)); m=sum(1<<r for r in n); gr={}
        for k,R in enumerate(EST):
            if any(m&~s==0 for s in REG[k]): continue
            sv=tuple(0 if not any(R[j][i] for j in range(3)) else -1 if min(R[j][i] for j in range(3))<0 else 1 for i in range(3))
            gr.setdefault(sv,[]).append(R)
        for sv,regs in sorted(gr.items()):
            E=tuple(i for i in range(3) if sv[i]==0); sg=int(np.prod([x for x in sv if x])); Pf=c2n(n,E)*sg; Pd=Pf.to_dict()
            regs=[R for R in regs if not nonneg(Pd,R,E,1)]
            if not regs: continue
            G=cons(n,E,sv); nl+=1
            if signo(Pf,E,sv,regs,n,G): continue
            for R in regs:
                if time.time()-t0>T: return "tiempo",nl
                nl+=1
                if not signo(Pf,E,sv,[R],n,G): return "no",nl
    return "lp",nl
def une(fs):
    """Agrega a catalog/no_biestables.json los átomos decididos aquí y el 113 (prueba a mano, scripts/atomo113.py)."""
    R=json.load(open("catalog/no_biestables.json")); B={b["id"] for b in json.load(open("catalog/biestables.json"))}
    for f in fs:
        for x in open(f):
            x=x.split()
            if len(x)==4 and x[1]=="lp": R.setdefault(x[0],"lp")
    R.setdefault("113","mano"); ch={int(i) for i in R}&B; print("choques con los biestables:",len(ch)); assert not ch
    json.dump(R,open("catalog/no_biestables.json","w"),indent=0); print("no biestables:",len(R),"| sin decidir:",1292-len(R)-len(B))
if __name__=="__main__":
    if sys.argv[1]=="comprueba":
        from multiprocessing import Pool
        AT={a["id"]:a for a in json.load(open("catalog/atomos.json"))}; ids=[int(i) for i,r in json.load(open("catalog/no_biestables.json")).items() if r=="lp"]
        with Pool(int(sys.argv[2]) if len(sys.argv)>2 else 4) as P: r=P.map(decide_lp,[AT[i]["r"] for i in ids],chunksize=1)
        mal=[i for i,x in zip(ids,r) if x[0]!="lp"]; print("confirmados:",len(ids)-len(mal),"de",len(ids),"| faltan:",mal); sys.exit(bool(mal))
    if sys.argv[1]=="une": une(sys.argv[2:]); sys.exit()
    AT={a["id"]:a for a in json.load(open("catalog/atomos.json"))}; ids=json.load(open(sys.argv[1])); pa,ps,T=map(int,sys.argv[2:5]); t=time.time()
    for i in ids[pa::ps]:
        if time.time()-t>T: break
        t1=time.time(); print(i,*decide_lp(AT[i]["r"]),round(time.time()-t1,1),flush=True)
