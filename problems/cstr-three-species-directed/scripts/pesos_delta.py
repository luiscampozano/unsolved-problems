"""Candidatos con el peso Delta para no_biestables4.py: en un punto racional l, qué conjuntos C de desigualdades y qué pesos l^e Delta(x), Delta(y) dan todos los
coeficientes del signo bueno. Solo propone; lo exacto va en no_biestables4.py y lo comprueba verifica_conos4.py."""
import itertools,os
from functools import lru_cache
from base import *
from no_biestables_conos import EST_S
import polinomio4 as P4
from flint import fmpq, fmpq_mpoly_ctx
QM=fmpq_mpoly_ctx.get(['M%d'%i for i in range(12)],'lex'); MM=QM.gens()
def det(M):
    if len(M)==1: return M[0][0]
    o=fmpq(0)
    for j in range(len(M)):
        if M[0][j]!=0: o=o+(-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]])
    return o
WS=[w for w in itertools.product((-1,0,1),repeat=3) if sum(map(abs,w))<=int(os.environ.get("PESO",0))]; dls=lru_cache(None)(P4.deltas)
def candidatos(n,k,l,Ws=WS):
    m=len(n); lq=[fmpq(int(round(x*64)) or 1,64) for x in l]; mo=lambda a:lq[0]**a[0]*lq[1]**a[1]*lq[2]**a[2]; sv=EST_S[k]; H=[]
    for t in range(m): H.append([fmpq(int(t==j)) for j in range(m)])
    A=[[D[r][i]*(mo(RX[r][0])-1)*sv[i] for r in n] for i in range(3)]; B=[[D[r][i]*(mo(RX[r][0])-lq[i])*sv[i] for r in n] for i in range(3)]; H+=A+B; o=set(); s=sv[0]*sv[1]*sv[2]
    dl=[(10+j,e,De) for j,(e,_,De) in enumerate(dls(n))]
    for C in itertools.combinations(range(m+6),m+1):
        al=[det([H[a] for a in C if a!=j])*(-1)**p for p,j in enumerate(C)]
        if not any(al): continue
        I_=[j for j in range(m+1) if al[j]>0]; Jn=[j for j in range(m+1) if al[j]<0]; Z=[j for j in range(m+1) if al[j]==0]
        if not I_ or not Jn: o.add((0,(C,None))); continue
        gs=[]
        for i,j in [(i,j) for i in I_ for j in Jn]+[(I_[0],q) for q in Z]:
            M=[H[a] for p,a in enumerate(C) if p not in (i,j)]; g=[det([r[:c]+r[c+1:] for r in M])*(-1)**c for c in range(m)]; w=sum(x*y for x,y in zip(H[C[j]],g))
            if w==0: gs=None; break
            gs.append([x*(1 if w>0 else -1) for x in g])
        if not gs or len(gs)>9: continue
        K=[sum((MM[p]*g[c] for p,g in enumerate(gs)),QM.constant(0)) for c in range(m)]; d=[sum((K[t]*(A[i][t]*sv[i]/(lq[i]-1)) for t in range(m)),QM.constant(0)) for i in range(3)]; dt=[]
        for z in ([fmpq(1)]*3,lq):
            J=[[QM.constant(0)]*3 for _ in range(3)]
            for i in range(3):
                J[i][i]=J[i][i]-d[i]
                for t,r in enumerate(n):
                    for j in range(3):
                        if RX[r][0][j] and D[r][i]:
                            c=fmpq(RX[r][0][j]*D[r][i])
                            for h in range(3): c*=z[h]**(RX[r][0][h]-(h==j))
                            J[i][j]=J[i][j]+K[t]*c
            dt.append(P4.det(J))
        for idx,e,De in dl:
            v=[De.to_dict(),]; W=[]
            for z in (fmpq(1),lq[e]):
                q=QM.constant(0)
                for x,c in v[0].items():
                    t=QM.constant(int(c))*z**int(x[0])
                    for i in range(3):
                        if x[1+i]: raise ValueError
                        if x[4+i]: t=t*d[i]**int(x[4+i])
                        if x[7+i]: t=t*K[i]**int(x[7+i])
                    if x[10]: t=t*K[3]**int(x[10])
                    q=q+t
                W.append(q*dt[len(W)])
            a,b=[x.to_dict() for x in W]; ks=set(a)|set(b); lo=None; hi=None; mal=False   # a+w b >=0
            for x in ks:
                p,q=a.get(x,fmpq(0)),b.get(x,fmpq(0))
                if q>0: w=-p/q; lo=w if lo is None or w>lo else lo
                elif q<0: w=p/-q; hi=w if hi is None or w<hi else hi
                elif p<0: mal=True
            if mal: continue
            for w in Ws:
                x=lq[0]**w[0]*lq[1]**w[1]*lq[2]**w[2]
                if (lo is None or x>=lo) and (hi is None or x<=hi): o.add((len(gs)+sum(map(abs,w)),(C,(*w,idx))))
    return o
