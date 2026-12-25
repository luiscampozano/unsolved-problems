#!/usr/bin/env python3
"""Buscador de redes biestables (numérico, solo propone; certifica scripts/biestables.py). Para cocientes l al azar toma constantes k dentro del cono
que da dos estados estacionarios (así todo punto probado tiene dos estados) y mejora por mutación el margen de Routh-Hurwitz en los dos.
Uso: [REDES=catalog/redes3.json] python3 scripts/busca_cono.py id,id,... parte partes semilla puntos repeticiones
Salida: id margen log(y1..y3) log(k1..kn); las líneas con # no son candidatos."""
from no_biestables_conos import *
def rayos(H,tol=1e-9):
    H=H/np.linalg.norm(H,axis=1)[:,None].clip(1e-300); q=H.shape[1]; R=[]
    H=H[np.linalg.norm(H,axis=1)>.5]
    cs=np.array(list(itertools.combinations(range(len(H)),q-1)))
    M=H[cs]; g=np.stack([(-1)**j*np.linalg.det(np.delete(M,j,axis=2)) for j in range(q)],axis=1)
    nn=np.linalg.norm(g,axis=1); g=g[nn>1e-10]/nn[nn>1e-10][:,None]
    for sg in (1,-1):
        x=sg*g; ok=(x@H.T>-tol).all(1)
        for y in x[ok]:
            if not any(np.abs(y-z).max()<1e-7 for z in R): R.append(y)
    return np.array(R)
def batch(n,l):
    m=len(n); A=np.array([RX[r][0] for r in n],float); Dl=np.array([D[r] for r in n],float)
    mo=np.exp(np.log(l)@A.T); v=l-1; s=np.sign(v); a=Dl[None]*(mo-1)[:,:,None]; b=a-Dl[None]*v[:,None,:]
    H=np.concatenate([np.broadcast_to(np.eye(m),(len(l),m,m)),(a*s[:,None]).transpose(0,2,1),(b*s[:,None]).transpose(0,2,1)],axis=1)
    return H,A,Dl,mo,a,v
def evalua(n,act,X,obj):
    l=np.exp(X[:,:3]); H,A,Dl,mo,a,v=batch(n,l); M=H[:,act]; ok=np.abs(np.linalg.det(M))>1e-13; ok&=np.abs(v).min(1)>1e-3
    M[~ok]=np.eye(len(n)); t=np.exp(X[:,3:]); k=np.linalg.solve(M,t[:,:,None])[:,:,0]; ok&=(np.einsum('sij,sj->si',H,k)>0).all(1)
    d=np.einsum('sri,sr->si',a,k)/v; out=np.full(len(X),9.); dt=np.full(len(X),-9.)
    for z,mm in ((np.ones_like(l),np.ones_like(mo)),(l,mo)):
        J=np.einsum('sr,ri,sr,rj->sij',k,Dl,mm,A)/z[:,None,:]; J[:,range(3),range(3)]-=d
        # escala: x_j normalizado por fila/columna
        e=np.abs(J).sum((1,2)); a1=-np.trace(J,axis1=1,axis2=2); a3=-np.linalg.det(J); a2=(a1**2-np.einsum('sij,sji->s',J,J))/2
        ab=np.abs(J); perm=sum(ab[:,0,p[0]]*ab[:,1,p[1]]*ab[:,2,p[2]] for p in PER)
        dt=np.maximum(dt,-a3/perm); q=np.maximum(-a3/perm,-(a1*a2-a3)/(np.abs(a1*a2)+np.abs(a3)+1e-300)); q=np.maximum(q,-a1/e)
        out=np.where(out==9,-9,out); out=np.maximum(out,q)
    t=out if obj==0 else dt; t[~ok]=9
    return t,k,l
def busca(i,rng,m=8000,rep=3,its=30,obj=0):
    N=AT[i]['r']; best=(9,); vis=set()
    for q in PR:
        n=tuple(q[r] for r in N)
        if frozenset(n) in vis: continue
        vis.add(frozenset(n)); mm=sum(1<<r for r in n); acts=Counter(); st=[]
        for k in range(20):
            if any(mm&~s==0 for s in REG[k]): continue
            R=np.array(EST[k],float)
            for _ in range(12):
                l=np.exp((rng.exponential(size=3)*rng.choice([.1,.4,1,2]))@R)
                if abs(l-1).min()<1e-2 or max(l.max(),1/l.min())>1e4: continue
                H,_,_=mats(n,l); g=rayos(H)
                if len(g)<len(n): continue
                Hn=H/np.linalg.norm(H,axis=1)[:,None].clip(1e-300); ac=[]
                for r in rng.permutation(len(H)):   # n caras independientes del cono: sus holguras son las coordenadas
                    if len(ac)<len(n) and (np.abs(g@Hn[r])<1e-7).sum()>=len(n)-1 and np.linalg.matrix_rank(Hn[ac+[int(r)]],1e-6)==len(ac)+1: ac.append(int(r))
                if len(ac)==len(n): ac=tuple(sorted(ac)); acts[ac]+=1; st.append((ac,np.log(l)))
        for ac in acts:
            L0=np.array([x for a,x in st if a==ac])
            for _ in range(rep):
                c=np.concatenate([L0[rng.integers(len(L0),size=m)],rng.normal(size=(m,len(n)))*3],axis=1); first=True
                for it in range(its):
                    X=c if first else c[rng.integers(len(c),size=m)]+rng.normal(size=(m,3+len(n)))*rng.choice([.003,.02,.1,.4,1.5],size=(m,1))
                    first=False; X[:,:3]=X[:,:3].clip(-12,12); t,k,l=evalua(n,list(ac),X,obj); j=np.argsort(t)[:150]
                    if t[j[0]]<best[0]: 
                        best=(t[j[0]],q,l[j[0]],k[j[0]],ac)
                    c=X[j]
    return best
if __name__=="__main__":
    ids=[int(x) for x in sys.argv[1].split(',')]; pa,ps,sem,m,rep=map(int,sys.argv[2:7]); rng=np.random.default_rng(sem)
    for i in ids[pa::ps]:
        b=busca(i,rng,m,rep)
        if b[0]==9: print('#',i,'nada',flush=True); continue
        q=b[1]; p=PERMS[PR.index(q)]; l=[b[2][p[a]] for a in range(3)]
        print(('' if b[0]<-1e-9 else '# ')+f'{i} {-b[0]:.3e}',*('%.12g'%v for v in list(np.log(l))+list(np.log(np.maximum(b[3],1e-300)))),flush=True)
