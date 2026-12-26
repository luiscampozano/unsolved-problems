#!/usr/bin/env python3
"""Redes de cuatro reacciones que NO son biestables: certificados por conos con pesos. Igual que no_biestables_conos.py, pero con la criba numérica en C++
(src/candidatos.cpp) y con  P det J(x) + Q det J(y)  en lugar de la suma simple, P,Q>=0 y no los dos nulos. Pesos w=(e0,e1,e2,c):
  c=-1: P = l^e, Q = 1.
  c=i : P = W_i(y) l^e, Q = W_i(x), con W_i(z) = (u_i + producción de i por las reacciones sin i en el reactivo)/z_i, que es positivo.
c=-2: P = 1, Q = 0 (el determinante de x ya es >= 0 él solo).   c=-3: P = 0, Q = 1.
c=10+j: P = Delta_j(x) l^e, Q = Delta_j(y), con Delta_j el determinante 2x2 de signo fijo número j de polinomio4.deltas(n) (redes difíciles).
(0,0,0,-1) es la suma simple. Si los dos estados fueran estables, los dos determinantes serían negativos y la suma con pesos también.
Uso: python3 scripts/no_biestables4.py ids|todos parte partes segundos salida.jsonl [tope por red]   (redes: catalog/redes4.txt; se puede repetir: salta los hechos)
DIFICIL=1 usa otra estrategia de división en casos, para las redes que no salen con la normal.
En la salida cada hoja lleva [C,w] en lugar de C."""
import sys,os,time,json,itertools,ctypes,subprocess,signal
import numpy as np
import no_biestables_conos as nb
from no_biestables_conos import *
from polinomio4 import deltas
PESOS=[(0,0,0,-1)]+[(*e,-1) for e in itertools.product((-1,0,1),repeat=3) if any(e)]+[(*e,c) for c in range(3) for e in itertools.product((-1,0,1),repeat=3)]+[(0,0,0,-2),(0,0,0,-3)]
def lib():
    so=os.environ.get("CANDIDATOS","/tmp/candidatos.so")
    if not os.path.exists(so): subprocess.run(["g++","-O3","-march=native","-shared","-fPIC","-o",so+str(os.getpid()),"src/candidatos.cpp"],check=True); os.replace(so+str(os.getpid()),so)
    return ctypes.CDLL(so)
LIB=lib(); DP=ctypes.POINTER(ctypes.c_double); dp=lambda a:a.ctypes.data_as(DP); OUT=np.zeros((60000,3),np.int32)
def filasJ(n):
    """v_i J(x)_ij y v_i J(y)_ij en Z[l,t]: con d_i v_i = A_i"""
    J=[[[CT.constant(0)]*3 for _ in range(3)] for _ in range(2)]
    for t,r in enumerate(n):
        a=RX[r][0]; mo=CT.constant(1)
        for i in range(3): mo=mo*Lt[i]**a[i]
        for i in range(3):
            if not D[r][i]: continue
            for j in range(3):
                if a[j]:
                    my=CT.constant(a[j])
                    for h in range(3): my=my*Lt[h]**(a[h]-(h==j))
                    J[0][i][j]=J[0][i][j]+Tt[t]*D[r][i]*a[j]*(Lt[i]-1); J[1][i][j]=J[1][i][j]+Tt[t]*D[r][i]*my*(Lt[i]-1)
            for w in (0,1): J[w][i][i]=J[w][i][i]-Tt[t]*D[r][i]*(mo-1)
    return J
class RedP(Red):
    pesos=PESOS
    def __init__(s,n):
        super().__init__(n); s.P0=s.P; s.pw={}; s.dt=None
    def polinomio(s,w,k):
        """P det J(x)+Q det J(y) por v0 v1 v2 y por un factor positivo en el cono k"""
        if w==(0,0,0,-1): return s.P0
        if w[3]>=10: return s.conDelta(w,k)
        c=w[3]; sv=EST_S[k][c] if c>=0 else 1
        if (w,sv) not in s.pw:
            if s.dt is None: s.dt=[det(J) for J in filasJ(s.n)]
            p=CT.constant(int(c!=-3)); q=CT.constant(int(c!=-2))
            for i in range(3): p=p*Lt[i]**max(w[i],0); q=q*Lt[i]**max(-w[i],0)
            if c>=0:   # u_c v_c = B_c - ... : W_c(z) v_c z_c = B_c + v_c g_c(z)
                gx=CT.constant(0); gy=CT.constant(0)
                for t,r in enumerate(s.n):
                    b=s.H[s.m+3+c][t]; gx=gx+Tt[t]*b; gy=gy+Tt[t]*b
                    if RX[r][0][c]==0 and D[r][c]>0:
                        mo=CT.constant(1)
                        for i in range(3): mo=mo*Lt[i]**RX[r][0][i]
                        gx=gx+Tt[t]*D[r][c]*(Lt[c]-1); gy=gy+Tt[t]*D[r][c]*(Lt[c]-1)*mo
                p=p*gy*sv; q=q*gx*Lt[c]*sv
            s.pw[w,sv]=pasa(p*s.dt[0]+q*s.dt[1])
        return s.pw[w,sv]
    def conDelta(s,w,k):
        if (w,k) in s.pw: return s.pw[w,k]
        if s.dt is None: s.dt=[det(J) for J in filasJ(s.n)]
        if not hasattr(s,'de'): s.de=deltas(s.n)
        e,_,De=s.de[w[3]-10]; T=[(tuple(map(int,x)),int(c)) for x,c in De.to_dict().items()]; mx=[max(x[4+i] for x,_ in T) for i in range(3)]; W=[]; vi=[Lt[i]-1 for i in range(3)]
        A=[sum((Tt[t]*s.H[s.m+i][t] for t in range(s.m)),CT.constant(0)) for i in range(3)]; sg_=1
        for i in range(3): sg_*=EST_S[k][i]**mx[i]
        for z in (CT.constant(1),Lt[e]):   # Delta por el producto de |v_i|^mx_i, con d_i v_i = A_i
            q=CT.constant(0)
            for x,c in T:
                assert not any(x[1:4]); r=CT.constant(c*sg_)*z**x[0]
                for i in range(3): r=r*A[i]**x[4+i]*vi[i]**(mx[i]-x[4+i])
                for t in range(s.m): r=r*Tt[t]**x[7+t]
                q=q+r
            W.append(q)
        p=CT.constant(1); q=CT.constant(1)
        for i in range(3): p=p*Lt[i]**max(w[i],0); q=q*Lt[i]**max(-w[i],0)
        F=pasa(p*W[0]*s.dt[0]+q*W[1]*s.dt[1]); g=CT.constant(0)
        for c in F.values(): g=g.gcd(c)
        x=sg(g,k,{},[])   # factor común en l, de signo fijo en el cono: se quita para que las cuentas sean menores
        if x: F={e_:c//g*x for e_,c in F.items()}
        s.pw[w,k]=F; return F
    def exacto(s,Cw,k,asu):
        C,w=Cw
        s.P=s.P0 if w is None else s.polinomio(w,k)
        return super().exacto(C,k,asu)
    def candidatos(s,l,k):
        H,J1,J2=mats(s.n,l); m=s.m; esc=1/np.abs(H[m:]).max(0).clip(1e-300); v=l-1
        n=len(s.pesos); W1=np.zeros((n,m+1)); W2=np.zeros((n,m+1)); lin={}
        for a,w in enumerate(s.pesos):
            le=l[0]**w[0]*l[1]**w[1]*l[2]**w[2]; c=w[3]
            if c<0: W1[a,0]=le*(c!=-3); W2[a,0]=float(c!=-2)
            else:
                if c not in lin:
                    u=H[m+3+c]*np.sign(v[c])/v[c]; g=np.array([D[r][c] if RX[r][0][c]==0 and D[r][c]>0 else 0 for r in s.n],float); mo=np.array([np.prod(l**np.array(RX[r][0])) for r in s.n]); lin[c]=((u+g*mo)/l[c]*esc,(u+g)*esc)
                W1[a,1:]=lin[c][0]*le; W2[a,1:]=lin[c][1]
        H=H*esc; J1=J1*esc[:,None,None]; J2=J2*esc[:,None,None]; H=H/np.linalg.norm(H,axis=1)[:,None].clip(1e-300)
        H,J1,J2=[np.ascontiguousarray(x,dtype=float) for x in (H,J1,J2)]
        no=LIB.cand(m,dp(H),dp(J1),dp(J2),n,dp(W1),dp(W2),OUT.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),len(OUT)); o=set()
        for mk,r,w in OUT[:no].tolist(): o.add((r+100*(w>0)+1000*(w>0)*(s.pesos[w][3]>=0),(tuple(i for i in range(m+6) if mk>>i&1),None if w<0 else s.pesos[w])))
        return o
nb.Red=RedP
class RedC(RedP):
    """RedP que guarda los polinomios de cada candidato: al dividir en casos solo cambian los signos"""
    def exacto(s,Cw,k,asu):
        if not hasattr(s,"g"): s.g={}; s.f={}
        C,w=Cw; sv=EST_S[k]; m=s.m; unk=[]; cs=lambda a:1 if a<m else sv[(a-m)%3]
        al=[sg(x,k,asu,unk) for x in s.alfa(C)]
        if None in al: return None,unk
        al=tuple(x*cs(a) for x,a in zip(al,C))
        if not any(al): return None,[]
        I=[j for j in range(m+1) if al[j]>0]; Jn=[j for j in range(m+1) if al[j]<0]; Z=[j for j in range(m+1) if al[j]==0]
        if not I or not Jn: return 'inf',[]
        rays=[(i,j) for i in I for j in Jn]+[(I[0],z) for z in Z]
        if len(rays)>12: return None,[]
        gs=[]
        for i,j in rays:
            if (C,i,j) not in s.g:
                g=s.rayo(tuple(a for p,a in enumerate(C) if p not in (i,j))); s.g[C,i,j]=g,sum((x*y for x,y in zip(s.H[C[j]],g)),CT.constant(0))
            g,cj=s.g[C,i,j]; o=sg(cj,k,asu,unk)
            if o is None: return None,unk
            if o==0: return None,[]
            gs.append((g,o*cs(C[j])))
        key=(C,w,al,tuple(o for _,o in gs),tuple(sv))
        if key not in s.f:
            s.f[key]='LENTO'   # si salta la alarma a mitad de cuenta, no se repite
            K_=[sum((aCM(g[r]*o)*Mm[p] for p,(g,o) in enumerate(gs)),CM.constant(0)) for r in range(m)]; Q=CM.constant(0)
            for e,c in (s.P0 if w is None else s.polinomio(w,k)).items():
                t=aCM(c)
                for i in range(m):
                    if e[i]: t=t*K_[i]**e[i]
                Q=Q+t
            por={}
            for e,c in Q.to_dict().items(): e=tuple(map(int,e)); por.setdefault(e[3:],{})[e[:3]+(0,)*5]=int(c)
            v={}
            for d in por.values():
                c,fs=fact(CT.from_dict(d)); v[c,tuple(it for it,x in fs if x%2 and len(it)>1)]=1
            s.f[key]=sorted(v,key=lambda x:len(x[1]))
        if s.f[key]=='LENTO': return None,[]
        want=sv[0]*sv[1]*sv[2]
        for c,fs in s.f[key]:
            u=[]; x=c
            for it in fs:
                q=sg_irr(it,k); q=asu.get(it) if q is None else q
                if q is None: u.append(it)
                else: x*=q
            if u: unk+=u
            elif x*want<0: return None,[]
        return (None,unk) if unk else ('ok',[])
BIN=[]
for e in itertools.product(range(-2,3),repeat=3):
    if e>(0,0,0) and np.gcd.reduce(e)==1: BIN.append(tuple(sorted([(tuple(max(x,0) for x in e),1),(tuple(max(-x,0) for x in e),-1)])))
@lru_cache(None)
def propios(k):
    """binomios que parten el cono k por la mitad: con l = exp(p R0 + q R1 + r R2), los signos de p-q, q-r y p-r (y de p-2q, ...)"""
    R=EST[k]; o=[]; dt=round(np.linalg.det(np.array(R,float)))
    for v in ((1,-1,0),(0,1,-1),(1,0,-1),(1,-2,0),(2,-1,0),(0,1,-2),(0,2,-1),(1,0,-2),(2,0,-1),(1,-1,-1),(-1,1,-1),(-1,-1,1)):
        e=[round(x*dt) for x in np.linalg.solve(np.array(R,float),v)]; g=np.gcd.reduce(e); e=[int(x//g) for x in e]
        o.append(tuple(sorted([(tuple(max(x,0) for x in e),1),(tuple(max(-x,0) for x in e),-1)])))
    return o
def caso2(red,k,asu,rng,prof=0,der=None):
    """Como caso(), para las redes difíciles: prueba primero todos los candidatos con cuentas baratas, usa el programa lineal (implica) solo con los
    mejores y divide por el factor de menor grado que cambia de signo en las muestras"""
    der=dict(der or {}); ls=muestra(k,asu,rng,40,20000 if asu else 4000)
    if not ls: return [('SINMUESTRA',dict(asu))]
    c=Counter()
    for l in ls[:8]:
        for x in red.candidatos(l,k): c[x]+=1
    if os.environ.get("DELTA"):
        import pesos_delta; c=Counter() if os.environ["DELTA"]=="1" else c
        for l in ls[:4]:
            for x in pesos_delta.candidatos(red.n,k,l): c[x]+=1
    if not c: return [('SINCAND',dict(asu))]
    gr=lambda f:(max(sum(abs(a) for a in e) for e,_ in f),len(f)); todo={**der,**asu}; V=[]; SG={}
    def sgs(f):
        if f not in SG: SG[f]={val(f,l)>0 for l in ls}
        return SG[f]
    for (r,C),q in sorted(c.items(),key=lambda x:(-x[1],x[0]))[:120]:
        z,unk=red.exacto(C,k,todo)
        if z: return [(z,C,dict(asu),dict(der))]
        u=list(dict.fromkeys(unk))
        if u: V.append((sum(len(sgs(f))==2 for f in u),max(map(gr,u)),-q,r,C,u))
    if not V: return [('FALLA',dict(asu))]
    V.sort(key=lambda x:(x[0],x[1],x[2],str(x[4])))
    if asu:
        for n2,g,q,r,C,u in V[:12]:
            if n2 or len(u)>6 or g[1]>40: continue
            for _ in range(4):
                nue=[f for f in u if f not in der and implica(asu,f,1 if True in sgs(f) else -1,k)]
                if not nue: break
                for f in nue: der[f]=1 if True in sgs(f) else -1
                z,unk=red.exacto(C,k,{**der,**asu})
                if z: return [(z,C,dict(asu),dict(der))]
                u=list(dict.fromkeys(unk))
                if not u or any(len(sgs(f))==2 for f in u): break
    if prof>=9: return [('FALLA',dict(asu))]
    dos={f for v in V for f in v[5] if len(sgs(f))==2}
    if not dos:   # no hay factor que cambie de signo: divide por un binomio l^a - l^b que parta bien las muestras
        W=[b for b in BIN+propios(k) if b not in asu and sg_irr(b,k) is None and len(sgs(b))==2]
        if not W: return [('SINDIVISION',dict(asu),V[0][5])]
        W.sort(key=lambda b:(abs(sum(val(b,l)>0 for l in ls)-len(ls)/2)+rng.random()*8+2*gr(b)[0])); dos={W[0]}
    pes=Counter(f for v in V for f in v[5] if f in dos); f=min(dos,key=lambda f:(gr(f)[0],-pes[f],gr(f)[1],f)); o=[]
    for q in (1,-1):
        o+=caso2(red,k,{**asu,f:q},rng,prof+1,der)
        if o[-1][0] not in ('inf','ok'): return o
    return o
if os.environ.get("DIFICIL"): nb.caso=caso2; nb.Red=RedC
def alarma(*a): raise TimeoutError
if __name__=="__main__":
    signal.signal(signal.SIGALRM,alarma)
    L={int(l.split()[0]):tuple(map(int,l.split()[1:])) for l in open(os.environ.get("REDES4","catalog/redes4.txt"))}
    ids=sorted(L) if sys.argv[1]=="todos" else [int(x) for x in open(sys.argv[1])]; pa,ps,T=map(int,sys.argv[2:5]); TR=float(sys.argv[6]) if len(sys.argv)>6 else 60; rng=np.random.default_rng(4); t0=time.time()
    f=sys.argv[5]; hechos={json.loads(l)[0] for l in open(f)} if os.path.exists(f) else set()
    from cuenta import balance
    q=Counter(); mis=ids[pa::ps]; sal=0; falta=[i for i in mis if i not in L]; assert not falta,f"identificadores que no están en la lista: {falta[:10]}"
    with open(f,"a") as out:
        for i in mis:
            if i in hechos: q["ya tenía certificado en "+f]+=1; continue
            if time.time()-t0>T: q["no se intentó: se acabó el tiempo de la pasada"]+=1; continue
            assert all(any(D[r][e] for r in L[i]) for e in range(3)),"una especie no cambia: el certificado sería vacío; ver redes4_planas.py"
            t1=time.time(); signal.setitimer(signal.ITIMER_REAL,TR,1)   # se repite: una excepción puede perderse dentro de una llamada en C
            try:
                r,c=nb.atomo(L[i],rng,TR)
                if r: c=forma(i,[(n,k,[[z,C,list(a.items()),d] for z,C,a,d in o]) for n,k,o in c])
            except (TimeoutError,AssertionError) as e: r,c=False,"tiempo" if isinstance(e,TimeoutError) else "signo deducido sin prueba"
            finally: signal.signal(signal.SIGALRM,signal.SIG_IGN); signal.setitimer(signal.ITIMER_REAL,0); signal.signal(signal.SIGALRM,alarma)
            print(i,"certificado" if r else "NO "+str(c)[:150],"%.1f s"%(time.time()-t1),flush=True)
            if r: out.write(c+"\n"); out.flush(); sal+=1
            else: q["sin certificado, queda pendiente: "+str(c)[:40]]+=1
            nb.FAC.clear() if len(nb.FAC)>200000 else None; nb.LPC.clear()
    balance(f"no_biestables4, parte {pa} de {ps} (redes -> certificados nuevos)",len(mis),sal,q)
