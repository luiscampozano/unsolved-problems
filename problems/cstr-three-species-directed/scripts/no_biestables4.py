#!/usr/bin/env python3
"""Redes de cuatro reacciones que NO son biestables: certificados por conos con pesos. Igual que no_biestables_conos.py, pero con la criba numérica en C++
(src/candidatos.cpp) y con  P det J(x) + Q det J(y)  en lugar de la suma simple, P,Q>0. Pesos w=(e0,e1,e2,c):
  c=-1: P = l^e, Q = 1.
  c=i : P = W_i(y) l^e, Q = W_i(x), con W_i(z) = (u_i + producción de i por las reacciones sin i en el reactivo)/z_i, que es positivo.
(0,0,0,-1) es la suma simple. Si los dos estados fueran estables, los dos determinantes serían negativos y la suma con pesos también.
Uso: python3 scripts/no_biestables4.py ids|todos parte partes segundos salida.jsonl [tope por red]   (redes: catalog/redes4.txt; se puede repetir: salta los hechos)
En la salida cada hoja lleva [C,w] en lugar de C."""
import sys,os,time,json,itertools,ctypes,subprocess,signal
import numpy as np
import no_biestables_conos as nb
from no_biestables_conos import *
PESOS=[(0,0,0,-1)]+[(*e,-1) for e in itertools.product((-1,0,1),repeat=3) if any(e)]+[(*e,c) for c in range(3) for e in itertools.product((-1,0,1),repeat=3)]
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
        c=w[3]; sv=EST_S[k][c] if c>=0 else 1
        if (w,sv) not in s.pw:
            if s.dt is None: s.dt=[det(J) for J in filasJ(s.n)]
            p=CT.constant(1); q=CT.constant(1)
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
    def exacto(s,Cw,k,asu):
        C,w=Cw
        s.P=s.P0 if w is None else s.polinomio(w,k)
        return super().exacto(C,k,asu)
    def candidatos(s,l,k):
        H,J1,J2=mats(s.n,l); m=s.m; esc=1/np.abs(H[m:]).max(0).clip(1e-300); v=l-1
        n=len(s.pesos); W1=np.zeros((n,m+1)); W2=np.zeros((n,m+1)); lin={}
        for a,w in enumerate(s.pesos):
            le=l[0]**w[0]*l[1]**w[1]*l[2]**w[2]; c=w[3]
            if c<0: W1[a,0]=le; W2[a,0]=1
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
def alarma(*a): raise TimeoutError
if __name__=="__main__":
    signal.signal(signal.SIGALRM,alarma)
    L={int(l.split()[0]):tuple(map(int,l.split()[1:])) for l in open(os.environ.get("REDES4","catalog/redes4.txt"))}
    ids=sorted(L) if sys.argv[1]=="todos" else [int(x) for x in open(sys.argv[1])]; pa,ps,T=map(int,sys.argv[2:5]); TR=float(sys.argv[6]) if len(sys.argv)>6 else 60; rng=np.random.default_rng(4); t0=time.time()
    f=sys.argv[5]; hechos={json.loads(l)[0] for l in open(f)} if os.path.exists(f) else set()
    with open(f,"a") as out:
        for i in ids[pa::ps]:
            if i in hechos or i not in L: continue
            if time.time()-t0>T: break
            assert all(any(D[r][e] for r in L[i]) for e in range(3)),"una especie no cambia: el certificado sería vacío; ver redes4_planas.py"
            t1=time.time(); signal.setitimer(signal.ITIMER_REAL,TR)
            try: r,c=nb.atomo(L[i],rng,TR)
            except TimeoutError: r,c=False,"tiempo"
            finally: signal.setitimer(signal.ITIMER_REAL,0)
            print(i,"certificado" if r else "NO "+str(c)[:150],"%.1f s"%(time.time()-t1),flush=True)
            if r: out.write(forma(i,[(n,k,[[z,C,list(a.items()),d] for z,C,a,d in o]) for n,k,o in c])+"\n"); out.flush()
            nb.FAC.clear() if len(nb.FAC)>200000 else None; nb.LPC.clear()
