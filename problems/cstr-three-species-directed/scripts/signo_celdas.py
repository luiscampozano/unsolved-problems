"""Signo exacto de un polinomio f(l0,l1,l2) en un cono abierto, por subdivisión. Con l_i = prod (1+t_h)^R[h][i], t_h > 0, y sin denominadores, f pasa a ser un polinomio
en t con coeficientes enteros. Si todos son >= 0 (o todos <= 0) y alguno no es 0, el signo está probado en t > 0. Si no, se parte el ortante t > 0 en dos y se repite:
   corte (0,i):  t_i < 1 (t_i = s/(1+s), y se quita el denominador)  |  t_i > 1 (t_i = 1+s)
   corte (1,i,j): t_i < t_j (t_j = t_i + s)  |  t_j < t_i (t_i = t_j + s)
Las paredes son límite de los interiores: ahí f es >= 0 (o <= 0) por continuidad. Todo con enteros. Lo usa el buscador; el verificador tiene su propia versión."""
import numpy as np
from math import comb
from functools import lru_cache
@lru_cache(None)
def pascal(d): return np.array([[comb(e,a) for a in range(d+1)] for e in range(d+1)],dtype=object)      # (1+s)^e
@lru_cache(None)
def bajo(d): return np.array([[comb(d-e,a-e) if a>=e else 0 for a in range(d+1)] for e in range(d+1)],dtype=object)   # s^e (1+s)^(d-e)
def eje(A,i,M): return np.moveaxis(np.tensordot(A,M,axes=([i],[0])),-1,i)
def recorta(A):
    for i in range(A.ndim):
        z=np.nonzero(A.any(axis=tuple(j for j in range(A.ndim) if j!=i)))[0]; A=A.take(range(z[0],z[-1]+1),axis=i)   # monomios comunes fuera
    return A
def mezcla(A,i,j):   # t_j = t_i + s
    B=np.moveaxis(A,(i,j),(0,1)); di,dj=B.shape[0]-1,B.shape[1]-1; o=np.zeros((di+dj+1,dj+1)+B.shape[2:],dtype=object)
    for a in range(di+1):
        for b in range(dj+1):
            for c in range(b+1): o[a+b-c,c]=o[a+b-c,c]+comb(b,c)*B[a,b]
    return np.moveaxis(o,(0,1),(i,j))
def tensor(f,R):
    """f: [(exponentes en l, coeficiente)]"""
    g={}
    for e,c in f:
        x=tuple(sum(R[h][i]*e[i] for i in range(3)) for h in range(3)); g[x]=g.get(x,0)+c
    mn=[min(x[h] for x in g) for h in range(3)]; A=np.zeros([max(x[h] for x in g)-mn[h]+1 for h in range(3)],dtype=object)
    for x,c in g.items(): A[tuple(x[h]-mn[h] for h in range(3))]=c
    for h in range(3): A=eje(A,h,pascal(A.shape[h]-1))
    return recorta(A)
def corta(A,c): return (eje(A,c[1],bajo(A.shape[c[1]]-1)),eje(A,c[1],pascal(A.shape[c[1]]-1))) if c[0]==0 else (mezcla(A,c[1],c[2]),mezcla(A,c[2],c[1]))
CORTES=[(0,0),(0,1),(0,2),(1,0,1),(1,1,2),(1,0,2)]
def uno_solo(A): return 1 if (A>=0).all() else -1 if (A<=0).all() else 0
def prueba(A,s,prof,cuenta,lim,mide=10**6):
    """True si s*A >= 0 en t > 0"""
    q=uno_solo(A)
    if q==s: return True
    cuenta[0]+=1
    if q==-s or prof==0 or cuenta[0]>lim: return False
    if any(s*A[tuple(0 if b>>i&1 else -1 for i in range(3))]<0 for b in range(8)): return False   # signo malo en un vértice: f cambia de signo de verdad
    m=None
    for c in CORTES:
        if c[0]==1 and A.size>20000: continue
        P=corta(A,c); P=[recorta(x) for x in P]; v=sum(float((s*x<0).sum())/x.size for x in P)
        if m is None or v<m[0]: m=(v,P)
        if v==0: break
    return all(prueba(x,s,prof-1,cuenta,lim) for x in m[1])
def signo(f,R,prof=14,lim=300):
    """1, -1 o None (no probado)"""
    A=tensor(f,R); q=uno_solo(A)
    if q: return q
    T=np.exp(np.random.default_rng(1).normal(size=(200,3))*np.array([1,2,3,1])[np.arange(200)%4][:,None])
    W=A.astype(float) if max(abs(x) for x in A.flat)<10**300 else None
    if W is None: return None
    B=W
    v=np.einsum('abc,na,nb,nc->n',W,*[T[:,h][:,None]**np.arange(A.shape[h]) for h in range(3)],optimize=True); z=np.einsum('abc,na,nb,nc->n',abs(W),*[T[:,h][:,None]**np.arange(A.shape[h]) for h in range(3)],optimize=True)
    p=(v>1e-9*z).any(); n=(v<-1e-9*z).any()
    if p==n: return None
    return (1 if p else -1) if prueba(A,1 if p else -1,prof,[0],lim) else None
