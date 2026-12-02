import numpy as np
rng=np.random.default_rng(4); nonint=0; tot=0; multi=0
for t in range(4000):
    k0,k1,k2,k3,k4,k5,d0,d1,d2,u0,u1,u2=np.exp(rng.uniform(-4,4,12))
    xs=np.exp(np.linspace(-10,10,20001))
    h=3*k2*xs**2+(d0+3*k0)*xs+(u1-u0); be=d1+3*k3
    disc=be**2+12*k1*h; y=(-be+np.sqrt(np.maximum(disc,0)))/(6*k1)
    z=(2/d2)*(u0+u2/2-(d0+k0)*xs+k1*y**2-2*k2*xs**2+2*k3*y)
    ok=(y>0)&(z>0)&(disc>0)
    if ok.sum()<2: continue
    tot+=1; idx=np.where(ok)[0]
    if idx[-1]-idx[0]+1!=len(idx): nonint+=1
    Phi=(u2-d2*z+2*k4*xs*y-2*k5*z**2)[ok]
    if np.sum(np.sign(Phi[1:])!=np.sign(Phi[:-1]))>1: multi+=1
print(tot,'nonint',nonint,'multi',multi)
