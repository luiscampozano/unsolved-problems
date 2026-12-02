import numpy as np
rng=np.random.default_rng(1)
def run(N=20000):
    bad=0; nonmono=0; multi=0
    for t in range(N):
        k1,k2,k3,k4,k5,k6,u1,u2,u3,d1,d2,d3=np.exp(rng.uniform(-4,4,12))
        K=k1-d1/2; C=u2+u3/2+u1/2+u3/4; c1=u1+u3/2
        xs=np.exp(np.linspace(-12,12,40001))
        D=d3*(d2+k2*xs)/2+1.5*d3*k4
        Nn=2*k4*(K*xs+C)-(d2+k2*xs)*(d1*xs+2*k3*xs**2-c1)
        Z=Nn/D; Y=(K*xs+C-0.75*d3*Z)/(d2+k2*xs)
        ok=(Z>0)&(Y>0)
        Phi=u3+2*k5*xs*Y-d3*Z-2*k6*Z**2
        P=Phi[ok]; 
        if len(P)<2: continue
        roots=np.sum(np.sign(P[1:])!=np.sign(P[:-1]))
        if roots>1: multi+=1
        dP=np.diff(Phi); okk=ok[1:]&ok[:-1]
        if np.any(dP[okk]>0) and np.any(dP[okk]<0): nonmono+=1
        # is admissible set an interval?
        idx=np.where(ok)[0]
        if len(idx) and idx[-1]-idx[0]+1!=len(idx): bad+=1
    print('multi',multi,'nonmonotone Phi',nonmono,'nonintervals',bad)
run(3000)
