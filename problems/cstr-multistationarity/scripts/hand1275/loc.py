import numpy as np
rng=np.random.default_rng(7); s=[];n=0
for t in range(400000):
    x,y,z=np.exp(rng.uniform(-5,5,3)); k1,k2,k3,k4,k5,k6,d1,d2,d3=np.exp(rng.uniform(-5,5,9))
    u3=d3*z+2*k6*z*z-2*k5*x*y
    u1=d1*x+2*k3*x*x-2*k4*y+k5*x*y-k6*z*z
    u2=d2*y-k1*x+k2*x*y-k3*x*x+k4*y+k5*x*y-k6*z*z
    if min(u1,u2,u3)<=0: continue
    n+=1
    J=np.array([[-d1-4*k3*x-k5*y, 2*k4-k5*x, 2*k6*z],
                [k1-k2*y+2*k3*x-k5*y, -d2-k2*x-k4-k5*x, 2*k6*z],
                [2*k5*y, 2*k5*x, -d3-4*k6*z]])
    s.append(np.sign(np.linalg.det(J)))
print(n, np.unique(s,return_counts=True))
