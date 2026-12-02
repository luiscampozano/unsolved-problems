import sympy as sp
x,y,z=sp.symbols('x y z',positive=True)
k1,k2,k3,k4,k5,k6,d1,d2,d3=sp.symbols('k1:7 d1:4',positive=True)
J=sp.Matrix([[-d1-4*k3*x-k5*y, 2*k4-k5*x, 2*k6*z],
             [k1-k2*y+2*k3*x-k5*y, -d2-k2*x-k4-k5*x, 2*k6*z],
             [2*k5*y, 2*k5*x, -d3-4*k6*z]])
D=sp.expand(-J.det())
neg=[t for t in D.as_ordered_terms() if t.as_coeff_Mul()[0]<0]
print(len(D.as_ordered_terms()),'neg:',neg)
Q=sp.Symbol('Q')
print(sp.collect(D,[k4],evaluate=True))
print('coef k4:', sp.factor(D.coeff(k4,1)))
print('k4^0:', sp.factor(D.coeff(k4,0)))
