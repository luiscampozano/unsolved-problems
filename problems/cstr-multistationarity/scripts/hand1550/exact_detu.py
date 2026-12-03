import sympy as sp, pickle, sys, itertools
from fractions import Fraction
from netlib import *
i=sys.argv[1]; P=pickle.load(open(f'detu_{i}.pkl','rb'))
f,k,d,u=net(i); D=P['D']; G=P['G']; mult=P['mult']
lam=[((gi,m),sp.Rational(Fraction(v).limit_denominator(1000))) for (gi,m),v in P['lam']]
R=sp.expand(mult*D - sum(l*m*G[gi] for (gi,m),l in lam))
neg=[t for t in sp.Add.make_args(R) if t.as_coeff_Mul()[0]<0]
print(i,'mult',mult,'used',len(lam),'residual terms',len(sp.Add.make_args(R)),'neg',len(neg), neg[:5])
print(sorted(set(gi for (gi,m),l in lam)))
pickle.dump(dict(mult=mult,lam=lam,G=G,D=D,R=R),open(f'detx_{i}.pkl','wb'))
for g in f: print(g)
