import sympy as sp, pickle
from fractions import Fraction
out={}
for c in ['1a','1b','2','3','4']:
    P=pickle.load(open(f'case1148_{c}.pkl','rb'))
    lam=[((gi,m),sp.Rational(Fraction(v).limit_denominator(2000))) for (gi,m),v in P['lam']]
    G=P['G']; D=P['D']; mult=P['mult']
    R=sp.expand(mult*D-sum(l*m*G[gi] for (gi,m),l in lam))
    neg=[t for t in sp.Add.make_args(R) if t.as_coeff_Mul()[0]<0]
    print(c,'used',len(lam),'R terms',len(sp.Add.make_args(R)) if R!=0 else 0,'neg',len(neg))
    out[c]=dict(lam=lam,G=G,R=R,mult=mult,D=D)
pickle.dump(out,open('cases1148_exact.pkl','wb'))
