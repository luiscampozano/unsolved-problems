import sympy as sp, pickle
from fractions import Fraction
from netlib import *
elim,mult,(sol,G,T,names,lam,P,cols)=pickle.load(open('det_1568.pkl','rb'))
f,k,d,u=net('1568')
J=sp.Matrix(f).jacobian(X); det=sp.expand((-J).det())
L=[(j,sp.Rational(Fraction(lam[j]).limit_denominator(1000))) for j in range(len(lam)) if lam[j]>1e-9]
R=sp.expand(P.as_expr()-sum(l*cols[j].as_expr() for j,l in L))
neg=[t for t in sp.Add.make_args(R) if t.as_coeff_Mul()[0]<0]
print('elim',elim,'mult',mult,'used',len(L),'R terms',len(sp.Add.make_args(R)),'neg',len(neg))
# denominators
Tnum,Tden=sp.fraction(sp.together(det.subs(sol))); print('Tden',sp.factor(Tden)); print('T matches', sp.expand(Tnum-T)==0)
gv=[]
for v,g in zip(elim,G):
    n_,d_=sp.fraction(sp.together(sol[v])); s=1 if sp.Poly(sp.expand(d_)).coeffs()[0]>0 else -1
    print(v,'den',sp.factor(d_),'sign',s); gv.append(sp.expand(s*d_*v))
lamsum=sum(l*names[j][1]*gv[names[j][0]] for j,l in L)
lhs=sp.expand(mult*Tden*det)
diff=sp.expand(lhs-R-lamsum)
U=u
q,r=sp.reduced(diff,f,*U,*X,*k,*d,order='lex')
print('remainder',r==0)
pickle.dump(dict(q=q,R=R,lamsum=lamsum,det=det,lhs_mult=sp.expand(mult*Tden)),open('detlc1568.pkl','wb'))
