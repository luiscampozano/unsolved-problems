import sympy as sp, pickle
exec(open('plan1550.py').read().split("sol_yp=")[0].split("target=")[0])
S=2*qa*Y+qb
T0=sp.expand(Psid*S+det.subs({y:Y,z:Z}))
c=sp.expand(T0).coeff(zp); A0=sp.expand(T0-c*zp)
rhs_zp=2*k2*x+k5*yp-k4*Z
T1=sp.expand(den*A0+c*rhs_zp)          # den*T0 = T1 + c*hzp
B1=T1.coeff(yp); B0=sp.expand(T1-B1*yp)
rhs_yp=sp.diff(qc,x)-sp.diff(qa,x)*Y**2-sp.diff(qb,x)*Y
T2=sp.expand(S*B0+B1*rhs_yp)          # S*T1 = T2 + B1*hyp
q3,r3=sp.pdiv(sp.Poly(T2,Z),sp.Poly(hZ,Z)); m3=sp.Poly(T2,Z).degree()-1+1
q3=q3.as_expr(); r3=sp.expand(r3.as_expr())   # den^m3 * T2 = q3*hZ + r3
q4,r4=sp.pdiv(sp.Poly(r3,Y),sp.Poly(hQ,Y)); m4=sp.Poly(r3,Y).degree()-2+1
print('r4 zero', sp.expand(r4.as_expr())==0, 'm3',m3,'m4',m4)
q4=q4.as_expr()
# assemble: M*T0 = coefficients
# den*T0 = T1 + c*hzp ; S*T1 = T2 + B1*hyp ; den^m3 T2 = q3 hZ + r3 ; qa^m4 r3 = q4 hQ
lcZ=den; lcQ=qa
M=sp.expand(lcQ**m4*lcZ**m3*S*den)
coef_hzp=sp.expand(lcQ**m4*lcZ**m3*S*c); coef_hyp=sp.expand(lcQ**m4*lcZ**m3*B1); coef_hZ=sp.expand(lcQ**m4*q3); coef_hQ=sp.expand(q4)
chk=sp.expand(M*T0-(coef_hzp*hzp+coef_hyp*hyp+coef_hZ*hZ+coef_hQ*hQ))
print('check',chk==0, [len(sp.Add.make_args(e)) for e in [M,coef_hzp,coef_hyp,coef_hZ,coef_hQ]])
pickle.dump(dict(M=M,T0=T0,coef=(coef_hyp,coef_hzp,coef_hZ,coef_hQ),hyp=hyp,hzp=hzp,hZ=hZ,hQ=hQ,Psid=Psid,det=det,qa=qa,qb=qb,qc=qc,den=den,m3=m3,m4=m4),open('comb1550.pkl','wb'))
