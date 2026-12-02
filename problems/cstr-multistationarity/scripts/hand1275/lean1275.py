import sympy as sp, pickle
x,y,z=sp.symbols('x y z',positive=True)
K=sp.symbols('k1:7',positive=True); Dd=sp.symbols('d1:4',positive=True); U=sp.symbols('u1:4',positive=True)
L={**{K[i]:sp.Symbol(f'k{i}') for i in range(6)},**{Dd[i]:sp.Symbol(f'd{i}') for i in range(3)},**{U[i]:sp.Symbol(f'u{i}') for i in range(3)}}
def lean(e): 
    s=sp.sstr(sp.expand(e).xreplace(L) if not isinstance(e,str) else e)
    return s.replace('**','^')
k1,k2,k3,k4,k5,k6=K; d1,d2,d3=Dd; u1,u2,u3=U
fA=u1-d1*x-2*k3*x**2+2*k4*y-k5*x*y+k6*z**2
fB=u2-d2*y+k1*x-k2*x*y+k3*x**2-k4*y-k5*x*y+k6*z**2
fC=u3-d3*z+2*k5*x*y-2*k6*z**2
d=pickle.load(open('detlc.pkl','rb'))
Q=d3+4*k6*z
VARS="(x y z k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ)"
POS="(hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2)"
out=[]
out.append(f"""/-- The determinant of `-J` is positive at every positive steady state of network 1275. -/
theorem det_pos {VARS} {POS}
    (hA : {lean(fA)} = 0) (hB : {lean(fB)} = 0) (hC : {lean(fC)} = 0) :
    0 < {lean(d['det'])} := by
  have key : ({lean(Q)}) * (4 * x * y) * ({lean(d['det'])}) = {lean(d['R'])} + ({lean(d['lamsum'])}) := by
    linear_combination ({lean(d['q'][0])}) * hA + ({lean(d['q'][1])}) * hB + ({lean(d['q'][2])}) * hC
  have hR : 0 < {lean(d['R'])} + ({lean(d['lamsum'])}) := by positivity
  have hQ : 0 < ({lean(Q)}) * (4 * x * y) := by positivity
  rw [← key] at hR
  exact pos_of_mul_pos_right hR hQ.le
""")
open('det_part.lean','w').write("\n".join(out))
print(len(out[0]))
