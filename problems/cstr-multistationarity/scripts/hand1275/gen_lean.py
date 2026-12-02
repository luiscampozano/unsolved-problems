import sympy as sp, pickle
c=pickle.load(open('core.pkl','rb'))
t=sp.Symbol('t')
def L(e): return sp.sstr(sp.expand(e)).replace('**','^')
def at(e,v): return L(sp.expand(e).subs(t,sp.Symbol(v)))
P,Pd,nY,nZ,den=c['P'],c['Pd'],c['nY'],c['nZ'],c['den']
Pc=sp.Poly(P,t).all_coeffs()[::-1]; assert len(Pc)==7
prm="(k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ)"
pos="(hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2)"
args="k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2"
hargs="hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2"
def fA(x,y,z): return f"u0 - d0*{x} - 2*k2*{x}^2 + 2*k3*{y} - k4*{x}*{y} + k5*{z}^2"
def fB(x,y,z): return f"u1 - d1*{y} + k0*{x} - k1*{x}*{y} + k2*{x}^2 - k3*{y} - k4*{x}*{y} + k5*{z}^2"
def fC(x,y,z): return f"u2 - d2*{z} + 2*k4*{x}*{y} - 2*k5*{z}^2"
Y,Z=sp.symbols('Y Z')
def sub(e,tv,yv,zv): return L(sp.expand(e).subs({t:sp.Symbol(tv),Y:sp.Symbol(yv),Z:sp.Symbol(zv)}))
detxyz=lambda xv,yv,zv: L(c['det'].subs({sp.Symbol('x'):sp.Symbol(xv),sp.Symbol('y'):sp.Symbol(yv),sp.Symbol('z'):sp.Symbol(zv)}))
s=[]
s.append(f"""/-- The degree-6 polynomial whose positive zeros (in the admissible range) are the steady states. -/
noncomputable def P {prm} (t : ℝ) : ℝ := {L(P)}

/-- Its derivative. -/
noncomputable def Pd {prm} (t : ℝ) : ℝ := {L(Pd)}

theorem hasDerivAt_P {prm} (t : ℝ) : HasDerivAt (P {args}) (Pd {args} t) t := by
  have hf : P {args} = fun s => ({L(Pc[0])}) + ({L(Pc[1])}) * s + ({L(Pc[2])}) * s^2 + ({L(Pc[3])}) * s^3 + ({L(Pc[4])}) * s^4 + ({L(Pc[5])}) * s^5 + ({L(Pc[6])}) * s^6 := by
    funext s; simp only [P]; ring
  rw [hf]
  have h := (((((((hasDerivAt_const t ({L(Pc[0])})).add ((hasDerivAt_id' t).const_mul ({L(Pc[1])}))).add
    ((hasDerivAt_pow 2 t).const_mul ({L(Pc[2])}))).add ((hasDerivAt_pow 3 t).const_mul ({L(Pc[3])}))).add
    ((hasDerivAt_pow 4 t).const_mul ({L(Pc[4])}))).add ((hasDerivAt_pow 5 t).const_mul ({L(Pc[5])}))).add
    ((hasDerivAt_pow 6 t).const_mul ({L(Pc[6])})))
  refine h.congr_deriv ?_
  simp only [Pd]; push_cast; ring

/-- At a positive steady state, `y` and `z` are rational functions of `x`, and `P x = 0`. -/
theorem reduce {prm} {pos} (t Y Z : ℝ) (ht : 0 < t)
    (hA : {fA('t','Y','Z')} = 0) (hB : {fB('t','Y','Z')} = 0) (hC : {fC('t','Y','Z')} = 0) :
    Y * ({at(den,'t')}) = {at(nY,'t')} ∧ Z * (d2 * ({at(den,'t')})) = {at(nZ,'t')} ∧ P {args} t = 0 := by
  have hY : Y * ({at(den,'t')}) - ({at(nY,'t')}) = 0 := by linear_combination hA - hB
  have hZ : Z * (d2 * ({at(den,'t')})) - ({at(nZ,'t')}) = 0 := by
    linear_combination (-2) * (2 * k3 * (hB + hA / 2 + 3 / 4 * hC) + (d1 + k1 * t) * (hA + hC / 2))
  refine ⟨by linear_combination hY, by linear_combination hZ, ?_⟩
  have key : ({sub(c['dn1'],'t','Y','Z')}) * (({fC('t','Y','Z')}) * (d2^2 * ({at(den,'t')})^2) - P {args} t) = ({sub(c['A1'],'t','Y','Z')}) * (Y * ({at(den,'t')}) - ({at(nY,'t')})) + ({sub(c['B1'],'t','Y','Z')}) * (Z * (d2 * ({at(den,'t')})) - ({at(nZ,'t')})) := by
    simp only [P]; ring
  rw [hY, hZ, hC] at key
  have hdn : 0 < {sub(c['dn1'],'t','Y','Z')} := by positivity
  have h6 : ({sub(c['dn1'],'t','Y','Z')}) * P {args} t = 0 := by linear_combination -key
  rcases mul_eq_zero.1 h6 with h | h
  · linarith
  · exact h

/-- At an admissible zero of `P`, the slope of `P` is positive. -/
theorem slope_pos {prm} {pos} (t : ℝ) (ht : 0 < t) (hY0 : 0 < {at(nY,'t')}) (hZ0 : 0 < {at(nZ,'t')})
    (hP : P {args} t = 0) : 0 < Pd {args} t := by
  have hden : 0 < {at(den,'t')} := by positivity
  set Y := ({at(nY,'t')}) / ({at(den,'t')}) with hYd
  set Z := ({at(nZ,'t')}) / (d2 * ({at(den,'t')})) with hZd
  have hY : Y * ({at(den,'t')}) - ({at(nY,'t')}) = 0 := by rw [hYd]; field_simp; ring
  have hZ : Z * (d2 * ({at(den,'t')})) - ({at(nZ,'t')}) = 0 := by rw [hZd]; field_simp; ring
  have hYp : 0 < Y := div_pos hY0 hden
  have hZp : 0 < Z := div_pos hZ0 (by positivity)
  have hdn : 0 < {sub(c['dn1'],'t','Y','Z')} := by positivity
  -- the point (t, Y, Z) is a steady state
  have key : ({sub(c['dn1'],'t','Y','Z')}) * (({fC('t','Y','Z')}) * (d2^2 * ({at(den,'t')})^2) - P {args} t) = ({sub(c['A1'],'t','Y','Z')}) * (Y * ({at(den,'t')}) - ({at(nY,'t')})) + ({sub(c['B1'],'t','Y','Z')}) * (Z * (d2 * ({at(den,'t')})) - ({at(nZ,'t')})) := by
    simp only [P]; ring
  rw [hY, hZ, hP] at key
  have hC : {fC('t','Y','Z')} = 0 := by
    have h2 : ({sub(c['dn1'],'t','Y','Z')}) * (({fC('t','Y','Z')}) * (d2^2 * ({at(den,'t')})^2)) = 0 := by linear_combination key
    have hq : 0 < ({sub(c['dn1'],'t','Y','Z')}) * (d2^2 * ({at(den,'t')})^2) := by positivity
    have h7 : ({fC('t','Y','Z')}) * (({sub(c['dn1'],'t','Y','Z')}) * (d2^2 * ({at(den,'t')})^2)) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h7 with h | h
    · exact h
    · linarith
  have hAB : ({fA('t','Y','Z')}) - ({fB('t','Y','Z')}) = 0 := by linear_combination hY
  have hA : {fA('t','Y','Z')} = 0 := by
    have h3 : ({fA('t','Y','Z')}) * ({at(den,'t')}) = 0 := by
      linear_combination (-1/2) * hZ + (2 * k3) * hAB + (-(3 * k3 / 2) - (d1 + k1 * t) / 2) * hC
    rcases mul_eq_zero.1 h3 with h | h
    · exact h
    · linarith
  have hB : {fB('t','Y','Z')} = 0 := by linear_combination hA - hAB
  have hdet := det_pos t Y Z {args} ht hYp hZp {hargs} hA hB hC
  have key2 : ({sub(c['dn2'],'t','Y','Z')}) * (Pd {args} t * ({at(den,'t')}) - 2 * P {args} t * k1 - 2 * d2 * ({at(den,'t')})^2 * ({detxyz('t','Y','Z')})) = ({sub(c['A2'],'t','Y','Z')}) * (Y * ({at(den,'t')}) - ({at(nY,'t')})) + ({sub(c['B2'],'t','Y','Z')}) * (Z * (d2 * ({at(den,'t')})) - ({at(nZ,'t')})) := by
    simp only [P, Pd]; ring
  rw [hY, hZ, hP] at key2
  have h4 : Pd {args} t * ({at(den,'t')}) = 2 * d2 * ({at(den,'t')})^2 * ({detxyz('t','Y','Z')}) := by
    have hq : 0 < {sub(c['dn2'],'t','Y','Z')} := by positivity
    have h5 : ({sub(c['dn2'],'t','Y','Z')}) * (Pd {args} t * ({at(den,'t')}) - 2 * d2 * ({at(den,'t')})^2 * ({detxyz('t','Y','Z')})) = 0 := by linear_combination key2
    rcases mul_eq_zero.1 h5 with h | h
    · linarith
    · linear_combination h
  have : 0 < Pd {args} t * ({at(den,'t')}) := by rw [h4]; positivity
  exact pos_of_mul_pos_left this hden.le
""")
open('core_part.lean','w').write("\n".join(s))
