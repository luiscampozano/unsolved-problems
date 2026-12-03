import pickle, re, sympy as sp
S=pickle.load(open('strs1550.pkl','rb')); Lp=pickle.load(open('lean1550.pkl','rb')); fs=Lp['fs']; det=Lp['det']
A="k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2"
prm="(k0 k1 k2 k3 k4 k5 d0 d1 d2 u0 u1 u2 : ℝ)"
pos="(hk0 : 0 < k0) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4) (hk5 : 0 < k5) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2)"
H="hk0 hk1 hk2 hk3 hk4 hk5 hd0 hd1 hd2 hu0 hu1 hu2"
def sub(s,m):
    for a,b in m.items(): s=re.sub(r'\b'+a+r'\b',b,s)
    return s
YT=f"(Yf {A} t)"; ZT=f"(Zf {A} t)"
qa=f"(qa {A} t)"; qb=f"(qb {A} t)"; qc=f"(qc {A} t)"
den="(d2 + k3 + k4*t)"
def fsub(i,a,b,c): return sub(fs[i],{'x':a,'y':b,'z':c})
Psid=sub(S['Psid'],{'x':'t','Y':YT,'Z':ZT,'yp':'yd','zp':'zd'})
T0=sub(S['T0'],{'x':'t','Y':YT,'Z':ZT,'yp':'yd','zp':'zd'})
M=sub(S['M'],{'x':'t','Y':YT,'Z':ZT})
detT=sub(det,{'x':'t','y':YT,'z':ZT})
body=f"""
theorem qa_pos {prm} {pos} (t : ℝ) (ht : 0 < t) : 0 < qa {A} t := by unfold qa; positivity
theorem qb_pos {prm} {pos} (t : ℝ) (ht : 0 < t) : 0 < qb {A} t := by unfold qb; positivity
theorem qc_pos {prm} {pos} (t : ℝ) (ht : 0 < t) : 0 < qc {A} t := by unfold qc; positivity

/-- Positivity of the curve and its two defining relations. -/
theorem facts {prm} {pos} (t : ℝ) (ht : 0 < t) :
    0 < {YT} ∧ 0 < {ZT} ∧ {qa} * {YT} ^ 2 + {qb} * {YT} = {qc} ∧ {ZT} * {den} = u2 + k2 * t ^ 2 + k5 * {YT} := by
  have hqa := qa_pos {A} {H} t ht
  have hqb := qb_pos {A} {H} t ht
  have hqc := qc_pos {A} {H} t ht
  obtain ⟨Sq, hSq⟩ : ∃ Sq : ℝ, Sq = Real.sqrt ({qb} ^ 2 + 4 * {qa} * {qc}) := ⟨_, rfl⟩
  have hS2 : Sq ^ 2 = {qb} ^ 2 + 4 * {qa} * {qc} := by rw [hSq]; exact Real.sq_sqrt (by positivity)
  have hS0 : 0 ≤ Sq := by rw [hSq]; exact Real.sqrt_nonneg _
  have hY : {YT} * (2 * {qa}) = -{qb} + Sq := by
    unfold Yf; rw [← hSq]; field_simp
  have hgt : {qb} < Sq := by nlinarith
  have hYp : 0 < {YT} := by
    have : 0 < {YT} * (2 * {qa}) := by rw [hY]; linarith
    exact pos_of_mul_pos_left this (by positivity)
  have hQ : {qa} * {YT} ^ 2 + {qb} * {YT} = {qc} := by
    have h4 : 4 * {qa} * ({qa} * {YT} ^ 2 + {qb} * {YT} - {qc}) = 0 := by
      linear_combination (2 * {qa} * {YT} + {qb} + Sq) * hY + hS2
    rcases mul_eq_zero.1 h4 with h | h
    · linarith
    · linarith
  have hden : 0 < {den} := by positivity
  refine ⟨hYp, ?_, hQ, ?_⟩
  · unfold Zf; positivity
  · unfold Zf; field_simp

/-- Derivative of `Ψ`, with the two implicit relations satisfied by the derivatives of B and C. -/
theorem deriv_facts {prm} {pos} (t : ℝ) (ht : 0 < t) : ∃ yd zd : ℝ,
    HasDerivAt (Psi {A}) ({Psid}) t ∧
    (2 * {qa} * {YT} + {qb}) * yd - (({S['dqc']}) - ({S['dqa']}) * {YT} ^ 2 - ({S['dqb']}) * {YT}) = 0 ∧
    {den} * zd - (2 * k2 * t + k5 * yd - k4 * {ZT}) = 0 := by
  have hqa := qa_pos {A} {H} t ht
  have hqb := qb_pos {A} {H} t ht
  have hqc := qc_pos {A} {H} t ht
  have hden : 0 < {den} := by positivity
  have dqa : HasDerivAt (qa {A}) ({S['dqa']}) t := by
    have h := ((hasDerivAt_id' t).const_mul (2*k1*k4)).const_add (2*d2*k1 + 2*k1*k3)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [qa]; ring
    · ring
  have dqb : HasDerivAt (qb {A}) ({S['dqb']}) t := by
    have h := ((hasDerivAt_id' t).const_mul (d1*k4)).const_add (d1*d2 + d1*k3 + d2*k5 + k3*k5)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [qb]; ring
    · ring
  have dqc : HasDerivAt (qc {A}) ({S['dqc']}) t := by
    have h := ((((hasDerivAt_pow 3 t).const_mul (k2*k4)).add ((hasDerivAt_pow 2 t).const_mul (2*k0*k4))).add
      ((hasDerivAt_id' t).const_mul (2*d2*k0 + 2*k0*k3 + k4*u1 + k4*u2))).const_add (d2*u1 + k3*u1)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [qc, Pi.add_apply]; ring
    · push_cast; ring
  have hD : 0 < {qb} ^ 2 + 4 * {qa} * {qc} := by positivity
  have dD := ((dqb.pow 2).add ((dqa.const_mul 4).mul dqc))
  have dY0 := (((dD.sqrt (by simpa using hD.ne')).const_add (-0)).add (dqb.neg)).div (dqa.const_mul 2) (by positivity)
  obtain ⟨yd, hyd⟩ : ∃ yd, HasDerivAt (Yf {A}) yd t := by
    refine ⟨_, dY0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)⟩
    simp only [Yf, Pi.add_apply, Pi.neg_apply]; ring
  have dZ0 := ((((hasDerivAt_pow 2 t).const_mul k2).const_add u2).add (hyd.const_mul k5)).div
    (((hasDerivAt_id' t).const_mul k4).const_add (d2 + k3)) (by positivity)
  obtain ⟨zd, hzd⟩ : ∃ zd, HasDerivAt (Zf {A}) zd t := by
    refine ⟨_, dZ0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)⟩
    simp only [Zf]; ring
  refine ⟨yd, zd, ?_, ?_, ?_⟩
  · have h := ((((((((hasDerivAt_id' t).const_mul d0).neg.sub ((hasDerivAt_id' t).const_mul k0)).add
      ((hyd.pow 2).const_mul k1)).sub ((hasDerivAt_pow 2 t).const_mul (2*k2))).add (hzd.const_mul (2*k3))).sub
      (((hasDerivAt_id' t).const_mul k4).mul hzd)).add (hyd.const_mul k5)).add_const u0
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [Psi, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]; ring
    · push_cast; ring
  · -- differentiate qa·Y² + qb·Y = qc, valid near t
    have hL := (dqa.mul (hyd.pow 2)).add (dqb.mul hyd)
    have heq : (fun s => qa {A} s * (Yf {A} s) ^ 2 + qb {A} s * Yf {A} s) =ᶠ[nhds t] qc {A} := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (facts {A} {H} s hs).2.2.1
    have := (hL.congr_of_eventuallyEq heq.symm).unique dqc
    push_cast at this; linear_combination -this
  · have hL := hzd.mul (((hasDerivAt_id' t).const_mul k4).const_add (d2 + k3))
    have hR := (((hasDerivAt_pow 2 t).const_mul k2).const_add u2).add (hyd.const_mul k5)
    have heq : (fun s => Zf {A} s * (d2 + k3 + k4 * s)) =ᶠ[nhds t] (fun s => u2 + k2 * s ^ 2 + k5 * Yf {A} s) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (facts {A} {H} s hs).2.2.2
    have := (hL.congr_of_eventuallyEq (heq.mono fun s h => by simpa using h).symm).unique hR
    push_cast at this; linear_combination this

/-- At a zero of `Ψ`, the slope is negative. -/
theorem slope_neg {prm} {pos} (t : ℝ) (ht : 0 < t) (hP : Psi {A} t = 0) :
    ∃ p, HasDerivAt (Psi {A}) p t ∧ p < 0 := by
  obtain ⟨hYp, hZp, hQ, hZ⟩ := facts {A} {H} t ht
  obtain ⟨yd, zd, hd, hyp, hzp⟩ := deriv_facts {A} {H} t ht
  have hqa := qa_pos {A} {H} t ht
  have hqb := qb_pos {A} {H} t ht
  have hden : 0 < {den} := by positivity
  -- the point (t, B, C) is a steady state
  have hC : {fsub(2,'t',YT,ZT)} = 0 := by linear_combination -hZ
  have hB : {fsub(1,'t',YT,ZT)} = 0 := by
    have h : {den} * ({fsub(1,'t',YT,ZT)}) = 0 := by
      simp only [qa, qb, qc] at hQ
      linear_combination -hQ - k4 * t * hC
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact h
  have hA : {fsub(0,'t',YT,ZT)} = 0 := by simpa [Psi] using hP
  have hdet := det_pos t {YT} {ZT} {A} ht hYp hZp {H} hA hB hC
  have key := slope_identity {A} t {YT} {ZT} yd zd (by simp only [qa, qb, qc] at hyp; linear_combination hyp) (by linear_combination hzp)
    (by linear_combination hZ) (by simp only [qa, qb, qc] at hQ; linear_combination hQ)
  have hM : 0 < {M} := by positivity
  have hT : {T0} = 0 := by
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · exact h
  refine ⟨_, hd, ?_⟩
  have hS : 0 < 2 * ({S['qa'].replace('t','t')}) * {YT} + ({S['qb']}) := by positivity
  nlinarith [hT, hdet, hS]
"""
h=open('Hand1550_head.lean').read()
open('Hand1550Curve.lean','w').write(h+body+"\nend CSTR.Hand1550\n")
