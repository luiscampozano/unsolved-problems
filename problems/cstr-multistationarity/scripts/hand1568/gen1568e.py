import pickle, re
exec(open('gen1568c.py').read().split("s=f\"\"\"import")[0])
St=pickle.load(open('lean1568strs.pkl','rb'))
Psid,Dm,det,hBs,hCs,ca,cb=[St[k] for k in ['Psid','Dm','det','hBs','hCs','ca','cb']]
YT=f"(Yr {A} t)"; ZT=f"(Zf {A} t)"
part=f"""
theorem partials {prm} {pos} (x y : ℝ) (hc : 0 < u2 + k2 * x ^ 2 + 2 * k4 * y) :
    HasDerivAt (F {A} · y) (Fx {A} x y) x ∧ HasDerivAt (F {A} x ·) (Fy {A} x y) y := by
  have hD : 0 < {Dz('x','y')} := by positivity
  have hs : 0 < Real.sqrt {Dz('x','y')} := Real.sqrt_pos.2 hD
  constructor
  · have hin := ((((hasDerivAt_pow 2 x).const_mul k2).const_add u2).add_const (2 * k4 * y)).const_mul (4 * (2 * k5))
      |>.const_add ((d2 + k3) ^ 2)
    have hz := ((hin.sqrt (by simpa [{PI}] using hD.ne')).const_add (-(d2 + k3))).div_const (2 * (2 * k5))
    have h := ((((hasDerivAt_id' x).const_mul (2 * k0)).const_add (u1 - (d1 + k4) * y)).sub_const (2 * k1 * y ^ 2)).add
      ((hz.pow 2).const_mul k5)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [F, Zc, {PI}]; ring
    · simp only [Fx, Zc]; push_cast; field_simp; ring
  · have hin := ((((hasDerivAt_id' y).const_mul (2 * k4)).const_add (u2 + k2 * x ^ 2))).const_mul (4 * (2 * k5))
      |>.const_add ((d2 + k3) ^ 2)
    have hz := ((hin.sqrt (by simpa [{PI}] using hD.ne')).const_add (-(d2 + k3))).div_const (2 * (2 * k5))
    have h := (((((hasDerivAt_id' y).const_mul (d1 + k4)).const_sub (u1 + 2 * k0 * x)).sub
      ((hasDerivAt_pow 2 y).const_mul (2 * k1))).add ((hz.pow 2).const_mul k5))
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [F, Zc, {PI}]; ring
    · simp only [Fy, Zc]; push_cast; field_simp; ring

theorem Fy_neg {prm} {pos} (x y : ℝ) (hy : 0 < y) (hc : 0 < u2 + k2 * x ^ 2 + 2 * k4 * y) : Fy {A} x y < 0 := by
  obtain ⟨zp, -, hs⟩ := zc_facts {A} {H} x y hc
  unfold Fy; rw [hs]
  have hS : 0 < 4 * k5 * Zc {A} x y + (d2 + k3) := by positivity
  have : 2 * k5 * Zc {A} x y * (2 * k4 / (4 * k5 * Zc {A} x y + (d2 + k3))) < k4 := by
    rw [mul_div_assoc', div_lt_iff₀ hS]; nlinarith [mul_pos hk4 (add_pos hd2 hk3)]
  nlinarith

theorem Yr_deriv {prm} {pos} (t : ℝ) (ht : 0 < t) : ∃ yd, HasDerivAt (Yr {A}) yd t := by
  obtain ⟨hY, hF⟩ := Yr_facts {A} {H} t ht
  have hnb : ∀ᶠ v : ℝ × ℝ in 𝓝 (t, Yr {A} t), 0 < v.1 ∧ 0 < v.2 :=
    ((continuous_fst.tendsto _).eventually (lt_mem_nhds ht)).and ((continuous_snd.tendsto _).eventually (lt_mem_nhds hY))
  have hcont : ∀ g : ℝ → ℝ → ℝ, (g = Fx {A} ∨ g = Fy {A}) → ContinuousAt (Function.uncurry g) (t, Yr {A} t) := by
    have hD : 0 < {Dz('t','(Yr '+A+' t)')} := by positivity
    rintro g (rfl | rfl)
    · show ContinuousAt (fun p : ℝ × ℝ => Fx {A} p.1 p.2) _
      unfold Fx Zc; fun_prop (disch := exact (Real.sqrt_pos.2 hD).ne')
    · show ContinuousAt (fun p : ℝ × ℝ => Fy {A} p.1 p.2) _
      unfold Fy Zc; fun_prop (disch := exact (Real.sqrt_pos.2 hD).ne')
  refine ⟨_, implicit_hasDerivAt (F {A}) (Fx {A}) (Fy {A}) (Yr {A}) t
    (hnb.mono fun v hv => (partials {A} {H} v.1 v.2 (by have := hv.1; have := hv.2; positivity)).1)
    (hnb.mono fun v hv => (partials {A} {H} v.1 v.2 (by have := hv.1; have := hv.2; positivity)).2)
    (hcont _ (Or.inl rfl)) (hcont _ (Or.inr rfl)) (Fy_neg {A} {H} t _ hY (by positivity)).ne hY ?_⟩
  filter_upwards [lt_mem_nhds ht] with x hx y hy hFxy
  rw [hF] at hFxy
  exact F_uniq {A} {H} x hx y _ hy (Yr_facts {A} {H} x hx).1 hFxy (Yr_facts {A} {H} x hx).2

theorem curve_eqs {prm} {pos} (s : ℝ) (hs : 0 < s) :
    {f3(1,'s',f'(Yr {A} s)',f'(Zf {A} s)')} = 0 ∧ {f3(2,'s',f'(Yr {A} s)',f'(Zf {A} s)')} = 0 := by
  obtain ⟨hY, hF⟩ := Yr_facts {A} {H} s hs
  obtain ⟨-, hz, -⟩ := zc_facts {A} {H} s (Yr {A} s) (by positivity)
  unfold F at hF
  exact ⟨by unfold Zf; linear_combination hF, by unfold Zf; linear_combination -hz⟩

theorem deriv_facts {prm} {pos} (t : ℝ) (ht : 0 < t) : ∃ yd zd : ℝ,
    HasDerivAt (Psi {A}) ({Psid}) t ∧ {hBs} = 0 ∧ {hCs} = 0 := by
  obtain ⟨yd, hyd⟩ := Yr_deriv {A} {H} t ht
  obtain ⟨hY, -⟩ := Yr_facts {A} {H} t ht
  have hD : 0 < {Dz('t','(Yr '+A+' t)')} := by positivity
  have hin := (((((hasDerivAt_pow 2 t).const_mul k2).const_add u2).add (hyd.const_mul (2 * k4)))).const_mul (4 * (2 * k5))
      |>.const_add ((d2 + k3) ^ 2)
  have hz0 := ((hin.sqrt (by simpa [{PI}] using hD.ne')).const_add (-(d2 + k3))).div_const (2 * (2 * k5))
  obtain ⟨zd, hzd⟩ : ∃ zd, HasDerivAt (Zf {A}) zd t :=
    ⟨_, hz0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp only [Zf, Zc, {PI}])⟩
  have hnb : ∀ᶠ s in 𝓝 t, 0 < s := lt_mem_nhds ht
  refine ⟨yd, zd, ?_, ?_, ?_⟩
  · have h := ((((((hasDerivAt_id' t).const_mul (d0 + k0)).neg.add ((hyd.pow 2).const_mul k1)).sub
      ((hasDerivAt_pow 2 t).const_mul (2 * k2))).add (hzd.const_mul (2 * k3))).add_const u0)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [Psi, {PI}]; ring
    · push_cast; ring
  · have h := ((((((((hasDerivAt_id' t).const_mul (d1 + k4)).comp t hyd).neg.add ((hasDerivAt_id' t).const_mul (2 * k0))).sub
      ((hyd.pow 2).const_mul (2 * k1))).add ((hzd.pow 2).const_mul k5)).add_const u1))
    have h0 : (fun s => -((d1 + k4) * Yr {A} s) + 2 * k0 * s - 2 * k1 * Yr {A} s ^ 2 + k5 * Zf {A} s ^ 2 + u1) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [hnb] with s hs
      have := (curve_eqs {A} {H} s hs).1; linear_combination this
    have := (h.congr_of_eventuallyEq (by filter_upwards [h0] with s hs; simp only [{PI}, Function.comp] at hs ⊢; linarith)).unique (hasDerivAt_const t (0:ℝ))
    simp only [Function.comp] at this; push_cast at this; linear_combination this
  · have h := ((((((hasDerivAt_pow 2 t).const_mul k2).add (hyd.const_mul (2 * k4))).sub (hzd.const_mul (d2 + k3))).sub
      ((hzd.pow 2).const_mul (2 * k5))).add_const u2)
    have h0 : (fun s => k2 * s ^ 2 + 2 * k4 * Yr {A} s - (d2 + k3) * Zf {A} s - 2 * k5 * Zf {A} s ^ 2 + u2) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [hnb] with s hs
      have := (curve_eqs {A} {H} s hs).2; linear_combination this
    have := (h.congr_of_eventuallyEq (by filter_upwards [h0] with s hs; simp only [{PI}] at hs ⊢; linarith)).unique (hasDerivAt_const t (0:ℝ))
    push_cast at this; linear_combination this

theorem slope_neg {prm} {pos} (t : ℝ) (ht : 0 < t) (hP : Psi {A} t = 0) :
    ∃ p, HasDerivAt (Psi {A}) p t ∧ p < 0 := by
  obtain ⟨hY, -⟩ := Yr_facts {A} {H} t ht
  obtain ⟨hZ, -, -⟩ := zc_facts {A} {H} t (Yr {A} t) (by positivity)
  have hZ' : 0 < {ZT} := hZ
  obtain ⟨hB, hC⟩ := curve_eqs {A} {H} t ht
  have hA0 : {f3(0,'t',YT,ZT)} = 0 := hP
  have hdet := det_pos t {YT} {ZT} {A} ht hY hZ' {H} hA0 hB hC
  obtain ⟨yd, zd, hd, h1, h2⟩ := deriv_facts {A} {H} t ht
  refine ⟨_, hd, ?_⟩
  have hDp : 0 < {Dm} := by positivity
  have key : ({Psid}) * ({Dm}) = -({det}) := by linear_combination ({ca}) * h1 + ({cb}) * h2
  by_contra hcon
  push Not at hcon
  have := mul_nonneg hcon hDp.le
  linarith
"""
s=open('Hand1568Curve.lean').read().replace("\nend CSTR.Hand1568\n", part+"\nend CSTR.Hand1568\n")
open('Hand1568Curve.lean','w').write(s)
