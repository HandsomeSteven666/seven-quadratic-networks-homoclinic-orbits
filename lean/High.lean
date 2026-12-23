import Boundary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open scoped Topology
open Set Filter MeasureTheory intervalIntegral
namespace SevenHomoclinic
noncomputable section

theorem exists_eigen_slope (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (hn : nodeThreshold b ≤ A*(b-a)) :
    ∃ m : ℝ, A*(b-a)*(m-b)=m*(m-1) ∧ m≠b := by
  let h := A*(b-a)
  let D := (h-1)^2-4*h*(b-1)
  have hD : 0≤D := node_discriminant_nonnegative b h (lt_trans ha hb) hn
  let m := (h+1+Real.sqrt D)/2
  have hm : h*(m-b)=m*(m-1) := by
    have hs := Real.sq_sqrt hD
    dsimp [m]
    dsimp [D] at hs
    nlinarith
  refine ⟨m,hm,?_⟩
  intro he
  rw [he] at hm
  have hp : 0<b*(b-1) := mul_pos (by linarith) (by linarith)
  linarith

def U (b m x y : ℝ) : ℝ := x-m*y-(b-m)/(b-1)
def V (b y : ℝ) : ℝ := y-1/(b-1)
def coef (a b A m u v : ℝ) := (A*(b-a)-m)/(b-1) + A*u + (A*(2*m-a-b)-m)*v

theorem normal_projection_identity (a b A m x y : ℝ) (hb : 1<b)
    (hm : A*(b-a)*(m-b)=m*(m-1)) :
    f a b A x y-m*g x y = coef a b A m (U b m x y) (V b y)*U b m x y +
      A*(m-b)^2*(V b y)^2 := by
  have hcoeff : A*(m-a)*(m-b)-m*(m-1)=A*(m-b)^2 := by
    linear_combination hm
  calc f a b A x y-m*g x y =
      coef a b A m (U b m x y) (V b y)*U b m x y +
      (A*(b-a)*(m-b)-m*(m-1))/(b-1)*V b y +
      (A*(m-a)*(m-b)-m*(m-1))*(V b y)^2 := by
        unfold f g coef U V
        field_simp [ne_of_gt (sub_pos.mpr hb)]
        ring
    _ = _ := by rw [hm,sub_self,hcoeff]; ring

theorem min_Y_outside_interval (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (t : ℝ) (hM : ∀ z, p.Y t ≤ p.Y z) :
    p.Y t ≤ 1/(b-1) ∨ 1/(a-1) ≤ p.Y t := by
  classical
  have hb' : 1<b := lt_trans ha hb
  have hl : IsLocalMin p.Y t := (isMinOn_univ_iff.mpr hM).isLocalMin (by simp)
  have hy0 : g (p.X t) (p.Y t) = 0 := (p.dY t).deriv.symm.trans hl.deriv_eq_zero
  have hxy : p.X t = p.Y t+1 := by
    unfold g at hy0
    have h := (mul_eq_zero.mp hy0).resolve_left (ne_of_gt (p.positiveY t))
    linarith
  have hdd := (p.dY t).mul (((p.dX t).sub (p.dY t)).sub_const 1)
  have hY2 : HasDerivAt (fun z => g (p.X z) (p.Y z))
      (p.Y t * f a b A (p.X t) (p.Y t)) t := by
    unfold g
    convert hdd using 1
    rw [hy0]; ring
  have h := second_deriv_nonpos_at_global_max (fun z => -p.Y z)
    (fun z=> -g (p.X z) (p.Y z)) t _ (fun z=>(p.dY z).neg)
    (fun z=>neg_le_neg (hM z)) hY2.neg
  have hff : 0≤f a b A (p.X t) (p.Y t) :=
    nonneg_of_mul_nonneg_right (by linarith) (p.positiveY t)
  have hfac : 0≤(1-(a-1)*p.Y t)*(1-(b-1)*p.Y t) := by
    unfold f at hff
    rw [hxy] at hff
    have he : A*(p.Y t+1-a*p.Y t)*(p.Y t+1-b*p.Y t) =
        A*((1-(a-1)*p.Y t)*(1-(b-1)*p.Y t)) := by ring
    rw [he] at hff
    exact nonneg_of_mul_nonneg_right hff hA
  by_contra! hneg
  have h1 := (div_lt_iff₀ (sub_pos.mpr hb')).mp hneg.1
  have h2 := (lt_div_iff₀ (sub_pos.mpr ha)).mp hneg.2
  exact (not_lt_of_ge hfac) (mul_neg_of_pos_of_neg (by nlinarith) (by nlinarith))

theorem X_at_Y_extremum (a b A : ℝ) (p : PositivePeriodic a b A) (t : ℝ)
    (h : IsLocalMax p.Y t ∨ IsLocalMin p.Y t) : p.X t=p.Y t+1 := by
  have hd : deriv p.Y t=0 := h.elim IsLocalMax.deriv_eq_zero IsLocalMin.deriv_eq_zero
  rw [(p.dY t).deriv,g] at hd
  have h1 := (mul_eq_zero.mp hd).resolve_left (ne_of_gt (p.positiveY t))
  linarith

theorem no_periodic_line_crossing (a b A m : ℝ) (hb : 1<b) (hA : 0<A)
    (hm : A*(b-a)*(m-b)=m*(m-1)) (hmn : m≠b) (p : PositivePeriodic a b A)
    (t0 : ℝ) (ht0 : U b m (p.X t0) (p.Y t0)=0) :
    ∀ t, p.Y t=Sy b ∧ p.X t=Sx b := by
  let u := fun t => U b m (p.X t) (p.Y t)
  let v := fun t => V b (p.Y t)
  let k := fun t => coef a b A m (u t) (v t)
  have hXc : Continuous p.X := continuous_iff_continuousAt.mpr (fun z => (p.dX z).continuousAt)
  have hYc : Continuous p.Y := continuous_iff_continuousAt.mpr (fun z => (p.dY z).continuousAt)
  have huc : Continuous u := by unfold u U; fun_prop
  have hvc : Continuous v := by unfold v V; fun_prop
  have hkc : Continuous k := by unfold k coef; fun_prop
  have hdu (z : ℝ) : HasDerivAt u (k z*u z+A*(m-b)^2*(v z)^2) z := by
    have hd := ((p.dX z).sub ((p.dY z).const_mul m)).sub_const ((b-m)/(b-1))
    convert hd using 1
    exact (normal_projection_identity a b A m (p.X z) (p.Y z) hb hm).symm
  let I := fun t => ∫ z in (0:ℝ)..t, k z
  let w := fun t => Real.exp (-I t)*u t
  have hI (t : ℝ) : HasDerivAt I (k t) t :=
    integral_hasDerivAt_right (hkc.intervalIntegrable 0 t)
      hkc.stronglyMeasurable.stronglyMeasurableAtFilter hkc.continuousAt
  have hdw (t : ℝ) : HasDerivAt w
      (Real.exp (-I t)* (A*(m-b)^2*(v t)^2)) t := by
    have hh := ((hI t).neg.exp).mul (hdu t)
    convert hh using 1
    ring
  have hwmono : Monotone w := monotone_of_deriv_nonneg
    (fun z => (hdw z).differentiableAt) (fun z => by rw [(hdw z).deriv]; positivity)
  have hup : Function.Periodic u p.T := by
    intro z
    unfold u U
    rw [p.periodicX z,p.periodicY z]
  have hu0 : u t0=0 := ht0
  have hu1 : u (t0+p.T)=0 := (hup t0).trans hu0
  have hw0 : w t0 = 0 := by dsimp [w]; rw [hu0,mul_zero]
  have hw1 : w (t0+p.T)=0 := by dsimp [w]; rw [hu1,mul_zero]
  have hall : ∀ z, u z=0 := by
    intro z
    obtain ⟨q,hq,he⟩ := hup.exists_mem_Ico p.posT z t0
    have h1 := hwmono hq.1
    have h2 := hwmono (le_of_lt hq.2)
    rw [hw0] at h1
    rw [hw1] at h2
    have h3 : w q=0 := le_antisymm h2 h1
    change Real.exp (-I q)*u q=0 at h3
    rw [he]
    exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt (Real.exp_pos _))
  have hwzero : w = fun _ => 0 := by funext z; dsimp [w]; rw [hall z,mul_zero]
  intro z
  have hz := (hdw z).deriv
  rw [hwzero] at hz
  simp at hz
  have hc : 0<Real.exp (-I z)*(A*(m-b)^2) := by
    have hm' : 0<(m-b)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hmn)
    positivity
  have hzero : v z=0 := by
    rcases hz with (hA'|hm')|hv
    · exact False.elim ((ne_of_gt hA) hA')
    · exact False.elim (hmn (sub_eq_zero.mp hm'))
    · exact hv
  have hy : p.Y z=Sy b := by unfold v V at hzero; unfold Sy; linarith
  have hx : p.X z=Sx b := by
    have h := hall z
    unfold u U at h
    rw [hy] at h
    unfold Sx Sy at *
    apply (eq_div_iff (ne_of_gt (sub_pos.mpr hb))).mpr
    have h' := (eq_div_iff (ne_of_gt (sub_pos.mpr hb))).mp
      (show p.X z - m*(1/(b-1))=(b-m)/(b-1) by linarith)
    field_simp [ne_of_gt (sub_pos.mpr hb)] at h'
    nlinarith
  exact ⟨hy,hx⟩

theorem no_nonconstant_high_periodic (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (hn : nodeThreshold b ≤ A*(b-a)) (p : PositivePeriodic a b A) :
    ∀ t, p.X t=p.X 0 ∧ p.Y t=p.Y 0 := by
  have hb1 : 1<b := lt_trans ha hb
  obtain ⟨m,hm,hmn⟩ := exists_eigen_slope a b A ha hb hA hn
  have hXc : Continuous p.X := continuous_iff_continuousAt.mpr (fun z => (p.dX z).continuousAt)
  have hYc : Continuous p.Y := continuous_iff_continuousAt.mpr (fun z => (p.dY z).continuousAt)
  obtain ⟨tmin,hmin⟩ := periodic_min_exists p.Y p.T p.posT p.periodicY hYc
  obtain ⟨tmax,hmax⟩ := periodic_max_exists p.Y p.T p.posT p.periodicY hYc
  have hMx := max_Y_interval a b A ha hb hA p tmax hmax
  rcases min_Y_outside_interval a b A ha hb hA p tmin hmin with hlo | hhi
  · let u := fun z => U b m (p.X z) (p.Y z)
    have huc : Continuous u := by unfold u U; fun_prop
    have hxmin := X_at_Y_extremum a b A p tmin (Or.inr ((isMinOn_univ_iff.mpr hmin).isLocalMin (by simp)))
    have hxmax := X_at_Y_extremum a b A p tmax (Or.inl ((isMaxOn_univ_iff.mpr hmax).isLocalMax (by simp)))
    have hform : ∀ z, p.X z=p.Y z+1 → u z=(1-m)*(p.Y z-1/(b-1)) := by
      intro z hz
      unfold u U
      rw [hz]
      field_simp [ne_of_gt (sub_pos.mpr hb1)]
      ring
    have hreach : ∃ t, u t=0 := by
      by_cases h : m≤1
      · have h1 : u tmin≤0 := by rw [hform tmin hxmin]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hlo)
        have h2 : 0≤u tmax := by rw [hform tmax hxmax]; exact mul_nonneg (by linarith) (sub_nonneg.mpr hMx.1)
        exact intermediate_value_univ₂ huc continuous_const h1 h2
      · have h1 : 0≤u tmin := by rw [hform tmin hxmin]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr hlo)
        have h2 : u tmax≤0 := by rw [hform tmax hxmax]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hMx.1)
        exact intermediate_value_univ₂ huc continuous_const h2 h1
    obtain ⟨z,hz⟩ := hreach
    have hh := no_periodic_line_crossing a b A m hb1 hA hm hmn p z hz
    intro t
    exact ⟨(hh t).2.trans (hh 0).2.symm,(hh t).1.trans (hh 0).1.symm⟩
  · have hY : ∀ z, p.Y z=1/(a-1) := fun z =>
      le_antisymm ((hmax z).trans hMx.2) (hhi.trans (hmin z))
    have hfun : p.Y=fun _=>1/(a-1) := funext hY
    have hX : ∀ z, p.X z=p.Y z+1 := by
      intro z
      have hd := (p.dY z).deriv
      have hdd : deriv p.Y z=0 := by rw [hfun]; simp
      rw [hdd,g] at hd
      have h := (mul_eq_zero.mp hd.symm).resolve_left (ne_of_gt (p.positiveY z))
      linarith
    intro t
    rw [hX t,hX 0,hY t,hY 0]
    exact ⟨rfl,rfl⟩

#print axioms exists_eigen_slope
#print axioms normal_projection_identity
#print axioms no_periodic_line_crossing
#print axioms no_nonconstant_high_periodic
end
end SevenHomoclinic

