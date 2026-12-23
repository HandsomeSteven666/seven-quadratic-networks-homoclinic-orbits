import Angular
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

structure PolarCurve where
  U : ℝ→ℝ
  V : ℝ→ℝ
  dU : ℝ→ℝ
  dV : ℝ→ℝ
  derivU : ∀ t, HasDerivAt U (dU t) t
  derivV : ∀ t, HasDerivAt V (dV t) t
  contdU : Continuous dU
  contdV : Continuous dV
  nonzero : ∀ t, (U t,V t)≠0

def PolarCurve.radius (p : PolarCurve) (t : ℝ) := Real.sqrt (p.U t^2+p.V t^2)
def PolarCurve.xunit (p : PolarCurve) (t : ℝ) := p.U t/p.radius t
def PolarCurve.yunit (p : PolarCurve) (t : ℝ) := p.V t/p.radius t
def PolarCurve.omega (p : PolarCurve) (t : ℝ) := (p.U t*p.dV t-p.V t*p.dU t)/(p.U t^2+p.V t^2)

theorem polar_sum_pos (p : PolarCurve) (t : ℝ) : 0<p.U t^2+p.V t^2 := by
  by_contra! h
  have h1 : p.U t=0 := by nlinarith [sq_nonneg (p.U t),sq_nonneg (p.V t)]
  have h2 : p.V t=0 := by nlinarith [sq_nonneg (p.U t),sq_nonneg (p.V t)]
  exact p.nonzero t (Prod.ext h1 h2)

theorem polar_radius_pos (p : PolarCurve) (t : ℝ) : 0<p.radius t :=
  Real.sqrt_pos.mpr (polar_sum_pos p t)

theorem polar_radius_sq (p : PolarCurve) (t : ℝ) :
    p.radius t^2=p.U t^2+p.V t^2 := Real.sq_sqrt (le_of_lt (polar_sum_pos p t))

theorem polar_radius_deriv (p : PolarCurve) (t : ℝ) :
    HasDerivAt p.radius ((p.U t*p.dU t+p.V t*p.dV t)/p.radius t) t := by
  have h := ((p.derivU t).pow 2).add ((p.derivV t).pow 2)
  have h' := h.sqrt (ne_of_gt (polar_sum_pos p t))
  convert h' using 1
  · unfold PolarCurve.radius
    ring_nf

theorem polar_unit_deriv (p : PolarCurve) (t : ℝ) :
    HasDerivAt p.xunit (-(p.omega t)*p.yunit t) t ∧
    HasDerivAt p.yunit (p.omega t*p.xunit t) t := by
  have hr := ne_of_gt (polar_radius_pos p t)
  have hs := ne_of_gt (polar_sum_pos p t)
  have hsq := polar_radius_sq p t
  constructor
  · have h := (p.derivU t).div (polar_radius_deriv p t) hr
    convert h using 1
    unfold PolarCurve.omega PolarCurve.yunit
    rw [←hsq]
    field_simp [hr]
    have hh : p.dU t*p.radius t*p.radius t=p.dU t*(p.U t^2+p.V t^2) := by rw [←hsq]; ring
    rw [hh]
    ring
  · have h := (p.derivV t).div (polar_radius_deriv p t) hr
    convert h using 1
    unfold PolarCurve.omega PolarCurve.xunit
    rw [←hsq]
    field_simp [hr]
    have hh : p.dV t*p.radius t*p.radius t=p.dV t*(p.U t^2+p.V t^2) := by rw [←hsq]; ring
    rw [hh]
    ring

theorem polar_omega_cont (p : PolarCurve) : Continuous p.omega := by
  have hu : Continuous p.U := continuous_iff_continuousAt.mpr (fun t=>(p.derivU t).continuousAt)
  have hv : Continuous p.V := continuous_iff_continuousAt.mpr (fun t=>(p.derivV t).continuousAt)
  unfold PolarCurve.omega
  exact ((hu.mul p.contdV).sub (hv.mul p.contdU)).div ((hu.pow 2).add (hv.pow 2))
    (fun t=>ne_of_gt (polar_sum_pos p t))

def PolarCurve.theta (p : PolarCurve) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, p.omega s

theorem theta_zero (p : PolarCurve) : p.theta 0=0 := by simp [PolarCurve.theta]

theorem theta_deriv (p : PolarCurve) (t : ℝ) : HasDerivAt p.theta (p.omega t) t := by
  unfold PolarCurve.theta
  have hc := polar_omega_cont p
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem polar_unit_identity (p : PolarCurve) (t : ℝ) :
    p.xunit t = p.xunit 0*Real.cos (p.theta t)-p.yunit 0*Real.sin (p.theta t) ∧
    p.yunit t = p.xunit 0*Real.sin (p.theta t)+p.yunit 0*Real.cos (p.theta t) := by
  let X := fun t => p.xunit 0*Real.cos (p.theta t)-p.yunit 0*Real.sin (p.theta t)
  let Y := fun t => p.xunit 0*Real.sin (p.theta t)+p.yunit 0*Real.cos (p.theta t)
  have hx (t : ℝ) : HasDerivAt X (-p.omega t*Y t) t := by
    have hc := (Real.hasDerivAt_cos (p.theta t)).comp t (theta_deriv p t)
    have hs := (Real.hasDerivAt_sin (p.theta t)).comp t (theta_deriv p t)
    convert (hc.const_mul (p.xunit 0)).sub (hs.const_mul (p.yunit 0)) using 1
    unfold Y
    ring
  have hy (t : ℝ) : HasDerivAt Y (p.omega t*X t) t := by
    have hc := (Real.hasDerivAt_cos (p.theta t)).comp t (theta_deriv p t)
    have hs := (Real.hasDerivAt_sin (p.theta t)).comp t (theta_deriv p t)
    convert (hs.const_mul (p.xunit 0)).add (hc.const_mul (p.yunit 0)) using 1
    unfold X
    ring
  let E := fun t=>(p.xunit t-X t)^2+(p.yunit t-Y t)^2
  have hE (t : ℝ) : HasDerivAt E 0 t := by
    have h := (((polar_unit_deriv p t).1.sub (hx t)).pow 2).add
      (((polar_unit_deriv p t).2.sub (hy t)).pow 2)
    convert h using 1
    ring
  have hE0 : E 0=0 := by simp [E,X,Y,theta_zero]
  have hmono := monotone_of_deriv_nonneg (fun t=>(hE t).differentiableAt)
    (fun t=>by rw [(hE t).deriv])
  have hanti := antitone_of_deriv_nonpos (fun t=>(hE t).differentiableAt)
    (fun t=>by rw [(hE t).deriv])
  have he : E t=0 := by
    rcases le_total t 0 with ht|ht
    · exact le_antisymm ((hmono ht).trans_eq hE0) (hE0.symm.trans_le (hanti ht))
    · exact le_antisymm ((hanti ht).trans_eq hE0) (hE0.symm.trans_le (hmono ht))
  dsimp [E] at he
  have hx0 : p.xunit t-X t=0 := by nlinarith [sq_nonneg (p.yunit t-Y t)]
  have hy0 : p.yunit t-Y t=0 := by nlinarith [sq_nonneg (p.xunit t-X t)]
  exact ⟨by unfold X at hx0; linarith,by unfold Y at hy0; linarith⟩

theorem theta_order_iso (p : PolarCurve) (hω : ∀ t, 1/2≤p.omega t) :
    StrictMono p.theta ∧ Function.Surjective p.theta := by
  have hm : StrictMono p.theta := strictMono_of_deriv_pos (fun t=>by rw [(theta_deriv p t).deriv]; linarith [hω t])
  have hL : Monotone (fun t=>p.theta t-t/2) := by
    have hder (t : ℝ) : HasDerivAt (fun t=>p.theta t-t/2) (p.omega t-1/2) t :=
      (theta_deriv p t).sub ((hasDerivAt_id t).div_const 2)
    apply monotone_of_deriv_nonneg (fun t=>(hder t).differentiableAt)
    intro t
    rw [(hder t).deriv]
    linarith [hω t]
  have hc : Continuous p.theta := continuous_iff_continuousAt.mpr (fun t=>(theta_deriv p t).continuousAt)
  refine ⟨hm,?_⟩
  intro y
  let T := 2*|y|+2
  have hT : 0<T := by dsimp [T]; positivity
  have hneg := hL (show -T≤0 by linarith)
  have hpos := hL (le_of_lt hT)
  simp only [theta_zero,sub_zero,zero_div] at hneg hpos
  have hyL : p.theta (-T)≤y := by dsimp [T] at hneg; linarith [neg_abs_le y]
  have hyR : y≤p.theta T := by dsimp [T] at hpos; linarith [le_abs_self y]
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (show -T≤T by linarith) hc.continuousOn ⟨hyL,hyR⟩
  exact ⟨x,he⟩

#print axioms polar_unit_deriv
#print axioms theta_deriv
#print axioms polar_unit_identity
#print axioms theta_order_iso
end
end SevenHomoclinic
