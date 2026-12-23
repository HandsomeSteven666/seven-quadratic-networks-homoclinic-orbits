import Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

def traceInt (α : ℝ→ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t,α s
def intFactor (α : ℝ→ℝ) (t : ℝ) := Real.exp (-traceInt α t)

theorem traceInt_deriv (α : ℝ→ℝ) (hc : Continuous α) (t : ℝ) : HasDerivAt (traceInt α) (α t) t :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem intFactor_deriv (α : ℝ→ℝ) (hc : Continuous α) (t : ℝ) :
    HasDerivAt (intFactor α) (-α t*intFactor α t) t := by
  unfold intFactor
  have h := (Real.hasDerivAt_exp (-traceInt α t)).comp t ((traceInt_deriv α hc t).neg)
  simpa [Function.comp_def,mul_comm] using h

theorem intFactor_zero (α : ℝ→ℝ) : intFactor α 0=1 := by simp [intFactor,traceInt]

theorem det_integrating_factor_error (α D E : ℝ→ℝ) (hc : Continuous α) (T : ℝ) (hT : 0≤T)
    (hd : ∀ t∈Icc 0 T,HasDerivAt D (α t*D t+E t) t)
    (M : ℝ) (hM : ∀ t∈Ico 0 T,|intFactor α t*E t|≤M) :
    |intFactor α T*D T-D 0|≤M*T := by
  let F := fun t=>intFactor α t*D t
  have hF (t : ℝ) (ht : t∈Icc 0 T) : HasDerivAt F (intFactor α t*E t) t := by
    have hh := (intFactor_deriv α hc t).mul (hd t ht)
    convert hh using 1
    ring
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=F) (f':=fun t=>intFactor α t*E t) (a:=0) (b:=T)
    (fun t ht=>(hF t ht).hasDerivWithinAt) (fun t ht=>by simpa only [Real.norm_eq_abs] using hM t ht)
    T ⟨hT,le_rfl⟩
  simpa [F,Real.norm_eq_abs,intFactor_zero] using hh

theorem intFactor_cont (α : ℝ→ℝ) (hα : Continuous α) : Continuous (intFactor α) :=
  continuous_iff_continuousAt.mpr (fun t=>(intFactor_deriv α hα t).continuousAt)

theorem intFactor_bound (α : ℝ→ℝ) (hα : Continuous α) (T : ℝ) (hT : 0≤T) :
    ∃ M>0,∀ t∈Icc 0 T, |intFactor α t|≤M := by
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) T).Nonempty from ⟨0,le_rfl,hT⟩) (intFactor_cont α hα).abs.continuousOn
  exact ⟨|intFactor α t|,abs_pos.mpr (ne_of_gt (Real.exp_pos _)),fun s hs=>hmax hs⟩

#print axioms intFactor_deriv
#print axioms det_integrating_factor_error
#print axioms intFactor_bound
end
end SevenHomoclinic
