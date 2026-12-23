import HorizontalVelocity
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
open Set Filter Asymptotics
open scoped Topology
namespace SevenHomoclinic
noncomputable section

def kappa (y : ℝ) := expEnergy y/(Real.exp y-1)
def kappaPrime (y : ℝ) := if y=0 then 1/2 else expNumerator y/(Real.exp y-1)^2

theorem exp_sub_one_ne (y : ℝ) (hy : y≠0) : Real.exp y-1≠0 := by
  intro he
  apply hy
  apply Real.exp_injective
  rw [Real.exp_zero]
  linarith

theorem exp_first_quotient : Tendsto (fun y:ℝ=>(Real.exp y-1)/y) (𝓝[≠] 0) (𝓝 1) := by
  have h := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_exp 0))
  simpa [Real.exp_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using h

theorem exp_second_quotient : Tendsto (fun y:ℝ=>expEnergy y/y^2) (𝓝[≠] 0) (𝓝 (1/2)) := by
  have h := Real.exp_sub_sum_range_succ_isLittleO_pow 2
  have h' : (fun y : ℝ=>expEnergy y-y^2/2) =o[𝓝 0] (fun y=>y^2) := by
    have he : (fun y : ℝ=>expEnergy y-y^2/2) = (fun y : ℝ=>Real.exp y-∑ i ∈ Finset.range (2+1), y^i/(i.factorial:ℝ)) := by
      funext y
      norm_num [Finset.sum_range_succ,expEnergy,Nat.factorial]
      ring
    rw [he]
    exact h
  have ht := (isLittleO_iff_tendsto (f:=fun y : ℝ=>expEnergy y-y^2/2)
    (g:=fun y=>y^2) (by
      intro y hy
      have he : y=0 := pow_eq_zero hy
      subst y
      simp [expEnergy])).mp h'
  have ht' := ht.mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hh := ht'.add_const (1/2)
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : y≠0 := hy
  field_simp [hy']
  <;> ring

theorem kappa_deriv (y : ℝ) : HasDerivAt kappa (kappaPrime y) y := by
  by_cases hy : y=0
  · subst y
    have hA := exp_first_quotient
    have hB := exp_second_quotient
    have hdiv := hB.div hA (by norm_num : (1:ℝ)≠0)
    have hlim : Tendsto (fun y=>kappa y/y) (𝓝[≠] (0:ℝ)) (𝓝 (1/2)) := by
      apply (show Tendsto (fun y=>expEnergy y/y^2 / ((Real.exp y-1)/y)) (𝓝[≠] (0:ℝ)) (𝓝 (1/2)) by simpa using hdiv).congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : z≠0 := hz
      have he := exp_sub_one_ne z hz'
      unfold kappa
      field_simp [hz',he]
      ring
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    simpa [kappa, kappaPrime,expEnergy,smul_eq_mul,div_eq_mul_inv,mul_comm] using hlim
  · have hd : HasDerivAt expEnergy (Real.exp y-1) y := by
      unfold expEnergy
      simpa using ((Real.hasDerivAt_exp y).sub (hasDerivAt_id y)).sub_const 1
    have hh := hd.div ((Real.hasDerivAt_exp y).sub_const 1) (exp_sub_one_ne y hy)
    unfold kappa kappaPrime
    rw [if_neg hy]
    convert hh using 1
    unfold expNumerator expEnergy
    ring

theorem kappaPrime_bounds (y : ℝ) : 0<kappaPrime y ∧ kappaPrime y<1 := by
  by_cases h : y=0
  · subst y
    norm_num [kappaPrime]
  · simpa [kappaPrime,h] using exp_lambda_bounds y h

theorem kappa_identity (y : ℝ) :
    kappa y+(1-kappaPrime y)*(Real.exp (-y)-1)=0 := by
  by_cases hy : y=0
  · subst y
    norm_num [kappa,kappaPrime,expEnergy]
  · unfold kappa kappaPrime expEnergy expNumerator
    rw [if_neg hy,Real.exp_neg]
    field_simp [exp_sub_one_ne y hy,Real.exp_ne_zero]
    ring

theorem kappaPrime_cont : Continuous kappaPrime := by
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases hy : y=0
  · subst y
    have hA := exp_first_quotient
    have hB := exp_second_quotient
    have hlim := (hA.sub hB).div (hA.pow 2) (by norm_num : (1:ℝ)^2≠0)
    have hP : Tendsto kappaPrime (𝓝[≠] (0:ℝ)) (𝓝 (1/2)) := by
      apply (show Tendsto (fun z=>(((Real.exp z-1)/z)-(expEnergy z/z^2))/(((Real.exp z-1)/z)^2)) (𝓝[≠] (0:ℝ)) (𝓝 (1/2)) by convert hlim using 1 <;> norm_num).congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : z≠0 := hz
      unfold kappaPrime expEnergy expNumerator
      rw [if_neg hz']
      field_simp [hz',exp_sub_one_ne z hz']
      ring
    change Tendsto kappaPrime (𝓝 0) (𝓝 (kappaPrime 0))
    rw [←nhdsNE_sup_pure]
    apply tendsto_sup.mpr
    exact ⟨by simpa [kappaPrime] using hP,tendsto_pure_nhds _ _⟩
  · have hE : Continuous (fun y=>expNumerator y) := by unfold expNumerator; fun_prop
    have hD : Continuous (fun y=>(Real.exp y-1)^2) := by fun_prop
    have hC := hE.continuousAt.div hD.continuousAt (pow_ne_zero _ (exp_sub_one_ne y hy))
    apply hC.congr_of_eventuallyEq
    filter_upwards [IsOpen.mem_nhds isOpen_compl_singleton (show y∈({0}:Set ℝ)ᶜ from hy)] with z hz
    simp [kappaPrime,show z≠0 from hz]

#print axioms kappa_deriv
#print axioms kappaPrime_bounds
#print axioms kappa_identity
#print axioms kappaPrime_cont
end
end SevenHomoclinic
