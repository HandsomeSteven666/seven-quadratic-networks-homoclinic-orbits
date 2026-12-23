import Core
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

def projQ (a b : ℝ) := a*b/(a+b)
def projEps (a b : ℝ) := (b-a)/(a+b)
def projD (a b : ℝ) := 2*projQ a b-1
def projC (a b : ℝ) := projD a b+projEps a b
def projXi (q ε X Y : ℝ) := (1-2*q*Y/X)/ε
def projV (q θ X : ℝ) := 2*q*θ/X
def projInvX (q θ v : ℝ) := 2*q*θ/v
def projInvY (θ ε ξ v : ℝ) := θ*(1-ε*ξ)/v
def projF (θ D ε ξ : ℝ) := θ*(D+ε*ξ)-ε/2*(ξ^2-1)
def projGamma (ε ξ : ℝ) := ε^2*(ξ^2-1)/(2*(1-ε*ξ))

theorem proj_parameters (a b : ℝ) (ha : 1<a) (hb : a<b) :
    0<projQ a b ∧ 0<projEps a b ∧ projEps a b<1 ∧
      0<projD a b-projEps a b ∧ 0<projC a b ∧
      a=2*projQ a b/(1+projEps a b) ∧
      b=2*projQ a b/(1-projEps a b) ∧
      b-a=4*projQ a b*projEps a b/(1-projEps a b^2) := by
  have hA : 0<a := by linarith
  have hB : 0<b := by linarith
  have hS : 0<a+b := by positivity
  have hε : 0<projEps a b := div_pos (sub_pos.mpr hb) hS
  have hε1 : projEps a b<1 := (div_lt_one hS).mpr (by linarith)
  have hD : projD a b-projEps a b=2*b*(a-1)/(a+b) := by
    unfold projD projQ projEps
    field_simp [ne_of_gt hS]
    ring
  have hC : projC a b=2*a*(b-1)/(a+b) := by
    unfold projC projD projQ projEps
    field_simp [ne_of_gt hS]
    ring
  have hp1 : 1+projEps a b≠0 := by linarith
  have hp2 : 1-projEps a b≠0 := by linarith
  have hp3 : 1-projEps a b^2≠0 := by nlinarith
  refine ⟨div_pos (mul_pos hA hB) hS,hε,hε1,?_,?_,?_,?_,?_⟩
  · rw [hD]; exact div_pos (mul_pos (mul_pos (by norm_num) hB) (by linarith)) hS
  · rw [hC]; exact div_pos (mul_pos (mul_pos (by norm_num) hA) (by linarith)) hS
  · apply (eq_div_iff hp1).mpr
    unfold projQ projEps
    field_simp [ne_of_gt hS]
    ring
  · apply (eq_div_iff hp2).mpr
    unfold projQ projEps
    field_simp [ne_of_gt hS]
    ring
  · apply (eq_div_iff hp3).mpr
    unfold projQ projEps
    field_simp [ne_of_gt hS]
    ring

theorem proj_inverse (q ε θ X Y : ℝ) (hq : q≠0) (he : ε≠0) (ht : θ≠0) (hX : X≠0) :
    projInvX q θ (projV q θ X)=X ∧ 
      projInvY θ ε (projXi q ε X Y) (projV q θ X)=Y := by
  unfold projInvX projInvY projV projXi
  constructor <;> field_simp [hq,he,ht,hX] <;> ring

def expEnergy (y : ℝ) := Real.exp y-y-1
def expNumerator (y : ℝ) := 1+Real.exp y*(y-1)

theorem expEnergy_pos (y : ℝ) (hy : y≠0) : 0<expEnergy y := by
  have hd (t : ℝ) : HasDerivAt expEnergy (Real.exp t-1) t := by
    unfold expEnergy
    simpa using ((Real.hasDerivAt_exp t).sub (hasDerivAt_id t)).sub_const 1
  have h0 : expEnergy 0=0 := by simp [expEnergy]
  have hc : Continuous expEnergy := continuous_iff_continuousAt.mpr (fun t=>(hd t).continuousAt)
  rcases lt_or_gt_of_ne hy with h|h
  · have hs := strictAntiOn_of_deriv_neg (convex_Iic (0:ℝ)) hc.continuousOn
        (fun t ht=>by
          rw [(hd t).deriv]
          have hh : t<0 := by simpa using ht
          have he := Real.exp_lt_exp.mpr hh
          rw [Real.exp_zero] at he
          linarith)
    have hh := hs (show y∈Iic (0:ℝ) from le_of_lt h) (right_mem_Iic) h
    rwa [h0] at hh
  · have hs := strictMonoOn_of_deriv_pos (convex_Ici (0:ℝ)) hc.continuousOn
        (fun t ht=>by
          rw [(hd t).deriv]
          have hh : 0<t := by simpa using ht
          have he := Real.exp_lt_exp.mpr hh
          rw [Real.exp_zero] at he
          linarith)
    have hh := hs (left_mem_Ici) (show y∈Ici (0:ℝ) from le_of_lt h) h
    rwa [h0] at hh

theorem expNumerator_pos (y : ℝ) (hy : y≠0) : 0<expNumerator y := by
  have hd (t : ℝ) : HasDerivAt expNumerator (t*Real.exp t) t := by
    unfold expNumerator
    convert ((Real.hasDerivAt_exp t).mul ((hasDerivAt_id t).sub_const 1)).const_add 1 using 1
    simp only [id_eq]
    ring
  have h0 : expNumerator 0=0 := by simp [expNumerator]
  have hc : Continuous expNumerator := continuous_iff_continuousAt.mpr (fun t=>(hd t).continuousAt)
  rcases lt_or_gt_of_ne hy with h|h
  · have hs := strictAntiOn_of_deriv_neg (convex_Iic (0:ℝ)) hc.continuousOn
        (fun t ht=>by
          rw [(hd t).deriv]
          have hh : t<0 := by simpa using ht
          exact mul_neg_of_neg_of_pos hh (Real.exp_pos _))
    have hh := hs (show y∈Iic (0:ℝ) from le_of_lt h) (right_mem_Iic) h
    rwa [h0] at hh
  · have hs := strictMonoOn_of_deriv_pos (convex_Ici (0:ℝ)) hc.continuousOn
        (fun t ht=>by
          rw [(hd t).deriv]
          have hh : 0<t := by simpa using ht
          exact mul_pos hh (Real.exp_pos _))
    have hh := hs (left_mem_Ici) (show y∈Ici (0:ℝ) from le_of_lt h) h
    rwa [h0] at hh

theorem exp_lambda_bounds (y : ℝ) (hy : y≠0) :
    0<expNumerator y/(Real.exp y-1)^2 ∧ expNumerator y/(Real.exp y-1)^2<1 := by
  have he : Real.exp y-1≠0 := by
    intro h
    apply hy
    apply Real.exp_injective
    rw [Real.exp_zero]
    linarith
  have hh : (Real.exp y-1)^2-expNumerator y=Real.exp y*expEnergy y := by
    unfold expNumerator expEnergy
    ring
  refine ⟨div_pos (expNumerator_pos y hy) (sq_pos_of_ne_zero he),?_⟩
  apply (div_lt_one (sq_pos_of_ne_zero he)).mpr
  have hp := mul_pos (Real.exp_pos y) (expEnergy_pos y hy)
  linarith

#print axioms proj_parameters
#print axioms proj_inverse
#print axioms exp_lambda_bounds
end
end SevenHomoclinic
