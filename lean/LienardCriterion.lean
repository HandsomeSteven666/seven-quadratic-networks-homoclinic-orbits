import ProjectiveODE
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

def lienardF (ε θ ξ : ℝ) := ε*(ξ-1)*(θ-(ξ+1)/2)
def lienardDamping (ε θ ξ : ℝ) := ε*(θ-ξ)
def lienardRatio (ε θ ξ : ℝ) := (2/ε)*(θ-ξ)*(1-ε*ξ)/(ξ^2-1)

theorem lienardF_deriv (ε θ ξ : ℝ) :
    HasDerivAt (lienardF ε θ) (lienardDamping ε θ ξ) ξ := by
  unfold lienardF lienardDamping
  have h1 := (hasDerivAt_id ξ).sub_const 1
  have h2 := (((hasDerivAt_id ξ).add_const 1).div_const 2).const_sub θ
  convert (h1.mul h2).const_mul ε using 1
  · funext x
    simp only [id_eq]
    ring
  · simp only [id_eq]
    ring

theorem lienardRatio_eq (ε θ ξ : ℝ) (he : 0<ε) (hL : -1<ξ) (hR : ε*ξ<1) (hneq : ξ≠1) :
    lienardDamping ε θ ξ/projGamma ε ξ=lienardRatio ε θ ξ := by
  have h1 : ξ^2-1≠0 := by
    intro h
    have hh : (ξ-1)*(ξ+1)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with hh|hh
    · exact hneq (by linarith)
    · linarith
  unfold lienardDamping projGamma lienardRatio
  field_simp [ne_of_gt he,h1]
  ring

theorem lienardRatio_deriv (ε θ ξ : ℝ) (he : 0<ε) (hL : -1<ξ) (hneq : ξ≠1) :
    HasDerivAt (lienardRatio ε θ)
      ((2/ε)*((1+θ*ε)*(ξ^2+1)-2*(θ+ε)*ξ)/(ξ^2-1)^2) ξ := by
  have hn : ξ^2-1≠0 := by
    intro h
    have hh : (ξ-1)*(ξ+1)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with hh|hh
    · exact hneq (by linarith)
    · linarith
  have h1 := (hasDerivAt_id ξ).const_sub θ
  have h2 := ((hasDerivAt_id ξ).const_mul ε).const_sub 1
  have h3 := ((hasDerivAt_id ξ).pow 2).sub_const 1
  have hh := (((h1.const_mul (2/ε)).mul h2).div h3 hn)
  convert hh using 1
  simp only [id_eq]
  field_simp [ne_of_gt he,hn]
  ring

theorem lienardRatio_deriv_positive (ε θ ξ : ℝ) (he : 0<ε) (he1 : ε<1)
    (ht : 0<θ) (ht1 : θ<1) (hL : -1<ξ) (hneq : ξ≠1) :
    0<deriv (lienardRatio ε θ) ξ := by
  rw [(lienardRatio_deriv ε θ ξ he hL hneq).deriv]
  have hn : ξ^2-1≠0 := by
    intro h
    have hh : (ξ-1)*(ξ+1)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with hh|hh
    · exact hneq (by linarith)
    · linarith
  have hp : 0<(1-θ)*(1-ε) := mul_pos (sub_pos.mpr ht1) (sub_pos.mpr he1)
  have h1 : (1+θ*ε)*(ξ^2+1)-2*(θ+ε)*ξ =
      ((1-θ)*(1-ε))*(ξ^2+1)+(θ+ε)*(ξ-1)^2 := by ring
  rw [h1]
  exact div_pos (mul_pos (div_pos (by norm_num) he)
    (add_pos_of_pos_of_nonneg (mul_pos hp (by positivity)) (mul_nonneg (by linarith) (sq_nonneg _))))
    (sq_pos_of_ne_zero hn)

theorem zhang_sign_conditions (ε θ C ξ y : ℝ) (he : 0<ε) (he1 : ε<1)
    (ht : 0<θ) (ht1 : θ<1) (hC : 0<C)
    (hL : -1<ξ) (hR : ε*ξ<1) (hneq : ξ≠1) :
    0<deriv (fun y=>θ*C*(Real.exp y-1)) y ∧
      0<(ξ-1)*projGamma ε ξ ∧
      lienardDamping ε θ 1*deriv (lienardRatio ε θ) ξ<0 := by
  have hh := ((Real.hasDerivAt_exp y).sub_const 1).const_mul (θ*C)
  rw [hh.deriv]
  refine ⟨mul_pos (mul_pos ht hC) (Real.exp_pos y),?_,?_⟩
  · rw [mul_comm]
    exact gamma_sign ε ξ he hL hR hneq
  · unfold lienardDamping
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg he (sub_neg.mpr ht1))
      (lienardRatio_deriv_positive ε θ ξ he he1 ht ht1 hL hneq)

#print axioms lienardRatio_eq
#print axioms lienardRatio_deriv_positive
#print axioms zhang_sign_conditions
end
end SevenHomoclinic
