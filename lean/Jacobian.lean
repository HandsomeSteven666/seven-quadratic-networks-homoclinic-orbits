import LocalCycleBox
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

def det2 (x y : ℝ×ℝ) := x.1*y.2-x.2*y.1
def nJac11 (a b A : ℝ) (z : ℝ×ℝ) := A*(2*z.1-(a+b)*z.2)
def nJac12 (a b A : ℝ) (z : ℝ×ℝ) := A*(-(a+b)*z.1+2*a*b*z.2)
def nJac21 (z : ℝ×ℝ) := z.2
def nJac22 (z : ℝ×ℝ) := z.1-2*z.2-1
def nTrace (a b A : ℝ) (z : ℝ×ℝ) := nJac11 a b A z+nJac22 z
def nJacApply (a b A : ℝ) (z w : ℝ×ℝ) :=
  (nJac11 a b A z*w.1+nJac12 a b A z*w.2,nJac21 z*w.1+nJac22 z*w.2)
def nRem (a b A : ℝ) (w : ℝ×ℝ) := (A*(w.1-a*w.2)*(w.1-b*w.2),w.2*(w.1-w.2))

theorem normalField_exact_diff (a b A : ℝ) (z w : ℝ×ℝ) :
    normalField a b A (z+w)-normalField a b A z=nJacApply a b A z w+nRem a b A w := by
  unfold normalField f g nJacApply nJac11 nJac12 nJac21 nJac22 nRem
  apply Prod.ext <;> change _ = _ <;> dsimp <;> ring

theorem det_transport (a b A : ℝ) (z x y : ℝ×ℝ) :
    det2 (nJacApply a b A z x) y+det2 x (nJacApply a b A z y)=nTrace a b A z*det2 x y := by
  unfold det2 nJacApply nTrace
  dsimp
  ring

theorem det_bound (x y : ℝ×ℝ) : |det2 x y|≤2*‖x‖*‖y‖ := by
  have h1 : |x.1|≤‖x‖ := le_max_left _ _
  have h2 : |x.2|≤‖x‖ := le_max_right _ _
  have h3 : |y.1|≤‖y‖ := le_max_left _ _
  have h4 : |y.2|≤‖y‖ := le_max_right _ _
  have ha := abs_sub_le (x.1*y.2) 0 (x.2*y.1)
  simp only [sub_zero,zero_sub,abs_neg,abs_mul] at ha
  have h5 := mul_le_mul h1 h4 (abs_nonneg _) (norm_nonneg _)
  have h6 := mul_le_mul h2 h3 (abs_nonneg _) (norm_nonneg _)
  unfold det2
  nlinarith

theorem normal_remainder_bound (a b A : ℝ) (w : ℝ×ℝ) :
    ‖nRem a b A w‖≤max (|A| *(1+|a|)*(1+|b|)) 2 * ‖w‖^2 := by
  have h1 : |w.1|≤‖w‖ := le_max_left _ _
  have h2 : |w.2|≤‖w‖ := le_max_right _ _
  have h3 : |w.1-a*w.2|≤(1+|a|)*‖w‖ := by
    have h := abs_sub_le w.1 0 (a*w.2)
    simp only [sub_zero,zero_sub,abs_neg,abs_mul] at h
    nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg a)]
  have h4 : |w.1-b*w.2|≤(1+|b|)*‖w‖ := by
    have h := abs_sub_le w.1 0 (b*w.2)
    simp only [sub_zero,zero_sub,abs_neg,abs_mul] at h
    nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg b)]
  have h5 : |w.1-w.2|≤2*‖w‖ := by
    have h := abs_sub_le w.1 0 w.2
    simp only [sub_zero,zero_sub,abs_neg] at h
    linarith
  unfold nRem
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  constructor
  · rw [abs_mul,abs_mul]
    have hh := mul_le_mul h3 h4 (abs_nonneg _) (by positivity : 0≤(1+|a|)*‖w‖)
    have hp := mul_le_mul_of_nonneg_left hh (abs_nonneg A)
    have hmax := mul_le_mul_of_nonneg_right
      (le_max_left (|A| *(1+|a|)*(1+|b|)) (2:ℝ)) (sq_nonneg ‖w‖)
    nlinarith
  · rw [abs_mul]
    have hh := mul_le_mul h2 h5 (abs_nonneg _) (norm_nonneg _)
    have hmax := mul_le_mul_of_nonneg_right
      (le_max_right (|A| *(1+|a|)*(1+|b|)) (2:ℝ)) (sq_nonneg ‖w‖)
    nlinarith

theorem normal_tangent_derivative (a b A : ℝ) (u : ℝ→(ℝ×ℝ))
    (hu : ∀ t,HasDerivAt u (normalField a b A (u t)) t) (t : ℝ) :
    HasDerivAt (fun t=>normalField a b A (u t))
      (nJacApply a b A (u t) (normalField a b A (u t))) t := by
  have hx : HasDerivAt (fun t=>(u t).1) (f a b A (u t).1 (u t).2) t := (hu t).fst
  have hy : HasDerivAt (fun t=>(u t).2) (g (u t).1 (u t).2) t := (hu t).snd
  have h1 := ((hx.sub (hy.const_mul a)).const_mul A).mul (hx.sub (hy.const_mul b))
  have h2 := hy.mul ((hx.sub hy).sub_const 1)
  have hh := h1.prodMk h2
  convert hh using 1
  apply Prod.ext <;> unfold nJacApply nJac11 nJac12 nJac21 nJac22 normalField <;> dsimp <;> ring

theorem determinant_difference_derivative (a b A : ℝ) (u v : ℝ→(ℝ×ℝ))
    (hu : ∀ t,HasDerivAt u (normalField a b A (u t)) t)
    (hv : ∀ t,HasDerivAt v (normalField a b A (v t)) t) (t : ℝ) :
    HasDerivAt (fun t=>det2 (normalField a b A (u t)) (v t-u t))
      (nTrace a b A (u t)*det2 (normalField a b A (u t)) (v t-u t)+
        det2 (normalField a b A (u t)) (nRem a b A (v t-u t))) t := by
  let x := fun t=>normalField a b A (u t)
  let y := fun t=>v t-u t
  have hx := normal_tangent_derivative a b A u hu t
  have hy : HasDerivAt y (nJacApply a b A (u t) (y t)+nRem a b A (y t)) t := by
    have hh := (hv t).sub (hu t)
    have he := normalField_exact_diff a b A (u t) (y t)
    have hEq : u t+y t=v t := by unfold y; abel
    rw [hEq] at he
    rwa [he] at hh
  have hx1 : HasDerivAt (fun q=>(x q).1) (nJacApply a b A (u t) (x t)).1 t := hx.fst
  have hx2 : HasDerivAt (fun q=>(x q).2) (nJacApply a b A (u t) (x t)).2 t := hx.snd
  have hy1 : HasDerivAt (fun q=>(y q).1) (nJacApply a b A (u t) (y t)+nRem a b A (y t)).1 t := hy.fst
  have hy2 : HasDerivAt (fun q=>(y q).2) (nJacApply a b A (u t) (y t)+nRem a b A (y t)).2 t := hy.snd
  have hh := (hx1.mul hy2).sub (hx2.mul hy1)
  convert hh using 1
  have he := det_transport a b A (u t) (x t) (y t)
  change _ = _ at he
  unfold det2 at he ⊢
  dsimp [x,y] at he ⊢
  change _ = _
  linear_combination -he

#print axioms normalField_exact_diff
#print axioms normal_remainder_bound
#print axioms determinant_difference_derivative
end
end SevenHomoclinic
