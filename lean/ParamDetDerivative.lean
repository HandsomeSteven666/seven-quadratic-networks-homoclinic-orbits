import NeutralRotation
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem parameter_exact_diff (a b A h : ℝ) (z w : ℝ×ℝ) :
    normalField a b (A+h) (z+w)-normalField a b A z =
      nJacApply a b A z w+nRem a b A w+h • parameterField a b z+
        h • (parameterField a b (z+w)-parameterField a b z) := by
  unfold normalField nJacApply nRem parameterField nJac11 nJac12 nJac21 nJac22 f g
  apply Prod.ext <;> dsimp <;> ring

theorem parameter_lip_bounded (a b R : ℝ) (hR : 0≤R)
    (u v : ℝ×ℝ) (hu : ‖u‖≤R) (hv : ‖v‖≤R) :
    ‖parameterField a b v-parameterField a b u‖ ≤
      (2*(1+|a|)*(1+|b|)*R)*‖v-u‖ := by
  have hl (c : ℝ) (z : ℝ×ℝ) : |z.1-c*z.2|≤(1+|c|)*‖z‖ := by
    have h1 : |z.1|≤‖z‖ := le_max_left _ _
    have h2 : |z.2|≤‖z‖ := le_max_right _ _
    have h := abs_sub_le z.1 0 (c*z.2)
    simp only [sub_zero,zero_sub,abs_neg,abs_mul] at h
    exact h.trans (by rw [add_mul,one_mul]; exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)))
  let w := v-u
  have ha0 : 0≤1+|a| := by positivity
  have hb0 : 0≤1+|b| := by positivity
  have hA := hl a w
  have hB := hl b w
  have huA := (hl a u).trans (mul_le_mul_of_nonneg_left hu ha0)
  have hvB := (hl b v).trans (mul_le_mul_of_nonneg_left hv hb0)
  have he : (v.1-a*v.2)*(v.1-b*v.2)-(u.1-a*u.2)*(u.1-b*u.2)=
      (w.1-a*w.2)*(v.1-b*v.2)+(u.1-a*u.2)*(w.1-b*w.2) := by unfold w; dsimp; ring
  unfold parameterField
  rw [Prod.norm_def]
  dsimp
  rw [sub_self,abs_zero,max_eq_left (abs_nonneg _),he]
  have h := abs_add_le ((w.1-a*w.2)*(v.1-b*v.2)) ((u.1-a*u.2)*(w.1-b*w.2))
  rw [abs_mul,abs_mul] at h
  have h1 := mul_le_mul hA hvB (abs_nonneg _) (mul_nonneg ha0 (norm_nonneg _))
  have h2 := mul_le_mul huA hB (abs_nonneg _) (mul_nonneg ha0 hR)
  exact h.trans ((add_le_add h1 h2).trans_eq (by unfold w; ring))

theorem parameter_det_derivative_at (a b A h : ℝ) (u v : ℝ→(ℝ×ℝ)) (t : ℝ)
    (hu : HasDerivAt u (normalField a b A (u t)) t)
    (hv : HasDerivAt v (normalField a b (A+h) (v t)) t) :
    HasDerivAt (fun t=>det2 (normalField a b A (u t)) (v t-u t))
      (nTrace a b A (u t)*det2 (normalField a b A (u t)) (v t-u t)+
        h*det2 (normalField a b A (u t)) (parameterField a b (u t))+
        det2 (normalField a b A (u t))
          (nRem a b A (v t-u t)+h • (parameterField a b (v t)-parameterField a b (u t)))) t := by
  let x := fun t=>normalField a b A (u t)
  let y := fun t=>v t-u t
  have hx := normal_tangent_derivative_at a b A u t hu
  have hy : HasDerivAt y (nJacApply a b A (u t) (y t)+nRem a b A (y t)+
      h • parameterField a b (u t)+h • (parameterField a b (v t)-parameterField a b (u t))) t := by
    have hh := hv.sub hu
    have he := parameter_exact_diff a b A h (u t) (y t)
    have hEq : u t+y t=v t := by unfold y; abel
    rw [hEq] at he
    rwa [he] at hh
  have hx1 : HasDerivAt (fun t=>(x t).1) (nJacApply a b A (u t) (x t)).1 t := hx.fst
  have hx2 : HasDerivAt (fun t=>(x t).2) (nJacApply a b A (u t) (x t)).2 t := hx.snd
  let D := nJacApply a b A (u t) (y t)+nRem a b A (y t)+h • parameterField a b (u t)+h • (parameterField a b (v t)-parameterField a b (u t))
  have hy1 : HasDerivAt (fun t=>(y t).1) D.1 t := hy.fst
  have hy2 : HasDerivAt (fun t=>(y t).2) D.2 t := hy.snd
  have hh := (hx1.mul hy2).sub (hx2.mul hy1)
  convert hh using 1
  have he := det_transport a b A (u t) (x t) (y t)
  unfold det2 at he ⊢
  dsimp [x,y,D] at he ⊢
  linear_combination -he

#print axioms parameter_exact_diff
#print axioms parameter_lip_bounded
#print axioms parameter_det_derivative_at
end
end SevenHomoclinic
