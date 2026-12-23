import Jacobian
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem normal_tangent_derivative_at (a b A : ℝ) (u : ℝ→(ℝ×ℝ))
    (t : ℝ) (hu : HasDerivAt u (normalField a b A (u t)) t) :
    HasDerivAt (fun t=>normalField a b A (u t))
      (nJacApply a b A (u t) (normalField a b A (u t))) t := by
  have hx : HasDerivAt (fun t=>(u t).1) (f a b A (u t).1 (u t).2) t := hu.fst
  have hy : HasDerivAt (fun t=>(u t).2) (g (u t).1 (u t).2) t := hu.snd
  have h1 := ((hx.sub (hy.const_mul a)).const_mul A).mul (hx.sub (hy.const_mul b))
  have h2 := hy.mul ((hx.sub hy).sub_const 1)
  have hh := h1.prodMk h2
  convert hh using 1
  apply Prod.ext <;> unfold nJacApply nJac11 nJac12 nJac21 nJac22 normalField <;> dsimp <;> ring

theorem determinant_difference_derivative_at (a b A : ℝ) (u v : ℝ→(ℝ×ℝ))
    (t : ℝ) (hu : HasDerivAt u (normalField a b A (u t)) t)
    (hv : HasDerivAt v (normalField a b A (v t)) t) :
    HasDerivAt (fun t=>det2 (normalField a b A (u t)) (v t-u t))
      (nTrace a b A (u t)*det2 (normalField a b A (u t)) (v t-u t)+
        det2 (normalField a b A (u t)) (nRem a b A (v t-u t))) t := by
  let x := fun t=>normalField a b A (u t)
  let y := fun t=>v t-u t
  have hx := normal_tangent_derivative_at a b A u t hu
  have hy : HasDerivAt y (nJacApply a b A (u t) (y t)+nRem a b A (y t)) t := by
    have hh := hv.sub hu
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


#print axioms determinant_difference_derivative_at
end
end SevenHomoclinic
