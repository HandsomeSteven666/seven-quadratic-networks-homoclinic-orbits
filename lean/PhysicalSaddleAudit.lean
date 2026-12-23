import PhysicalBifurcation
namespace SevenHomoclinic
noncomputable section

theorem physical_partial_derivatives (r s c k1 k2 k3 k4 x y : ℝ) :
    HasDerivAt (fun u=>physF c k1 k2 k4 u y) (physJac11 k1 k2 x y) x ∧
    HasDerivAt (fun v=>physF c k1 k2 k4 x v) (physJac12 c k2 k4 x y) y ∧
    HasDerivAt (fun u=>physG r s k2 k3 k4 u y) (physJac21 r k2 y) x ∧
    HasDerivAt (fun v=>physG r s k2 k3 k4 x v) (physJac22 r s k2 k3 k4 x y) y := by
  have hx := hasDerivAt_id x
  have hy := hasDerivAt_id y
  refine ⟨?_,?_,?_,?_⟩
  · unfold physF physJac11
    convert ((((hx.pow 2).const_mul k1).sub ((hx.const_mul k2).mul_const y)).add_const (c*k4*y*y)) using 1
    <;> (try funext z) <;> (try simp only [id_eq]) <;> ring
  · unfold physF physJac12
    convert (((hy.const_mul (k2*x)).neg.add_const (k1*x*x)).add ((hy.pow 2).const_mul (c*k4))) using 1
    <;> (try funext z) <;> (try simp only [id_eq]) <;> ring
  · unfold physG physJac21
    convert ((((hx.const_mul (r*k2)).mul_const y).sub_const (k3*y)).sub_const (s*k4*y*y)) using 1
    <;> (try funext z) <;> (try simp only [id_eq]) <;> ring
  · unfold physG physJac22
    convert (((hy.const_mul (r*k2*x)).sub (hy.const_mul k3)).sub ((hy.pow 2).const_mul (s*k4))) using 1
    <;> (try funext z) <;> (try simp only [id_eq]) <;> ring

/-- A negative determinant forces two distinct real roots of the characteristic
polynomial, one strictly negative and one strictly positive. -/
theorem saddle_characteristic_roots (tr det : ℝ) (hd : det<0) :
    ∃ lamS lamU : ℝ,lamS<0 ∧ 0<lamU ∧
      lamS^2-tr*lamS+det=0 ∧ lamU^2-tr*lamU+det=0 := by
  let D := tr^2-4*det
  let q := Real.sqrt D
  have hD : 0<D := by unfold D; nlinarith [sq_nonneg tr]
  have hq2 : q^2=D := Real.sq_sqrt hD.le
  have hq : 0<q := Real.sqrt_pos.mpr hD
  have hQtr : |tr|<q := by
    by_contra! h
    have hh := pow_le_pow_left₀ hq.le h 2
    rw [sq_abs] at hh
    unfold D at hq2
    linarith
  have hn : tr-q<0 := by linarith [le_abs_self tr]
  have hp : 0<tr+q := by linarith [neg_le_abs tr]
  refine ⟨(tr-q)/2,(tr+q)/2,div_neg_of_neg_of_pos hn (by norm_num),div_pos hp (by norm_num),?_,?_⟩
  · unfold D at hq2
    nlinarith
  · unfold D at hq2
    nlinarith

#print axioms physical_partial_derivatives
#print axioms saddle_characteristic_roots
end
end SevenHomoclinic
