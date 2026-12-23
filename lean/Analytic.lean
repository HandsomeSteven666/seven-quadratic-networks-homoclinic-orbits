import Bounds
open scoped Topology
namespace SevenHomoclinic
noncomputable section

theorem derivatives_x (a b A x y : ℝ) :
    HasDerivAt (fun z => f a b A z y) (Jxx a b A x y) x ∧
    HasDerivAt (fun z => f a b A x z) (Jxy a b A x y) y := by
  constructor
  · have h := (((hasDerivAt_id x).sub_const (a*y)).const_mul A).mul
      ((hasDerivAt_id x).sub_const (b*y))
    convert h using 1
    unfold Jxx; simp only [id_eq]; ring
  · have h1 := (hasDerivAt_const y x).sub ((hasDerivAt_id y).const_mul a)
    have h2 := (hasDerivAt_const y x).sub ((hasDerivAt_id y).const_mul b)
    have h := (h1.const_mul A).mul h2
    convert h using 1
    unfold Jxy; simp only [id_eq]; ring

theorem derivatives_y (x y : ℝ) :
    HasDerivAt (fun z => g z y) (Jyx y) x ∧
    HasDerivAt (fun z => g x z) (Jyy x y) y := by
  constructor
  · have h := (((hasDerivAt_id x).sub_const y).sub_const 1).const_mul y
    convert h using 1
    simp [Jyx]
  · have h := (hasDerivAt_id y).mul
      (((hasDerivAt_const y x).sub (hasDerivAt_id y)).sub_const 1)
    convert h using 1
    unfold Jyy; simp only [id_eq]; ring

/-- First Lyapunov coefficient computed from quadratic normal-form derivatives.
This identity verifies the coefficient, not the Hopf existence theorem itself. -/
def hopfCoefficient (a b : ℝ) : ℝ :=
  let R := b-1
  let δ := b-a
  let Puu : ℝ := 0
  let Puv := -Real.sqrt R
  let Pvv : ℝ := 0
  let Quu := -2*Real.sqrt R*(a-1)/δ
  let Quv := -2*R/δ
  let Qvv := -2*Real.sqrt R/δ
  (Puv*(Puu+Pvv)-Quv*(Quu+Qvv)-Puu*Quu+Pvv*Qvv)/(16*(1/Real.sqrt R))

theorem hopf_coefficient_exact (a b : ℝ) (ha : 1<a) (hb : a<b) :
    hopfCoefficient a b = -a*(b-1)^2/(4*(b-a)^2) := by
  have hR : 0 < b-1 := sub_pos.mpr (lt_trans ha hb)
  have hd : 0<b-a := sub_pos.mpr hb
  have hs : 0<Real.sqrt (b-1) := Real.sqrt_pos.2 hR
  have hsq := Real.sq_sqrt (le_of_lt hR)
  unfold hopfCoefficient
  dsimp
  field_simp [ne_of_gt hs,ne_of_gt hd]
  ring_nf
  rw [show Real.sqrt (-1+b)^2=b-1 by rw [show -1+b=b-1 by ring]; exact hsq]
  ring

theorem hopf_coefficient_neg (a b : ℝ) (ha : 1<a) (hb : a<b) :
    hopfCoefficient a b < 0 := by
  rw [hopf_coefficient_exact a b ha hb]
  have hR : 0 < b-1 := sub_pos.mpr (lt_trans ha hb)
  have hd : 0<b-a := sub_pos.mpr hb
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hR)) (by positivity)

def nodeThreshold (b : ℝ) := (Real.sqrt b + Real.sqrt (b-1))^2

theorem threshold_factorization (b h : ℝ) (hb : 1<b) :
    (h-1)^2-4*h*(b-1) =
      (h-nodeThreshold b)*(h-(Real.sqrt b-Real.sqrt (b-1))^2) := by
  unfold nodeThreshold
  have hs1 : Real.sqrt b ^ 2 = b := Real.sq_sqrt (by linarith)
  have hs2 : Real.sqrt (b-1)^2 = b-1 := Real.sq_sqrt (by linarith)
  nlinarith [mul_nonneg (sq_nonneg (Real.sqrt b)) (sq_nonneg (Real.sqrt (b-1))),
    calc (Real.sqrt b)^4 = ((Real.sqrt b)^2)^2 := by ring
         _ = b^2 := by rw [hs1],
    calc (Real.sqrt (b-1))^4 = ((Real.sqrt (b-1))^2)^2 := by ring
         _ = (b-1)^2 := by rw [hs2],
    calc (Real.sqrt b)^2*(Real.sqrt (b-1))^2 = b*(b-1) := by rw [hs1,hs2],
    calc h*(Real.sqrt b)^2 = h*b := by rw [hs1],
    calc h*(Real.sqrt (b-1))^2 = h*(b-1) := by rw [hs2]]

theorem node_discriminant_nonnegative (b h : ℝ) (hb : 1<b)
    (hh : nodeThreshold b ≤ h) : 0 ≤ (h-1)^2-4*h*(b-1) := by
  rw [threshold_factorization b h hb]
  have hs : 0 ≤ Real.sqrt b * Real.sqrt (b-1) := by positivity
  have hs' : (Real.sqrt b-Real.sqrt (b-1))^2 ≤ nodeThreshold b := by
    unfold nodeThreshold
    nlinarith
  exact mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr (hs'.trans hh))

#print axioms derivatives_x
#print axioms derivatives_y
#print axioms hopf_coefficient_exact
#print axioms hopf_coefficient_neg
#print axioms node_discriminant_nonnegative
end
end SevenHomoclinic

