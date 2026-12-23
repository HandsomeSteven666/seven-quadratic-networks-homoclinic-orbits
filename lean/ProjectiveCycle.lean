import CycleStrip
import ShiftedDamping
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open Set Filter
namespace SevenHomoclinic
noncomputable section

def projTheta (a b A : ℝ) := 1/(A*(b-a))
def projLogY (q C X : ℝ) := Real.log (2*q/(C*X))
def projSpeed (a b A Y : ℝ) := A*(b-a)*Y/projEps a b

theorem proj_Theta_bounds (a b A : ℝ) (ha : 1<a) (hb : a<b)
    (hA : hopfValue a b<A) :
    0<projTheta a b A ∧ projTheta a b A<1 := by
  have hd := sub_pos.mpr hb
  have h := (div_lt_iff₀ hd).mp hA
  unfold projTheta
  exact ⟨one_div_pos.mpr (by linarith), (div_lt_one (by linarith : 0<A*(b-a))).mpr h⟩

theorem proj_path_strip (a b X Y : ℝ) (ha : 1<a) (hb : a<b) (hX : 0<X) (hY : 0<Y)
    (h : a*Y<X) :
    -1<projXi (projQ a b) (projEps a b) X Y ∧
      projEps a b*projXi (projQ a b) (projEps a b) X Y<1 := by
  obtain ⟨hq,he,he1,_,_,hae,_,_⟩ := proj_parameters a b ha hb
  let q := projQ a b
  let e := projEps a b
  have hk : 2*q*Y/X<1+e := by
    apply (div_lt_iff₀ hX).mpr
    have hh := mul_lt_mul_of_pos_left h (show 0<1+e by linarith)
    have heq : (1+e)*a=2*q := by
      change (1+projEps a b)*a=2*projQ a b
      nth_rw 2 [hae]
      field_simp [show 1+projEps a b≠0 by linarith]
    rw [←mul_assoc,heq] at hh
    exact hh
  constructor
  · unfold projXi
    apply (lt_div_iff₀ he).mpr
    linarith
  · unfold projXi
    rw [mul_div_cancel₀ _ (ne_of_gt he)]
    have hh : 0<2*projQ a b*Y/X := by positivity
    linarith

theorem proj_speed_eq (a b A X Y : ℝ) (ha : 1<a) (hb : a<b)
    (hA : 0<A) (hX : 0<X) :
    projTime (projEps a b) (projXi (projQ a b) (projEps a b) X Y)
      (projV (projQ a b) (projTheta a b A) X)=projSpeed a b A Y := by
  obtain ⟨hq,he,_,_,_,_,_,_⟩ := proj_parameters a b ha hb
  have hθ : projTheta a b A≠0 := ne_of_gt (one_div_pos.mpr (mul_pos hA (sub_pos.mpr hb)))
  unfold projTime projXi projV projSpeed projTheta
  field_simp [ne_of_gt hq,ne_of_gt he,ne_of_gt hA,ne_of_gt hX,ne_of_gt (sub_pos.mpr hb)]
  ring

theorem proj_vector_actual (a b A X Y : ℝ) (ha : 1<a) (hb : a<b)
    (hA : 0<A) (hX : 0<X) (hY : 0<Y) (hXY : a*Y<X) :
    let q := projQ a b
    let e := projEps a b
    let θ := projTheta a b A
    let C := projC a b
    let ξ := projXi q e X Y
    let y := projLogY q C X
    let w := projSpeed a b A Y
    (2*q*Y/X^2*f a b A X Y-2*q/X*g X Y)/e =
      w*(θ*C*(Real.exp y-1)-lienardF e θ ξ) ∧
      -f a b A X Y/X=w*(-projGamma e ξ) := by
  intro q e θ C ξ y w
  obtain ⟨hq,he,he1,hD,hC,hae,hbe,hde⟩ := proj_parameters a b ha hb
  have hθ : 0<θ := one_div_pos.mpr (mul_pos hA (sub_pos.mpr hb))
  let v := projV q θ X
  have hv : 0<v := by unfold v projV; positivity
  have hs := proj_path_strip a b X Y ha hb hX hY hXY
  have hr := projective_vector_reduction q e θ ξ v hq he he1 hθ hv hs.2
  dsimp only at hr
  have hAeq : A=(1-e^2)/(4*q*e*θ) := by
    have hh : 0<1-e^2 := by nlinarith
    apply (eq_div_iff (by positivity : 4*q*e*θ≠0)).mpr
    have hd : A*θ*(b-a)=1 := by unfold θ projTheta; field_simp [ne_of_gt hA,ne_of_gt (sub_pos.mpr hb)]
    have heq : b-a=4*q*e/(1-e^2) := hde
    rw [heq] at hd
    field_simp [ne_of_gt hh] at hd
    nlinarith only [hd]
  have hh := proj_inverse q e θ X Y (ne_of_gt hq) (ne_of_gt he) (ne_of_gt hθ) (ne_of_gt hX)
  rw [←hae,←hbe,←hAeq,hh.1,hh.2] at hr
  have hspeed : projTime e ξ v=w := proj_speed_eq a b A X Y ha hb hA hX
  rw [hspeed] at hr
  have hexp : Real.exp y=2*q/(C*X) := Real.exp_log (by positivity)
  have hf : v-projF θ (2*q-1) e ξ=θ*C*(Real.exp y-1)-lienardF e θ ξ := by
    rw [hexp]
    unfold v projV projF lienardF C projC projD
    change 2*q*θ/X-(θ*(2*q-1+e*ξ)-e/2*(ξ^2-1)) =
      θ*(2*q-1+e)*(2*q/((2*q-1+e)*X)-1)-e*(ξ-1)*(θ-(ξ+1)/2)
    have hC' : 2*q-1+e≠0 := ne_of_gt hC
    field_simp [ne_of_gt hX,hC']
    ring
  constructor
  · rw [hf] at hr
    exact hr.1
  · apply (mul_right_cancel₀ (ne_of_gt hv))
    calc
      (-f a b A X Y/X)*v = (-2*q*θ/X^2)*f a b A X Y := by unfold v projV; ring
      _ = w*(-projGamma e ξ*v) := hr.2
      _ = _ := by ring

#print axioms proj_path_strip
#print axioms proj_vector_actual
end
end SevenHomoclinic
