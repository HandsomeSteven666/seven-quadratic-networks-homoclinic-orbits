import Projective
import Orbit
open Set Filter
namespace SevenHomoclinic
noncomputable section

def projTime (ε ξ v : ℝ) := (1-ε*ξ)/(ε*v)

theorem projective_vector_reduction (q ε θ ξ v : ℝ)
    (hq : 0<q) (he : 0<ε) (he1 : ε<1) (ht : 0<θ) (hv : 0<v) (hR : ε*ξ<1) :
    let a := 2*q/(1+ε)
    let b := 2*q/(1-ε)
    let A := (1-ε^2)/(4*q*ε*θ)
    let X := projInvX q θ v
    let Y := projInvY θ ε ξ v
    (2*q*Y/X^2*f a b A X Y-2*q/X*g X Y)/ε =
      projTime ε ξ v*(v-projF θ (2*q-1) ε ξ) ∧
    (-2*q*θ/X^2)*f a b A X Y =
      projTime ε ξ v*(-projGamma ε ξ*v) := by
  have hq0 := ne_of_gt hq
  have hε0 := ne_of_gt he
  have ht0 := ne_of_gt ht
  have hv0 := ne_of_gt hv
  have hm : 1-ε≠0 := by linarith
  have hp : 1+ε≠0 := by linarith
  have hX0 : projInvX q θ v≠0 := by unfold projInvX; positivity
  intro a b A X Y
  dsimp [a,b,A,X,Y,projInvX,projInvY,projTime,projF,projGamma]
  unfold f g
  have hξ : 1-ε*ξ≠0 := by linarith
  constructor <;> field_simp [hq0,hε0,ht0,hv0,hm,hp,hξ] <;> ring

theorem gamma_sign (ε ξ : ℝ) (he : 0<ε) (hL : -1<ξ) (hR : ε*ξ<1) (hneq : ξ≠1) :
    0<projGamma ε ξ*(ξ-1) := by
  unfold projGamma
  have hn : 0<ε^2*(ξ+1)*(ξ-1)^2 :=
    mul_pos (mul_pos (sq_pos_of_pos he) (by linarith)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hneq))
  have hd : 0<2*(1-ε*ξ) := by linarith
  have hh : ε^2*(ξ^2-1)/(2*(1-ε*ξ))*(ξ-1) = (ε^2*(ξ+1)*(ξ-1)^2)/(2*(1-ε*ξ)) := by ring
  rw [hh]
  exact div_pos hn hd

theorem rotation_factor_pos (θ lam ξ : ℝ) (hθ : 0<θ) (hlam : 0<θ*lam)
    (hlam1 : θ*lam<1) (hξ : -1<ξ) :
    0<1-θ*lam+(ξ+1)/2*lam := by
  have hlamp : 0<lam := (mul_pos_iff.mp hlam).resolve_right (by intro h; linarith [h.1]) |>.2
  have h := mul_pos (show 0<(ξ+1)/2 by linarith) hlamp
  linarith

theorem strict_rotation_sign (ε θ lam ξ c : ℝ)
    (he : 0<ε) (hθ : 0<θ) (hlam : 0<θ*lam) (hlam1 : θ*lam<1)
    (hL : -1<ξ) (hR : ε*ξ<1) (hneq : ξ≠1) (hc : 0<c) :
    -ε*c*projGamma ε ξ*(ξ-1)*(1-θ*lam+(ξ+1)/2*lam)<0 := by
  have h1 := gamma_sign ε ξ he hL hR hneq
  have h2 := rotation_factor_pos θ lam ξ hθ hlam hlam1 hL
  calc
    _ = -(ε*c*(projGamma ε ξ*(ξ-1))*(1-θ*lam+(ξ+1)/2*lam)) := by ring
    _ < 0 := neg_lt_zero.mpr (mul_pos (mul_pos (mul_pos he hc) h1) h2)

#print axioms projective_vector_reduction
#print axioms gamma_sign
#print axioms strict_rotation_sign
end
end SevenHomoclinic
