import LienardCriterion
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem ratio_strict_left (ε θ : ℝ) (he : 0<ε) (he1 : ε<1) (ht : 0<θ) (ht1 : θ<1) :
    StrictMonoOn (lienardRatio ε θ) (Ioo (-1:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro x hx
    exact (lienardRatio_deriv ε θ x he hx.1 (ne_of_lt hx.2)).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : x∈ Ioo (-1:ℝ) 1 := interior_subset hx
    exact lienardRatio_deriv_positive ε θ x he he1 ht ht1 hx'.1 (ne_of_lt hx'.2)

theorem ratio_strict_right (ε θ : ℝ) (he : 0<ε) (he1 : ε<1) (ht : 0<θ) (ht1 : θ<1) :
    StrictMonoOn (lienardRatio ε θ) (Ioi (1:ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro x hx
    exact (lienardRatio_deriv ε θ x he (by linarith [show 1<x from hx]) (ne_of_gt hx)).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : 1<x := interior_subset hx
    exact lienardRatio_deriv_positive ε θ x he he1 ht ht1 (by linarith) (ne_of_gt hx')

def shiftedDamping (ε θ L x : ℝ) := lienardDamping ε θ x-lienardRatio ε θ L*projGamma ε x

theorem shifted_damping_identity (ε θ L x : ℝ) (he : 0<ε) (hL : -1<x) (hR : ε*x<1) (hne : x≠1) :
    shiftedDamping ε θ L x=(lienardRatio ε θ x-lienardRatio ε θ L)*projGamma ε x := by
  have hg : projGamma ε x≠0 := by
    intro h
    have hh := gamma_sign ε x he hL hR hne
    rw [h,zero_mul] at hh
    exact (lt_irrefl 0) hh
  have hf := (div_eq_iff hg).mp (lienardRatio_eq ε θ x he hL hR hne)
  unfold shiftedDamping
  rw [hf]
  ring

theorem shifted_left_negative (ε θ L x : ℝ) (he : 0<ε) (he1 : ε<1) (ht : 0<θ) (ht1 : θ<1)
    (hL : -1<L) (hLx : L<x) (hx : x<1) :
    shiftedDamping ε θ L x<0 := by
  have hR : ε*x<1 := (mul_lt_mul_of_pos_left hx he).trans_le (by simpa using le_of_lt he1)
  have hs := ratio_strict_left ε θ he he1 ht ht1 ⟨hL,hLx.trans hx⟩ ⟨hL.trans hLx,hx⟩ hLx
  have hg := gamma_sign ε x he (hL.trans hLx) hR (ne_of_lt hx)
  have hng : projGamma ε x<0 := by
    rcases mul_pos_iff.mp hg with h|h
    · linarith [h.2]
    · exact h.1
  rw [shifted_damping_identity ε θ L x he (hL.trans hLx) hR (ne_of_lt hx)]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hs) hng

theorem shifted_left_positive (ε θ L x : ℝ) (he : 0<ε) (he1 : ε<1) (ht : 0<θ) (ht1 : θ<1)
    (hx : -1<x) (hxL : x<L) (hL : L<1) :
    0<shiftedDamping ε θ L x := by
  have hx1 := hxL.trans hL
  have hR : ε*x<1 := (mul_lt_mul_of_pos_left hx1 he).trans_le (by simpa using le_of_lt he1)
  have hs := ratio_strict_left ε θ he he1 ht ht1 ⟨hx,hx1⟩ ⟨hx.trans hxL,hL⟩ hxL
  have hg := gamma_sign ε x he hx hR (ne_of_lt hx1)
  have hng : projGamma ε x<0 := by
    rcases mul_pos_iff.mp hg with h|h
    · linarith [h.2]
    · exact h.1
  rw [shifted_damping_identity ε θ L x he hx hR (ne_of_lt hx1)]
  exact mul_pos_of_neg_of_neg (sub_neg.mpr hs) hng

theorem shifted_right_sign (ε θ L R x : ℝ) (he : 0<ε) (he1 : ε<1) (ht : 0<θ) (ht1 : θ<1)
    (hR : 1<R) (hx : 1<x) (hxR : ε*x<1)
    (hroot : lienardRatio ε θ R=lienardRatio ε θ L) :
    (x<R→shiftedDamping ε θ L x<0) ∧ (R<x→0<shiftedDamping ε θ L x) := by
  have hg := gamma_sign ε x he (by linarith) hxR (ne_of_gt hx)
  have hpg : 0<projGamma ε x := by
    rcases mul_pos_iff.mp hg with h|h
    · exact h.1
    · linarith [h.2]
  rw [shifted_damping_identity ε θ L x he (by linarith) hxR (ne_of_gt hx),←hroot]
  constructor
  · intro h
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (ratio_strict_right ε θ he he1 ht ht1 hx hR h)) hpg
  · intro h
    exact mul_pos (sub_pos.mpr (ratio_strict_right ε θ he he1 ht ht1 hR hx h)) hpg

#print axioms ratio_strict_left
#print axioms ratio_strict_right
#print axioms shifted_left_negative
#print axioms shifted_left_positive
#print axioms shifted_right_sign
end
end SevenHomoclinic
