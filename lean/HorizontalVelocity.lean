import CenteredCycle
open Set Filter
namespace SevenHomoclinic
noncomputable section

def cycleP {a b A : ℝ} (p : PositivePeriodic a b A) (t : ℝ) :=
  projTheta a b A*projC a b*(Real.exp (cycleLogY p t)-1)-
    lienardF (projEps a b) (projTheta a b A) (cycleXi p t)

theorem cycle_P_deriv (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) (t : ℝ) :
    HasDerivAt (cycleP p)
      (projTheta a b A*projC a b*Real.exp (cycleLogY p t)*
        (cycleSpeed p t*(-projGamma (projEps a b) (cycleXi p t)))-
        lienardDamping (projEps a b) (projTheta a b A) (cycleXi p t)*
        (cycleSpeed p t*cycleP p t)) t := by
  have h := cycle_projective_derivatives a b A ha hb hA p hn t
  dsimp only at h
  have hX : HasDerivAt (cycleXi p) (cycleSpeed p t*cycleP p t) t := h.2.1
  have hY := h.2.2
  have hφ := (((Real.hasDerivAt_exp (cycleLogY p t)).comp t hY).sub_const 1).const_mul
    (projTheta a b A*projC a b)
  have hF := (lienardF_deriv (projEps a b) (projTheta a b A) (cycleXi p t)).comp t hX
  convert hφ.sub hF using 1
  ring

theorem cycle_P_at_vertical_turn (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (t : ℝ) (h0 : heightGap (cycleTurnVec p t)=0) :
    ((cycleLogY p t<0)→cycleP p t<0) ∧ ((0<cycleLogY p t)→0<cycleP p t) := by
  have hξ : cycleXi p t=1 := by rw [cycle_turn_gap] at h0; linarith
  have hF : lienardF (projEps a b) (projTheta a b A) 1=0 := by unfold lienardF; ring
  obtain ⟨_,_,_,_,hC,_,_,_⟩ := proj_parameters a b ha hb
  have hθ : 0<projTheta a b A := one_div_pos.mpr (mul_pos hA (sub_pos.mpr hb))
  unfold cycleP
  rw [hξ,hF,sub_zero]
  constructor
  · intro h
    have he := Real.exp_lt_exp.mpr h
    rw [Real.exp_zero] at he
    exact mul_neg_of_pos_of_neg (mul_pos hθ hC) (sub_neg.mpr he)
  · intro h
    have he := Real.exp_lt_exp.mpr h
    rw [Real.exp_zero] at he
    exact mul_pos (mul_pos hθ hC) (sub_pos.mpr he)

theorem cycle_P_zero_cross (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) (t : ℝ)
    (hP : cycleP p t=0) :
    (cycleXi p t<1→0<deriv (cycleP p) t) ∧ (1<cycleXi p t→deriv (cycleP p) t<0) := by
  rw [(cycle_P_deriv a b A ha hb hA p hn t).deriv,hP,mul_zero,mul_zero,sub_zero]
  obtain ⟨_,he,_,_,hC,_,_,_⟩ := proj_parameters a b ha hb
  have hθ : 0<projTheta a b A := one_div_pos.mpr (mul_pos hA (sub_pos.mpr hb))
  have hw := (cycle_projective_derivatives a b A ha hb hA p hn t).1
  have hstrip := proj_path_strip a b (p.X t) (p.Y t) ha hb (p.positiveX t) (p.positiveY t)
    (periodic_strict_saddle_strip a b A ha hb hA p hn t)
  change -1<cycleXi p t ∧ projEps a b*cycleXi p t<1 at hstrip
  have hcoeff : 0<projTheta a b A*projC a b*Real.exp (cycleLogY p t) := by positivity
  constructor
  · intro h
    have hg := gamma_sign (projEps a b) (cycleXi p t) he hstrip.1 hstrip.2 (ne_of_lt h)
    have hg' : projGamma (projEps a b) (cycleXi p t)<0 := by
      rcases mul_pos_iff.mp hg with h|h
      · linarith [h.2]
      · exact h.1
    exact mul_pos hcoeff (mul_pos hw (neg_pos.mpr hg'))
  · intro h
    have hg := gamma_sign (projEps a b) (cycleXi p t) he hstrip.1 hstrip.2 (ne_of_gt h)
    have hg' : 0<projGamma (projEps a b) (cycleXi p t) := by
      rcases mul_pos_iff.mp hg with h|h
      · exact h.1
      · linarith [h.2]
    exact mul_neg_of_pos_of_neg hcoeff (mul_neg_of_pos_of_neg hw (neg_neg_of_pos hg'))

theorem unique_upcross_interval (F : ℝ→ℝ) (L R : ℝ) (hLR : L<R)
    (hcont : Continuous F) (hd : ∀ t,DifferentiableAt ℝ F t)
    (hpos : ∀ t∈Ioo L R,F t=0→0<deriv F t)
    (hL : F L<0) (hR : 0<F R) :
    ∃ t∈Ioo L R,F t=0 ∧
      (∀ s∈Ico L t,F s<0) ∧ (∀ s∈Ioc t R,0<F s) := by
  obtain ⟨t,ht,hzero⟩ := intermediate_value_Icc hLR.le hcont.continuousOn ⟨hL.le,hR.le⟩
  have ht1 : L<t := lt_of_le_of_ne ht.1 (by intro he; rw [←he] at hzero; linarith)
  have ht2 : t<R := lt_of_le_of_ne ht.2 (by intro he; rw [he] at hzero; linarith)
  have htmem : t∈Ioo L R := ⟨ht1,ht2⟩
  have unique (x y : ℝ) (hx : x∈Ioo L R) (hy : y∈Ioo L R) (hx0 : F x=0) (hy0 : F y=0) (hxy : x<y) : False := by
    obtain ⟨z,hz,hz0,hno⟩ := first_later_turn F hcont x _ (hd x).hasDerivAt hx0
      (ne_of_gt (hpos x hx hx0)) ⟨y,hxy,hy0⟩
    have hzy : z≤y := by
      by_contra! h
      exact hno y ⟨hxy,h⟩ hy0
    have hzmem : z∈Ioo L R := ⟨hx.1.trans hz,hzy.trans_lt hy.2⟩
    have hzd := hpos z hzmem hz0
    have hh := (consecutive_turn_sign F hcont x z _ _ hz
        (hd x).hasDerivAt (hd z).hasDerivAt hx0 hz0 (ne_of_gt (hpos x hx hx0)) (ne_of_gt hzd) hno).1 (hpos x hx hx0)
    linarith [hh.1]
  refine ⟨t,htmem,hzero,?_,?_⟩
  · intro s hs
    by_contra! h
    obtain ⟨r,hr,hr0⟩ := intermediate_value_Icc hs.1 hcont.continuousOn ⟨hL.le,h⟩
    have hr1 : L<r := lt_of_le_of_ne hr.1 (by intro he; rw [←he] at hr0; linarith)
    exact unique r t ⟨hr1,hr.2.trans_lt (hs.2.trans ht2)⟩ htmem hr0 hzero (hr.2.trans_lt hs.2)
  · intro s hs
    by_contra! h
    obtain ⟨r,hr,hr0⟩ := intermediate_value_Icc hs.2 hcont.continuousOn ⟨h,hR.le⟩
    have hr2 : r<R := lt_of_le_of_ne hr.2 (by intro he; rw [he] at hr0; linarith)
    exact unique t r htmem ⟨(ht1.trans hs.1).trans_le hr.1,hr2⟩ hzero hr0 (hs.1.trans_le hr.1)

#print axioms cycle_P_deriv
#print axioms cycle_P_zero_cross
#print axioms unique_upcross_interval
end
end SevenHomoclinic
