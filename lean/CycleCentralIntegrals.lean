import CycleCuts
open Set Filter MeasureTheory
namespace SevenHomoclinic
noncomputable section

def shiftedF {a b A : ℝ} (p : PositivePeriodic a b A) (L t : ℝ) :=
  shiftedDamping (projEps a b) (projTheta a b A) L (cycleXi p t)
def shiftedWeighted {a b A : ℝ} (p : PositivePeriodic a b A) (L t : ℝ) :=
  cycleSpeed p t*shiftedF p L t

theorem cycle_P_cont (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) : Continuous (cycleP p) :=
  continuous_iff_continuousAt.mpr (fun t=>(cycle_P_deriv a b A ha hb hA p hn t).continuousAt)

theorem cycle_speed_cont {a b A : ℝ} (p : PositivePeriodic a b A) : Continuous (cycleSpeed p) := by
  have hy : Continuous p.Y := continuous_iff_continuousAt.mpr (fun t=>(p.dY t).continuousAt)
  unfold cycleSpeed projSpeed
  exact (continuous_const.mul hy).div_const _

theorem shiftedF_differentiable {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A) (L t : ℝ) :
    DifferentiableAt ℝ (shiftedF B.p L) t := by
  have ht := proj_path_strip a b (B.p.X t) (B.p.Y t) ha hb (B.p.positiveX t) (B.p.positiveY t)
    (periodic_strict_saddle_strip a b A ha hb hA B.p B.nonconstant t)
  exact (shifted_damping_deriv (projEps a b) (projTheta a b A) L (cycleXi B.p t) ht.2).comp t
    (cycle_projective_derivatives a b A ha hb hA B.p B.nonconstant t).2.1.differentiableAt

theorem shiftedF_deriv_zero_of_P_zero {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b)
    (hA : 0<A) (L t : ℝ) (hP : cycleP B.p t=0) :
    HasDerivAt (shiftedF B.p L) 0 t := by
  have ht := proj_path_strip a b (B.p.X t) (B.p.Y t) ha hb (B.p.positiveX t) (B.p.positiveY t)
    (periodic_strict_saddle_strip a b A ha hb hA B.p B.nonconstant t)
  have hx : HasDerivAt (cycleXi B.p) (cycleSpeed B.p t*cycleP B.p t) t :=
    (cycle_projective_derivatives a b A ha hb hA B.p B.nonconstant t).2.1
  rw [hP,mul_zero] at hx
  have h := (shifted_damping_deriv (projEps a b) (projTheta a b A) L (cycleXi B.p t) ht.2).hasDerivAt.comp t hx
  simpa [shiftedF,Function.comp_def] using h

theorem cycle_P_deriv_ne_of_zero {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b)
    (hA : 0<A) (t : ℝ) (hP : cycleP B.p t=0) :
    deriv (cycleP B.p) t≠0 := by
  have hxi : cycleXi B.p t≠1 := by
    intro h
    have hg : heightGap (cycleTurnVec B.p t)=0 := by rw [cycle_turn_gap,h,sub_self]
    rcases cycle_turn_sign a b A ha hb hA B.p B.nonconstant t hg with hh|hh
    · have hp := (cycle_P_at_vertical_turn a b A ha hb hA B.p t hg).1 hh.1
      linarith
    · have hp := (cycle_P_at_vertical_turn a b A ha hb hA B.p t hg).2 hh.1
      linarith
  rcases lt_or_gt_of_ne hxi with h|h
  · exact ne_of_gt ((cycle_P_zero_cross a b A ha hb hA B.p B.nonconstant t hP).1 h)
  · exact ne_of_lt ((cycle_P_zero_cross a b A ha hb hA B.p B.nonconstant t hP).2 h)

theorem shifted_ratio_contAt {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b)
    (hA : 0<A) (L t : ℝ) (hzero : cycleP B.p t=0→shiftedF B.p L t=0) :
    ContinuousAt (fun t=>shiftedF B.p L t/cycleP B.p t) t := by
  by_cases hP : cycleP B.p t=0
  · exact ratio_contAt_of_simple_zero _ _ t _ (hzero hP) hP
      (shiftedF_deriv_zero_of_P_zero B ha hb hA L t hP)
      (cycle_P_deriv a b A ha hb hA B.p B.nonconstant t).differentiableAt.hasDerivAt
      (cycle_P_deriv_ne_of_zero B ha hb hA t hP)
  · exact (shiftedF_differentiable B ha hb hA L t).continuousAt.div
      (cycle_P_cont a b A ha hb hA B.p B.nonconstant).continuousAt hP

theorem cut_upper_P_positive {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (L R : ℝ) (C : CycleCuts B ha hb hA L R) (t : ℝ) (ht : t∈Ioc C.uL C.uR) :
    0<cycleP B.p t := by
  rcases le_total t B.mid with h|h
  · exact B.leftPos t ⟨C.a0.trans_lt ht.1,h⟩
  · exact B.rightPos t ⟨h,ht.2.trans_lt C.a2⟩

theorem cut_lower_P_negative {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (L R : ℝ) (C : CycleCuts B ha hb hA L R) (t : ℝ) (ht : t∈Ico C.dR C.dL) :
    cycleP B.p t<0 := by
  rcases le_total t B.T with h|h
  · exact B.rightNeg t ⟨C.a3.trans_le ht.1,h⟩
  · have he := cycle_P_period_of_period B.p B.T B.periodic (t-B.T)
    rw [sub_add_cancel] at he
    rw [he]
    exact B.leftNeg _ ⟨by linarith,by linarith [ht.2,C.a5]⟩

def upperSpeed {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A) (x : ℝ) :=
  cycleP B.p ((B.upperGraph ha hb hA).atTime x)
def lowerSpeed {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A) (x : ℝ) :=
  -cycleP B.p (-((B.lowerGraph ha hb hA).atTime x))

theorem cut_upper_integral {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (L R : ℝ) (C : CycleCuts B ha hb hA L R)
    (hL : cycleXi B.p B.leftTurn≤L) (hLR : L<R) (hR : R<cycleXi B.p B.rightTurn)
    (hF0 : shiftedDamping (projEps a b) (projTheta a b A) L L=0) :
    (∫ t in C.uL..C.uR,shiftedWeighted B.p L t)=
      ∫ x in L..R,shiftedDamping (projEps a b) (projTheta a b A) L x/upperSpeed B ha hb hA x := by
  let G := B.upperGraph ha hb hA
  have hl : L∈Icc G.low G.high := ⟨hL,(hLR.trans hR).le⟩
  have hr : R∈Icc G.low G.high := ⟨hL.trans hLR.le,hR.le⟩
  have hzero (t : ℝ) (ht : t∈Icc C.uL C.uR) (hP : cycleP B.p t=0) : shiftedF B.p L t=0 := by
    have he : t=C.uL := by
      by_contra! h
      have hh := cut_upper_P_positive B ha hb hA L R C t ⟨lt_of_le_of_ne ht.1 h.symm,ht.2⟩
      linarith
    unfold shiftedF
    rw [he,C.x_uL,hF0]
  have hQ : ContinuousOn (fun t=>shiftedF B.p L t/cycleP B.p t) (Icc C.uL C.uR) := by
    intro t ht
    exact (shifted_ratio_contAt B ha hb hA L t (hzero t ht)).continuousWithinAt
  have hx (t : ℝ) : HasDerivAt (cycleXi B.p) (cycleSpeed B.p t*cycleP B.p t) t :=
    (cycle_projective_derivatives a b A ha hb hA B.p B.nonconstant t).2.1
  have hc := (cycle_speed_cont B.p).mul (cycle_P_cont a b A ha hb hA B.p B.nonconstant)
  have he := graph_substitution G L R hl hr hLR.le (cycleSpeed B.p) (cycleP B.p) (shiftedF B.p L) hx hc
      (by rwa [←C.uL_eq,←C.uR_eq]) (by rwa [←C.uL_eq,←C.uR_eq])
  rw [←C.uL_eq,←C.uR_eq] at he
  rw [show (fun t=>cycleSpeed B.p t*shiftedF B.p L t)=shiftedWeighted B.p L from rfl] at he
  rw [he]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hLR.le]
  intro x hx
  have hx' : x∈Icc G.low G.high := Icc_subset_Icc hl.1 hr.2 hx
  unfold shiftedF upperSpeed
  change shiftedDamping (projEps a b) (projTheta a b A) L (cycleXi B.p (G.atTime x))/cycleP B.p (G.atTime x)=shiftedDamping (projEps a b) (projTheta a b A) L x/cycleP B.p (G.atTime x)
  rw [G.time_value x hx']

theorem cut_lower_integral {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (L R : ℝ) (C : CycleCuts B ha hb hA L R)
    (hL : cycleXi B.p B.leftTurn≤L) (hLR : L<R) (hR : R<cycleXi B.p B.rightTurn)
    (hF0 : shiftedDamping (projEps a b) (projTheta a b A) L L=0) :
    (∫ t in C.dR..C.dL,shiftedWeighted B.p L t)=
      ∫ x in L..R,shiftedDamping (projEps a b) (projTheta a b A) L x/lowerSpeed B ha hb hA x := by
  let G := B.lowerGraph ha hb hA
  obtain ⟨_,_,hGlo,hGhi⟩ := cycle_hgraph_ranges B ha hb hA
  have hl : L∈Icc G.low G.high := by rw [hGlo,hGhi]; exact ⟨hL,(hLR.trans hR).le⟩
  have hr : R∈Icc G.low G.high := by rw [hGlo,hGhi]; exact ⟨hL.trans hLR.le,hR.le⟩
  let w := fun t=>cycleSpeed B.p (-t)
  let P := fun t=>-cycleP B.p (-t)
  let F := fun t=>shiftedF B.p L (-t)
  have hzero (t : ℝ) (ht : t∈Icc (G.atTime L) (G.atTime R)) (hP : P t=0) : F t=0 := by
    have hu : -t∈Icc C.dR C.dL := by rw [C.dR_eq,C.dL_eq]; exact ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩
    have he : -t=C.dL := by
      by_contra! h
      have hh := cut_lower_P_negative B ha hb hA L R C (-t) ⟨hu.1,lt_of_le_of_ne hu.2 h⟩
      unfold P at hP
      linarith
    unfold F shiftedF
    rw [he,C.x_dL,hF0]
  have hQ : ContinuousOn (fun t=>F t/P t) (Icc (G.atTime L) (G.atTime R)) := by
    intro t ht
    have hh := shifted_ratio_contAt B ha hb hA L (-t) (fun he=>hzero t ht (by unfold P; rw [he,neg_zero]))
    have hneg : ContinuousAt (fun r : ℝ=>-r) t := continuous_neg.continuousAt
    have hcomp : ContinuousAt (fun r=>-(shiftedF B.p L (-r)/cycleP B.p (-r))) t := hh.neg.comp hneg
    apply ContinuousAt.continuousWithinAt
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [] with r
    unfold F P
    rw [div_neg]
  have hx (t : ℝ) : HasDerivAt (fun t=>cycleXi B.p (-t)) (w t*P t) t := by
    have hh : HasDerivAt (cycleXi B.p) (cycleSpeed B.p (-t)*cycleP B.p (-t)) (-t) :=
      (cycle_projective_derivatives a b A ha hb hA B.p B.nonconstant (-t)).2.1
    have ht : HasDerivAt (fun t : ℝ=>-t) (-1) t := (hasDerivAt_id t).neg
    convert hh.comp t ht using 1
    unfold w P
    ring
  have hc : Continuous (fun t=>w t*P t) :=
    ((cycle_speed_cont B.p).comp continuous_neg).mul ((cycle_P_cont a b A ha hb hA B.p B.nonconstant).comp continuous_neg).neg
  have he := graph_substitution G L R hl hr hLR.le w P F hx hc hQ hzero
  have he' : (fun t=>w t*F t) = (fun t=>shiftedWeighted B.p L (-t)) := rfl
  rw [he',intervalIntegral.integral_comp_neg,←C.dR_eq,←C.dL_eq] at he
  rw [he]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hLR.le]
  intro x hx
  have hx' : x∈Icc G.low G.high := Icc_subset_Icc hl.1 hr.2 hx
  unfold F P shiftedF lowerSpeed
  change shiftedDamping (projEps a b) (projTheta a b A) L (cycleXi B.p (-(G.atTime x)))/(-cycleP B.p (-(G.atTime x)))=shiftedDamping (projEps a b) (projTheta a b A) L x/(-cycleP B.p (-(G.atTime x)))
  have hh := G.time_value x hx'
  change cycleXi B.p (-(G.atTime x))=x at hh
  rw [hh]

#print axioms cut_upper_integral
#print axioms cut_lower_integral
end
end SevenHomoclinic
