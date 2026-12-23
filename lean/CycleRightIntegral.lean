import CycleCentralIntegrals
open Set Filter MeasureTheory
namespace SevenHomoclinic
noncomputable section

def rightKernel {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A) (L y : ℝ) :=
  lienardRatio (projEps a b) (projTheta a b A) ((B.rightGraph ha hb hA).graph y)-
    lienardRatio (projEps a b) (projTheta a b A) L

theorem right_cut_range {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (L R : ℝ) (C : CycleCuts B ha hb hA L R) :
    let G := B.rightGraph ha hb hA
    let l := cycleLogY B.p C.dR
    let r := cycleLogY B.p C.uR
    l∈Icc G.low G.high ∧ r∈Icc G.low G.high ∧ l<r ∧
      G.atTime l=-C.dR ∧ G.atTime r=-C.uR := by
  intro G l r
  have hl : -C.dR∈Icc G.s G.t := by
    change -C.dR∈Icc (-B.T) (-B.mid)
    exact ⟨neg_le_neg C.middleEnd.le,neg_le_neg (C.middleStart.trans (C.a2.trans C.a3)).le⟩
  have hr : -C.uR∈Icc G.s G.t := by
    change -C.uR∈Icc (-B.T) (-B.mid)
    exact ⟨neg_le_neg ((C.a2.trans C.a3).trans C.middleEnd).le,neg_le_neg C.middleStart.le⟩
  have hlr : -C.dR< -C.uR := neg_lt_neg (C.a2.trans C.a3)
  have hl' : l∈Icc G.low G.high := by
    have hh := And.intro
      (G.mono.monotoneOn ⟨le_rfl,G.st.le⟩ hl hl.1)
      (G.mono.monotoneOn hl ⟨G.st.le,le_rfl⟩ hl.2)
    change _ ≤ cycleLogY B.p (-(-C.dR)) ∧ cycleLogY B.p (-(-C.dR)) ≤ _ at hh
    simpa [l] using hh
  have hr' : r∈Icc G.low G.high := by
    have hh := And.intro
      (G.mono.monotoneOn ⟨le_rfl,G.st.le⟩ hr hr.1)
      (G.mono.monotoneOn hr ⟨G.st.le,le_rfl⟩ hr.2)
    change _ ≤ cycleLogY B.p (-(-C.uR)) ∧ cycleLogY B.p (-(-C.uR)) ≤ _ at hh
    simpa [r] using hh
  have hlt : l<r := by
    have hh := G.mono hl hr hlr
    change cycleLogY B.p (-(-C.dR))<cycleLogY B.p (-(-C.uR)) at hh
    simpa [l,r] using hh
  have hli := G.time_inverse _ hl
  have hri := G.time_inverse _ hr
  change G.atTime (cycleLogY B.p (-(-C.dR)))=-C.dR at hli
  change G.atTime (cycleLogY B.p (-(-C.uR)))=-C.uR at hri
  exact ⟨hl',hr',hlt,by simpa [l] using hli,by simpa [r] using hri⟩

theorem right_cut_graph_x {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (L R : ℝ) (C : CycleCuts B ha hb hA L R) (z : ℝ)
    (hz : z∈Icc (cycleLogY B.p C.dR) (cycleLogY B.p C.uR)) :
    R≤(B.rightGraph ha hb hA).graph z := by
  let G := B.rightGraph ha hb hA
  obtain ⟨hl,hr,hlr,hl0,hr0⟩ := right_cut_range B ha hb hA L R C
  have hzm : z∈Icc G.low G.high := Icc_subset_Icc hl.1 hr.2 hz
  have hm := (graph_time_strict_mono G).monotoneOn
  have h1 := hm hl hzm hz.1
  have h2 := hm hzm hr hz.2
  rw [hl0] at h1
  rw [hr0] at h2
  have hh := cycle_cut_right_x B ha hb hA L R C (-(G.atTime z)) ⟨by linarith,by linarith⟩
  exact hh

theorem cut_right_integral {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (L R : ℝ) (C : CycleCuts B ha hb hA L R) (hR : 1<R) :
    (∫ t in C.uR..C.dR,shiftedWeighted B.p L t)=
      ∫ y in cycleLogY B.p C.dR..cycleLogY B.p C.uR,rightKernel B ha hb hA L y := by
  let G := B.rightGraph ha hb hA
  let l := cycleLogY B.p C.dR
  let r := cycleLogY B.p C.uR
  obtain ⟨hl,hr,hlr,hl0,hr0⟩ := right_cut_range B ha hb hA L R C
  let w := fun t=>cycleSpeed B.p (-t)
  let P := fun t=>projGamma (projEps a b) (cycleXi B.p (-t))
  let F := fun t=>shiftedF B.p L (-t)
  obtain ⟨_,he,_,_,_,_,_,_⟩ := proj_parameters a b ha hb
  have hstrip (t : ℝ) : -1<cycleXi B.p t ∧ projEps a b*cycleXi B.p t<1 :=
    proj_path_strip a b _ _ ha hb (B.p.positiveX t) (B.p.positiveY t)
      (periodic_strict_saddle_strip a b A ha hb hA B.p B.nonconstant t)
  have hPpos (t : ℝ) (ht : t∈Icc (G.atTime l) (G.atTime r)) : 0<P t := by
    rw [hl0,hr0] at ht
    have hu : -t∈Icc C.uR C.dR := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hxi : 1<cycleXi B.p (-t) := hR.trans_le (cycle_cut_right_x B ha hb hA L R C _ hu)
    have hh := gamma_sign _ _ he (hstrip (-t)).1 (hstrip (-t)).2 (ne_of_gt hxi)
    rcases mul_pos_iff.mp hh with hh|hh
    · exact hh.1
    · linarith [hh.2]
  have hPc : Continuous P := by
    have hxi := cycle_xi_cont a b A ha hb hA B.p B.nonconstant
    have hec : Continuous (fun t=>projEps a b*cycleXi B.p t) := continuous_const.mul hxi
    have hn : Continuous (fun t=>projEps a b^2*((cycleXi B.p t)^2-1)) := continuous_const.mul ((hxi.pow 2).sub continuous_const)
    have hd : Continuous (fun t=>2*(1-projEps a b*cycleXi B.p t)) := continuous_const.mul (continuous_const.sub hec)
    have hh := hn.div hd (fun t=>by linarith [(hstrip t).2])
    exact hh.comp continuous_neg
  have hFc : Continuous F := (continuous_iff_continuousAt.mpr (fun t=>(shiftedF_differentiable B ha hb hA L t).continuousAt)).comp continuous_neg
  have hQ : ContinuousOn (fun t=>F t/P t) (Icc (G.atTime l) (G.atTime r)) :=
    hFc.continuousOn.div hPc.continuousOn (fun t ht=>ne_of_gt (hPpos t ht))
  have hx (t : ℝ) : HasDerivAt (fun t=>cycleLogY B.p (-t)) (w t*P t) t := by
    have hh := (cycle_projective_derivatives a b A ha hb hA B.p B.nonconstant (-t)).2.2
    have ht : HasDerivAt (fun t : ℝ=>-t) (-1) t := (hasDerivAt_id t).neg
    convert hh.comp t ht using 1
    unfold w P
    ring
  have hc : Continuous (fun t=>w t*P t) := ((cycle_speed_cont B.p).comp continuous_neg).mul hPc
  have hh := graph_substitution G l r hl hr hlr.le w P F hx hc hQ
    (fun t ht he=>False.elim ((ne_of_gt (hPpos t ht)) he))
  rw [hl0,hr0] at hh
  change (∫ t in -C.dR..-C.uR,shiftedWeighted B.p L (-t))=_ at hh
  rw [intervalIntegral.integral_comp_neg,neg_neg,neg_neg] at hh
  rw [hh]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hlr.le]
  intro z hz
  have hzm : z∈Icc G.low G.high := Icc_subset_Icc hl.1 hr.2 hz
  have hx : 1<cycleXi B.p (-(G.atTime z)) := hR.trans_le (right_cut_graph_x B ha hb hA L R C z hz)
  have hg := gamma_sign _ _ he (hstrip (-(G.atTime z))).1 (hstrip (-(G.atTime z))).2 (ne_of_gt hx)
  have hg0 : projGamma (projEps a b) (cycleXi B.p (-(G.atTime z)))≠0 := by
    intro h
    rw [h,zero_mul] at hg
    linarith
  unfold F P shiftedF rightKernel
  change shiftedDamping (projEps a b) (projTheta a b A) L (cycleXi B.p (-(G.atTime z)))/
    projGamma (projEps a b) (cycleXi B.p (-(G.atTime z))) =
      lienardRatio (projEps a b) (projTheta a b A) (cycleXi B.p (-(G.atTime z)))-
      lienardRatio (projEps a b) (projTheta a b A) L
  rw [shifted_damping_identity _ _ _ _ he (hstrip _).1 (hstrip _).2 (ne_of_gt hx)]
  exact mul_div_cancel_right₀ _ hg0

theorem right_kernel_cont {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (L R : ℝ) (C : CycleCuts B ha hb hA L R) (hR : 1<R) :
    ContinuousOn (rightKernel B ha hb hA L) (Icc (cycleLogY B.p C.dR) (cycleLogY B.p C.uR)) := by
  let G := B.rightGraph ha hb hA
  obtain ⟨_,he,_,_,_,_,_,_⟩ := proj_parameters a b ha hb
  intro z hz
  have hx : 1<G.graph z := hR.trans_le (right_cut_graph_x B ha hb hA L R C z hz)
  have hh := (lienardRatio_deriv (projEps a b) (projTheta a b A) (G.graph z) he (by linarith) (ne_of_gt hx)).continuousAt
  exact ((hh.comp (f:=G.graph) G.graph_cont.continuousAt).sub continuousAt_const).continuousWithinAt

#print axioms right_cut_range
#print axioms cut_right_integral
#print axioms right_kernel_cont
end
end SevenHomoclinic
