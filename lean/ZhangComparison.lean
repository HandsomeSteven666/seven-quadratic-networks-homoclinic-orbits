import CentralComparison
open Set Filter MeasureTheory
namespace SevenHomoclinic
noncomputable section

theorem shiftedWeighted_cont {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A) (L : ℝ) :
    Continuous (shiftedWeighted B.p L) := shifted_cycle_cont B ha hb hA L

theorem shiftedWeighted_period {a b A : ℝ} (B : CycleArches a b A) (L : ℝ) :
    Function.Periodic (shiftedWeighted B.p L) B.T := by
  intro t
  have hx := congrArg Prod.fst (B.periodic t)
  have hy := congrArg Prod.snd (B.periodic t)
  change B.p.X (t+B.T)=B.p.X t at hx
  change B.p.Y (t+B.T)=B.p.Y t at hy
  unfold shiftedWeighted shiftedF cycleSpeed cycleXi
  rw [hx,hy]

theorem cycle_cut_integral_decompose {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (L R : ℝ) (C : CycleCuts B ha hb hA L R) :
    (∫ t in (0:ℝ)..B.T,shiftedWeighted B.p L t)=
      (∫ t in B.leftTurn..C.uL,shiftedWeighted B.p L t)+
      (∫ t in C.uL..C.uR,shiftedWeighted B.p L t)+
      (∫ t in C.uR..C.dR,shiftedWeighted B.p L t)+
      (∫ t in C.dR..C.dL,shiftedWeighted B.p L t)+
      (∫ t in C.dL..B.leftTurn+B.T,shiftedWeighted B.p L t) := by
  have h := (shiftedWeighted_period B L).intervalIntegral_add_eq 0 B.leftTurn
  rw [zero_add] at h
  rw [h]
  have hc := shiftedWeighted_cont B ha hb hA L
  have hI (s t : ℝ) : IntervalIntegrable (shiftedWeighted B.p L) volume s t := hc.intervalIntegrable s t
  rw [←intervalIntegral.integral_add_adjacent_intervals (hI B.leftTurn C.dL) (hI C.dL (B.leftTurn+B.T))]
  rw [←intervalIntegral.integral_add_adjacent_intervals (hI B.leftTurn C.dR) (hI C.dR C.dL)]
  rw [←intervalIntegral.integral_add_adjacent_intervals (hI B.leftTurn C.uR) (hI C.uR C.dR)]
  rw [←intervalIntegral.integral_add_adjacent_intervals (hI B.leftTurn C.uL) (hI C.uL C.uR)]

theorem left_extra_nonnegative {a b A : ℝ} (B : CycleArches a b A)
    (ha : 1<a) (hb : a<b) (hAH : hopfValue a b<A) (L R : ℝ)
    (C : CycleCuts B ha hb ((one_div_pos.mpr (sub_pos.mpr hb)).trans hAH) L R)
    (hL : -1<L) (hL1 : L<1) :
    0≤(∫ t in B.leftTurn..C.uL,shiftedWeighted B.p L t) ∧
      0≤(∫ t in C.dL..B.leftTurn+B.T,shiftedWeighted B.p L t) := by
  have hA : 0<A := (one_div_pos.mpr (sub_pos.mpr hb)).trans hAH
  obtain ⟨_,he,he1,_,_,_,_,_⟩ := proj_parameters a b ha hb
  obtain ⟨hθ,hθ1⟩ := proj_Theta_bounds a b A ha hb hAH
  have hLe : projEps a b*L<1 := (mul_lt_mul_of_pos_left hL1 he).trans_le (by simpa using he1.le)
  have hF0 := shifted_damping_zero (projEps a b) (projTheta a b A) L he hL hLe (ne_of_lt hL1)
  have hpos (t : ℝ) (ht : cycleXi B.p t≤L) : 0≤shiftedWeighted B.p L t := by
    have hstrip := proj_path_strip a b _ _ ha hb (B.p.positiveX t) (B.p.positiveY t)
      (periodic_strict_saddle_strip a b A ha hb hA B.p B.nonconstant t)
    have hw := (cycle_projective_derivatives a b A ha hb hA B.p B.nonconstant t).1
    rcases lt_or_eq_of_le ht with h|h
    · exact mul_nonneg hw.le (shifted_left_positive _ _ L _ he he1 hθ hθ1 hstrip.1 h hL1).le
    · unfold shiftedWeighted shiftedF
      rw [h,hF0,mul_zero]
  constructor
  · exact intervalIntegral.integral_nonneg C.a0
      (fun t ht=>hpos t (cycle_cut_left_x B ha hb hA L R C t (Or.inl ht)))
  · exact intervalIntegral.integral_nonneg (by linarith [C.a5])
      (fun t ht=>hpos t (cycle_cut_left_x B ha hb hA L R C t (Or.inr (by simpa [add_comm B.leftTurn B.T] using ht))))

theorem inner_extra_zero {a b A : ℝ} (B : CycleArches a b A)
    (ha : 1<a) (hb : a<b) (hA : 0<A) (L R : ℝ)
    (C : CycleCuts B ha hb hA L R) (hL : L=cycleXi B.p B.leftTurn) :
    (∫ t in B.leftTurn..C.uL,shiftedWeighted B.p L t)=0 ∧
      (∫ t in C.dL..B.leftTurn+B.T,shiftedWeighted B.p L t)=0 := by
  let U := B.upperGraph ha hb hA
  let D := B.lowerGraph ha hb hA
  have h1 : C.uL=B.leftTurn := by
    rw [C.uL_eq,hL]
    exact U.time_inverse _ ⟨le_rfl,U.st.le⟩
  have hper := cycle_xi_period_of_period B.p B.T B.periodic B.leftTurn
  have h2 : C.dL=B.T+B.leftTurn := by
    rw [C.dL_eq,hL,←hper,add_comm B.leftTurn B.T]
    have hh := D.time_inverse D.s ⟨le_rfl,D.st.le⟩
    change D.atTime (cycleXi B.p (-(-(B.T+B.leftTurn))))=-(B.T+B.leftTurn) at hh
    rw [neg_neg] at hh
    rw [hh,neg_neg]
  rw [h1,h2,add_comm B.leftTurn B.T]
  simp

theorem right_piece_compare {a b A : ℝ} (B D : CycleArches a b A)
    (ha : 1<a) (hb : a<b) (hAH : hopfValue a b<A)
    (hdis : ∀ t s,cycleVec B.p t≠cycleVec D.p s) (hmin : cycleLogY B.p 0<cycleLogY D.p 0)
    (L R : ℝ) (C : CycleCuts B ha hb ((one_div_pos.mpr (sub_pos.mpr hb)).trans hAH) L R)
    (E : CycleCuts D ha hb ((one_div_pos.mpr (sub_pos.mpr hb)).trans hAH) L R)
    (hR : 1<R) (hDR : R∈Icc (cycleXi D.p D.leftTurn) (cycleXi D.p D.rightTurn))
    (hroot : lienardRatio (projEps a b) (projTheta a b A) R=lienardRatio (projEps a b) (projTheta a b A) L) :
    (∫ t in E.uR..E.dR,shiftedWeighted D.p L t)≤
      ∫ t in C.uR..C.dR,shiftedWeighted B.p L t := by
  let hA := (one_div_pos.mpr (sub_pos.mpr hb)).trans hAH
  obtain ⟨_,hord⟩ := nested_vgraphs B D ha hb hA hdis hmin
  obtain ⟨hU,hD⟩ := nested_hgraphs B D ha hb hA hdis hmin R hDR
  have hleft : cycleLogY B.p C.dR<cycleLogY D.p E.dR := by
    change (B.lowerGraph ha hb hA).graph R<(D.lowerGraph ha hb hA).graph R at hD
    simpa [IncreasingGraph.graph,CycleCuts.dR_eq,E.dR_eq] using hD
  have hright : cycleLogY D.p E.uR<cycleLogY B.p C.uR := by
    change (D.upperGraph ha hb hA).graph R<(B.upperGraph ha hb hA).graph R at hU
    simpa [IncreasingGraph.graph,CycleCuts.uR_eq,E.uR_eq] using hU
  obtain ⟨hl,hr,hlr,_,_⟩ := right_cut_range D ha hb hA L R E
  have hsub : Icc (cycleLogY D.p E.dR) (cycleLogY D.p E.uR)⊆
      Icc (cycleLogY B.p C.dR) (cycleLogY B.p C.uR) := Icc_subset_Icc hleft.le hright.le
  rw [cut_right_integral D ha hb hA L R E hR,cut_right_integral B ha hb hA L R C hR]
  obtain ⟨_,he,he1,_,_,_,_,_⟩ := proj_parameters a b ha hb
  obtain ⟨hθ,hθ1⟩ := proj_Theta_bounds a b A ha hb hAH
  apply positive_graph_damping_compare _ _ _ _ _ _ hleft.le hlr.le hright.le
    ((right_kernel_cont D ha hb hA L R E hR).intervalIntegrable_of_Icc hlr.le)
    ((right_kernel_cont B ha hb hA L R C hR).intervalIntegrable_of_Icc (hleft.trans (hlr.trans hright)).le)
  · intro z hz
    unfold rightKernel
    rw [←hroot]
    apply sub_nonneg.mpr
    exact (ratio_strict_right _ _ he he1 hθ hθ1).monotoneOn hR
      (hR.trans_le (right_cut_graph_x B ha hb hA L R C z hz)) (right_cut_graph_x B ha hb hA L R C z hz)
  · intro z hz
    have hx := right_cut_graph_x D ha hb hA L R E z hz
    have hy := right_cut_graph_x B ha hb hA L R C z (hsub hz)
    have hz' : z∈Icc (cycleLogY D.p 0) (cycleLogY D.p D.mid) := by
      have h := Icc_subset_Icc hl.1 hr.2 hz
      rwa [(cycle_vgraph_ranges D ha hb hA).2.2.1,(cycle_vgraph_ranges D ha hb hA).2.2.2] at h
    have hh := (hord z hz').2
    unfold rightKernel
    exact sub_le_sub_right ((ratio_strict_right _ _ he he1 hθ hθ1).monotoneOn
      (hR.trans_le hx) (hR.trans_le hy) hh.le) _

theorem central_piece_compare {a b A : ℝ} (B D : CycleArches a b A)
    (ha : 1<a) (hb : a<b) (hAH : hopfValue a b<A)
    (hdis : ∀ t s,cycleVec B.p t≠cycleVec D.p s) (hmin : cycleLogY B.p 0<cycleLogY D.p 0)
    (L R : ℝ) (C : CycleCuts B ha hb ((one_div_pos.mpr (sub_pos.mpr hb)).trans hAH) L R)
    (E : CycleCuts D ha hb ((one_div_pos.mpr (sub_pos.mpr hb)).trans hAH) L R)
    (hL : L=cycleXi D.p D.leftTurn) (hLR : L<R) (hR : R<cycleXi D.p D.rightTurn) (hR1 : 1<R)
    (hroot : lienardRatio (projEps a b) (projTheta a b A) R=lienardRatio (projEps a b) (projTheta a b A) L) :
    (∫ t in E.uL..E.uR,shiftedWeighted D.p L t)<
      (∫ t in C.uL..C.uR,shiftedWeighted B.p L t) ∧
    (∫ t in E.dR..E.dL,shiftedWeighted D.p L t)<
      (∫ t in C.dR..C.dL,shiftedWeighted B.p L t) := by
  let hA := (one_div_pos.mpr (sub_pos.mpr hb)).trans hAH
  obtain ⟨_,he,he1,_,_,_,_,_⟩ := proj_parameters a b ha hb
  obtain ⟨hθ,hθ1⟩ := proj_Theta_bounds a b A ha hb hAH
  have hstrip (t : ℝ) : -1<cycleXi D.p t ∧ projEps a b*cycleXi D.p t<1 :=
    proj_path_strip a b _ _ ha hb (D.p.positiveX t) (D.p.positiveY t)
      (periodic_strict_saddle_strip a b A ha hb hA D.p D.nonconstant t)
  have hL0 : -1<L := by rw [hL]; exact (hstrip _).1
  have hL1 : L<1 := by rw [hL]; exact (cycle_xi_extrema D (hstrip _).1).1
  have hLe : projEps a b*L<1 := by rw [hL]; exact (hstrip _).2
  have hF0 := shifted_damping_zero (projEps a b) (projTheta a b A) L he hL0 hLe (ne_of_lt hL1)
  let F := shiftedDamping (projEps a b) (projTheta a b A) L
  have hfn (x : ℝ) (hx : x∈Ioo L R) : F x<0 := by
    have hxe : projEps a b*x<1 := (mul_lt_mul_of_pos_left (hx.2.trans hR) he).trans (hstrip D.rightTurn).2
    rcases lt_trichotomy x 1 with h|h|h
    · exact shifted_left_negative _ _ L x he he1 hθ hθ1 hL0 hx.1 h
    · rw [h]
      exact shifted_damping_one_negative _ _ L he hθ1
    · exact (shifted_right_sign _ _ L R x he he1 hθ hθ1 hR1 h hxe hroot).1 hx.2
  obtain ⟨hxL,hxR⟩ := nested_x_extrema B D ha hb hA hdis hmin
  have hBL : cycleXi B.p B.leftTurn≤L := hxL.le.trans (by rw [hL])
  have hDL : cycleXi D.p D.leftTurn≤L := by rw [hL]
  have hBR := hR.trans hxR
  have hspeed (x : ℝ) (hx : x∈Ioo L R) :=
    nested_speed_order B D ha hb hA hdis hmin x ⟨hDL.trans hx.1.le,(hx.2.trans hR).le⟩
  constructor
  · rw [cut_upper_integral D ha hb hA L R E hDL hLR hR hF0,
      cut_upper_integral B ha hb hA L R C hBL hLR hBR hF0]
    exact central_damping_compare L R F (upperSpeed D ha hb hA) (upperSpeed B ha hb hA) hLR
      ((upper_kernel_cont D ha hb hA L R E hDL hLR hR hF0).intervalIntegrable_of_Icc hLR.le)
      ((upper_kernel_cont B ha hb hA L R C hBL hLR hBR hF0).intervalIntegrable_of_Icc hLR.le)
      hfn (upper_speed_positive D ha hb hA L R E hDL hLR hR)
      (fun x hx=>(hspeed x hx).1)
  · rw [cut_lower_integral D ha hb hA L R E hDL hLR hR hF0,
      cut_lower_integral B ha hb hA L R C hBL hLR hBR hF0]
    exact central_damping_compare L R F (lowerSpeed D ha hb hA) (lowerSpeed B ha hb hA) hLR
      ((lower_kernel_cont D ha hb hA L R E hDL hLR hR hF0).intervalIntegrable_of_Icc hLR.le)
      ((lower_kernel_cont B ha hb hA L R C hBL hLR hBR hF0).intervalIntegrable_of_Icc hLR.le)
      hfn (lower_speed_positive D ha hb hA L R E hDL hLR hR)
      (fun x hx=>(hspeed x hx).2)

theorem nested_damping_strict {a b A : ℝ} (B D : CycleArches a b A)
    (ha : 1<a) (hb : a<b) (hAH : hopfValue a b<A)
    (hdis : ∀ t s,cycleVec B.p t≠cycleVec D.p s) (hmin : cycleLogY B.p 0<cycleLogY D.p 0)
    (hd : 0≤∫ t in (0:ℝ)..D.T,cycleSpeed D.p t*lienardDamping (projEps a b) (projTheta a b A) (cycleXi D.p t)) :
    (∫ t in (0:ℝ)..D.T,cycleSpeed D.p t*lienardDamping (projEps a b) (projTheta a b A) (cycleXi D.p t))<
      ∫ t in (0:ℝ)..B.T,cycleSpeed B.p t*lienardDamping (projEps a b) (projTheta a b A) (cycleXi B.p t) := by
  let hA := (one_div_pos.mpr (sub_pos.mpr hb)).trans hAH
  let L := cycleXi D.p D.leftTurn
  have hL : -1<L := (proj_path_strip a b _ _ ha hb (D.p.positiveX _) (D.p.positiveY _)
    (periodic_strict_saddle_strip a b A ha hb hA D.p D.nonconstant D.leftTurn)).1
  have hL1 := (cycle_xi_extrema D hL).1
  obtain ⟨R,hR,hroot⟩ := inner_shifted_positive_root D ha hb hAH hd
  have hLR : L<R := hL1.trans hR.1
  obtain ⟨hxL,hxR⟩ := nested_x_extrema B D ha hb hA hdis hmin
  let C := cycle_cut_arcs B ha hb hA L R hxL.le hLR (hR.2.trans hxR) hR.1
  let E := cycle_cut_arcs D ha hb hA L R le_rfl hLR hR.2 hR.1
  have hc := central_piece_compare B D ha hb hAH hdis hmin L R C E rfl hLR hR.2 hR.1 hroot
  have hr := right_piece_compare B D ha hb hAH hdis hmin L R C E hR.1 ⟨hLR.le,hR.2.le⟩ hroot
  have hx := left_extra_nonnegative B ha hb hAH L R C hL hL1
  have he := inner_extra_zero D ha hb hA L R E rfl
  rw [←primitive_shifted_integral_same D ha hb hA L,←primitive_shifted_integral_same B ha hb hA L]
  change (∫ t in (0:ℝ)..D.T,shiftedWeighted D.p L t)<∫ t in (0:ℝ)..B.T,shiftedWeighted B.p L t
  rw [cycle_cut_integral_decompose D ha hb hA L R E,cycle_cut_integral_decompose B ha hb hA L R C]
  linarith [hc.1,hc.2,hx.1,hx.2,he.1,he.2]

#print axioms nested_damping_strict
end
end SevenHomoclinic
