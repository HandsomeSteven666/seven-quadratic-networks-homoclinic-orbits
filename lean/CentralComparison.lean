import CycleRightIntegral
import NestedIntegrals
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem upper_kernel_cont {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (L R : ℝ) (C : CycleCuts B ha hb hA L R)
    (hL : cycleXi B.p B.leftTurn≤L) (hLR : L<R) (hR : R<cycleXi B.p B.rightTurn)
    (hF0 : shiftedDamping (projEps a b) (projTheta a b A) L L=0) :
    ContinuousOn (fun x=>shiftedDamping (projEps a b) (projTheta a b A) L x/upperSpeed B ha hb hA x) (Icc L R) := by
  let G := B.upperGraph ha hb hA
  have hl : L∈Icc G.low G.high := ⟨hL,(hLR.trans hR).le⟩
  have hr : R∈Icc G.low G.high := ⟨hL.trans hLR.le,hR.le⟩
  intro x hx
  have hx' : x∈Icc G.low G.high := Icc_subset_Icc hl.1 hr.2 hx
  have ht : G.atTime x∈Icc C.uL C.uR := by
    rw [C.uL_eq,C.uR_eq]
    exact ⟨(graph_time_strict_mono G).monotoneOn hl hx' hx.1,(graph_time_strict_mono G).monotoneOn hx' hr hx.2⟩
  have hzero (hP : cycleP B.p (G.atTime x)=0) : shiftedF B.p L (G.atTime x)=0 := by
    have he : G.atTime x=C.uL := by
      by_contra! h
      have hh := cut_upper_P_positive B ha hb hA L R C _ ⟨lt_of_le_of_ne ht.1 h.symm,ht.2⟩
      linarith
    unfold shiftedF
    rw [he,C.x_uL,hF0]
  have hc := (shifted_ratio_contAt B ha hb hA L (G.atTime x) hzero).comp (f:=G.atTime) G.time_cont.continuousAt
  apply (hc.continuousWithinAt).congr
  · intro z hz
    have hz' : z∈Icc G.low G.high := Icc_subset_Icc hl.1 hr.2 hz
    change shiftedDamping (projEps a b) (projTheta a b A) L z/cycleP B.p (G.atTime z)=
      shiftedDamping (projEps a b) (projTheta a b A) L (cycleXi B.p (G.atTime z))/cycleP B.p (G.atTime z)
    rw [G.time_value z hz']
  · change shiftedDamping (projEps a b) (projTheta a b A) L x/cycleP B.p (G.atTime x)=
      shiftedDamping (projEps a b) (projTheta a b A) L (cycleXi B.p (G.atTime x))/cycleP B.p (G.atTime x)
    rw [G.time_value x hx']

theorem lower_kernel_cont {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (L R : ℝ) (C : CycleCuts B ha hb hA L R)
    (hL : cycleXi B.p B.leftTurn≤L) (hLR : L<R) (hR : R<cycleXi B.p B.rightTurn)
    (hF0 : shiftedDamping (projEps a b) (projTheta a b A) L L=0) :
    ContinuousOn (fun x=>shiftedDamping (projEps a b) (projTheta a b A) L x/lowerSpeed B ha hb hA x) (Icc L R) := by
  let G := B.lowerGraph ha hb hA
  obtain ⟨_,_,hGlo,hGhi⟩ := cycle_hgraph_ranges B ha hb hA
  have hl : L∈Icc G.low G.high := by rw [hGlo,hGhi]; exact ⟨hL,(hLR.trans hR).le⟩
  have hr : R∈Icc G.low G.high := by rw [hGlo,hGhi]; exact ⟨hL.trans hLR.le,hR.le⟩
  intro x hx
  have hx' : x∈Icc G.low G.high := Icc_subset_Icc hl.1 hr.2 hx
  have ht : -(G.atTime x)∈Icc C.dR C.dL := by
    rw [C.dR_eq,C.dL_eq]
    exact ⟨neg_le_neg ((graph_time_strict_mono G).monotoneOn hx' hr hx.2),
      neg_le_neg ((graph_time_strict_mono G).monotoneOn hl hx' hx.1)⟩
  have hzero (hP : cycleP B.p (-(G.atTime x))=0) : shiftedF B.p L (-(G.atTime x))=0 := by
    have he : -(G.atTime x)=C.dL := by
      by_contra! h
      have hh := cut_lower_P_negative B ha hb hA L R C _ ⟨ht.1,lt_of_le_of_ne ht.2 h⟩
      linarith
    unfold shiftedF
    rw [he,C.x_dL,hF0]
  have hc := (shifted_ratio_contAt B ha hb hA L (-(G.atTime x)) hzero).neg.comp
    (f:=fun x=>-(G.atTime x)) G.time_cont.neg.continuousAt
  apply (hc.continuousWithinAt).congr
  · intro z hz
    have hz' : z∈Icc G.low G.high := Icc_subset_Icc hl.1 hr.2 hz
    have he := G.time_value z hz'
    change cycleXi B.p (-(G.atTime z))=z at he
    change shiftedDamping (projEps a b) (projTheta a b A) L z/(-cycleP B.p (-(G.atTime z)))=
       -(shiftedDamping (projEps a b) (projTheta a b A) L (cycleXi B.p (-(G.atTime z)))/cycleP B.p (-(G.atTime z)))
    rw [he,div_neg]
  · have he := G.time_value x hx'
    change cycleXi B.p (-(G.atTime x))=x at he
    change shiftedDamping (projEps a b) (projTheta a b A) L x/(-cycleP B.p (-(G.atTime x)))=
       -(shiftedDamping (projEps a b) (projTheta a b A) L (cycleXi B.p (-(G.atTime x)))/cycleP B.p (-(G.atTime x)))
    rw [he,div_neg]

theorem upper_speed_positive {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (L R : ℝ) (C : CycleCuts B ha hb hA L R) (hL : cycleXi B.p B.leftTurn≤L)
    (hLR : L<R) (hR : R<cycleXi B.p B.rightTurn) (x : ℝ) (hx : x∈Ioo L R) :
    0<upperSpeed B ha hb hA x := by
  let G := B.upperGraph ha hb hA
  have hl : L∈Icc G.low G.high := ⟨hL,(hLR.trans hR).le⟩
  have hr : R∈Icc G.low G.high := ⟨hL.trans hLR.le,hR.le⟩
  have hx' : x∈Icc G.low G.high := Icc_subset_Icc hl.1 hr.2 (Ioo_subset_Icc_self hx)
  apply cut_upper_P_positive B ha hb hA L R C
  rw [C.uL_eq,C.uR_eq]
  exact ⟨graph_time_strict_mono G hl hx' hx.1,
    (graph_time_strict_mono G).monotoneOn hx' hr hx.2.le⟩

theorem lower_speed_positive {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (L R : ℝ) (C : CycleCuts B ha hb hA L R) (hL : cycleXi B.p B.leftTurn≤L)
    (hLR : L<R) (hR : R<cycleXi B.p B.rightTurn) (x : ℝ) (hx : x∈Ioo L R) :
    0<lowerSpeed B ha hb hA x := by
  let G := B.lowerGraph ha hb hA
  obtain ⟨_,_,hGlo,hGhi⟩ := cycle_hgraph_ranges B ha hb hA
  have hl : L∈Icc G.low G.high := by rw [hGlo,hGhi]; exact ⟨hL,(hLR.trans hR).le⟩
  have hr : R∈Icc G.low G.high := by rw [hGlo,hGhi]; exact ⟨hL.trans hLR.le,hR.le⟩
  have hx' : x∈Icc G.low G.high := Icc_subset_Icc hl.1 hr.2 (Ioo_subset_Icc_self hx)
  apply neg_pos.mpr
  apply cut_lower_P_negative B ha hb hA L R C
  rw [C.dR_eq,C.dL_eq]
  exact ⟨neg_le_neg ((graph_time_strict_mono G).monotoneOn hx' hr hx.2.le),
    neg_lt_neg (graph_time_strict_mono G hl hx' hx.1)⟩

theorem nested_speed_order {a b A : ℝ} (B D : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (hdis : ∀ t s,cycleVec B.p t≠cycleVec D.p s)
    (hmin : cycleLogY B.p 0<cycleLogY D.p 0) (x : ℝ)
    (hx : x∈Icc (cycleXi D.p D.leftTurn) (cycleXi D.p D.rightTurn)) :
    upperSpeed D ha hb hA x<upperSpeed B ha hb hA x ∧ lowerSpeed D ha hb hA x<lowerSpeed B ha hb hA x := by
  obtain ⟨hL,hR⟩ := nested_x_extrema B D ha hb hA hdis hmin
  obtain ⟨hu,hl⟩ := nested_hgraphs B D ha hb hA hdis hmin x hx
  obtain ⟨_,_,_,_,hC,_,_,_⟩ := proj_parameters a b ha hb
  have hθ : 0<projTheta a b A := one_div_pos.mpr (mul_pos hA (sub_pos.mpr hb))
  let G := B.upperGraph ha hb hA
  let H := D.upperGraph ha hb hA
  let R := B.lowerGraph ha hb hA
  let S := D.lowerGraph ha hb hA
  have hxH : x∈Icc H.low H.high := hx
  have hxG : x∈Icc G.low G.high := ⟨hL.le.trans hx.1,hx.2.trans hR.le⟩
  have hxR : x∈Icc R.low R.high := by rw [(cycle_hgraph_ranges B ha hb hA).2.2.1,(cycle_hgraph_ranges B ha hb hA).2.2.2]; exact hxG
  have hxS : x∈Icc S.low S.high := by rw [(cycle_hgraph_ranges D ha hb hA).2.2.1,(cycle_hgraph_ranges D ha hb hA).2.2.2]; exact hxH
  constructor
  · unfold upperSpeed cycleP
    have he1 := G.time_value x hxG
    have he2 := H.time_value x hxH
    change cycleXi B.p (G.atTime x)=x at he1
    change cycleXi D.p (H.atTime x)=x at he2
    change projTheta a b A*projC a b*(Real.exp (H.graph x)-1)-
      lienardF (projEps a b) (projTheta a b A) (cycleXi D.p (H.atTime x)) <
      projTheta a b A*projC a b*(Real.exp (G.graph x)-1)-
      lienardF (projEps a b) (projTheta a b A) (cycleXi B.p (G.atTime x))
    rw [he1,he2]
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left (sub_lt_sub_right (Real.exp_lt_exp.mpr hu) _) (mul_pos hθ hC)) _
  · unfold lowerSpeed cycleP
    have he1 := R.time_value x hxR
    have he2 := S.time_value x hxS
    change cycleXi B.p (-(R.atTime x))=x at he1
    change cycleXi D.p (-(S.atTime x))=x at he2
    change -(projTheta a b A*projC a b*(Real.exp (S.graph x)-1)-
      lienardF (projEps a b) (projTheta a b A) (cycleXi D.p (-(S.atTime x)))) <
      -(projTheta a b A*projC a b*(Real.exp (R.graph x)-1)-
      lienardF (projEps a b) (projTheta a b A) (cycleXi B.p (-(R.atTime x))))
    rw [he1,he2]
    exact neg_lt_neg (sub_lt_sub_right (mul_lt_mul_of_pos_left (sub_lt_sub_right (Real.exp_lt_exp.mpr hl) _) (mul_pos hθ hC)) _)

#print axioms upper_kernel_cont
#print axioms lower_kernel_cont
#print axioms nested_speed_order
end
end SevenHomoclinic
