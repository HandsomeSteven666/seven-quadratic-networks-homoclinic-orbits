import CycleGraphs
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem coord_eq_of_pair_eq {a b A : ℝ} (ha : 1<a) (hb : a<b)
    (p q : PositivePeriodic a b A) (s t : ℝ)
    (hx : cycleXi p s=cycleXi q t) (hy : cycleLogY p s=cycleLogY q t) :
    cycleVec p s=cycleVec q t := by
  apply cycle_turn_injective_at a b A ha hb p q s t
  unfold cycleTurnVec
  rw [hx,hy]

theorem left_graph_endpoint {a b A : ℝ} (B : CycleArches a b A)
    (ha : 1<a) (hb : a<b) (hA : 0<A) :
    let G := B.leftGraph ha hb hA
    G.graph G.low=1 ∧ G.graph G.high=1 ∧ ∀ z∈Ioo G.low G.high,G.graph z<1 := by
  intro G
  have h0 : cycleXi B.p 0=1 := by have h:=B.gap0; rw [cycle_turn_gap] at h; linarith
  have h1 : cycleXi B.p B.mid=1 := by have h:=B.gapMid; rw [cycle_turn_gap] at h; linarith
  have he : G.graph G.low=cycleXi B.p 0 := G.graph_at 0 ⟨le_rfl,B.midTime.1.le⟩
  have hf : G.graph G.high=cycleXi B.p B.mid := G.graph_at B.mid ⟨B.midTime.1.le,le_rfl⟩
  refine ⟨he.trans h0,hf.trans h1,?_⟩
  intro z hz
  have ht := G.time_strict_inside z hz
  have hh := B.leftGap (G.atTime z) ht
  rw [cycle_turn_gap] at hh
  change cycleXi B.p (G.atTime z)<1
  linarith

theorem right_graph_endpoint {a b A : ℝ} (B : CycleArches a b A)
    (ha : 1<a) (hb : a<b) (hA : 0<A) :
    let G := B.rightGraph ha hb hA
    G.graph G.low=1 ∧ G.graph G.high=1 ∧ ∀ z∈Ioo G.low G.high,1<G.graph z := by
  intro G
  have h0 : cycleXi B.p 0=1 := by have h:=B.gap0; rw [cycle_turn_gap] at h; linarith
  have h1 : cycleXi B.p B.mid=1 := by have h:=B.gapMid; rw [cycle_turn_gap] at h; linarith
  have hT := cycle_xi_period_of_period B.p B.T B.periodic 0
  rw [zero_add] at hT
  have he : G.graph G.low=cycleXi B.p (-(-B.T)) := G.graph_at (-B.T) ⟨le_rfl,(neg_lt_neg B.midTime.2).le⟩
  have hf : G.graph G.high=cycleXi B.p (-(-B.mid)) := G.graph_at (-B.mid) ⟨(neg_lt_neg B.midTime.2).le,le_rfl⟩
  rw [neg_neg,hT,h0] at he
  rw [neg_neg,h1] at hf
  refine ⟨he,hf,?_⟩
  intro z hz
  have ht := G.time_strict_inside z hz
  change G.atTime z∈Ioo (-B.T) (-B.mid) at ht
  have hh := B.rightGap (-(G.atTime z)) ⟨by linarith [ht.2],by linarith [ht.1]⟩
  rw [cycle_turn_gap] at hh
  change 1<cycleXi B.p (-(G.atTime z))
  linarith

theorem left_graph_disjoint {a b A : ℝ} (B D : CycleArches a b A)
    (ha : 1<a) (hb : a<b) (hA : 0<A)
    (hdis : ∀ t s,cycleVec B.p t≠cycleVec D.p s) :
    ∀ z∈Icc (B.leftGraph ha hb hA).low (B.leftGraph ha hb hA).high,
      z∈Icc (D.leftGraph ha hb hA).low (D.leftGraph ha hb hA).high →
      (B.leftGraph ha hb hA).graph z≠(D.leftGraph ha hb hA).graph z := by
  intro z hzB hzD he
  let G := B.leftGraph ha hb hA
  let H := D.leftGraph ha hb hA
  have hY1 := G.time_value z hzB
  have hY2 := H.time_value z hzD
  exact hdis _ _ (coord_eq_of_pair_eq ha hb B.p D.p _ _ he (hY1.trans hY2.symm))

theorem right_graph_disjoint {a b A : ℝ} (B D : CycleArches a b A)
    (ha : 1<a) (hb : a<b) (hA : 0<A)
    (hdis : ∀ t s,cycleVec B.p t≠cycleVec D.p s) :
    ∀ z∈Icc (B.rightGraph ha hb hA).low (B.rightGraph ha hb hA).high,
      z∈Icc (D.rightGraph ha hb hA).low (D.rightGraph ha hb hA).high →
      (B.rightGraph ha hb hA).graph z≠(D.rightGraph ha hb hA).graph z := by
  intro z hzB hzD he
  let G := B.rightGraph ha hb hA
  let H := D.rightGraph ha hb hA
  have hY1 := G.time_value z hzB
  have hY2 := H.time_value z hzD
  exact hdis _ _ (coord_eq_of_pair_eq ha hb B.p D.p _ _ he (hY1.trans hY2.symm))

theorem nested_vgraphs {a b A : ℝ} (B D : CycleArches a b A)
    (ha : 1<a) (hb : a<b) (hA : 0<A)
    (hdis : ∀ t s,cycleVec B.p t≠cycleVec D.p s)
    (hmin : cycleLogY B.p 0<cycleLogY D.p 0) :
    cycleLogY D.p D.mid<cycleLogY B.p B.mid ∧
      (∀ z∈Icc (cycleLogY D.p 0) (cycleLogY D.p D.mid),
        (B.leftGraph ha hb hA).graph z<(D.leftGraph ha hb hA).graph z ∧
        (D.rightGraph ha hb hA).graph z<(B.rightGraph ha hb hA).graph z) := by
  let G := B.leftGraph ha hb hA
  let H := D.leftGraph ha hb hA
  let R := B.rightGraph ha hb hA
  let S := D.rightGraph ha hb hA
  obtain ⟨hGl,hGh,hGp⟩ := left_graph_endpoint B ha hb hA
  obtain ⟨hHl,hHh,hHp⟩ := left_graph_endpoint D ha hb hA
  obtain ⟨hRl,hRh,hRp⟩ := right_graph_endpoint B ha hb hA
  obtain ⟨hSl,hSh,hSp⟩ := right_graph_endpoint D ha hb hA
  obtain ⟨hGlo,hGhi,hRlo,hRhi⟩ := cycle_vgraph_ranges B ha hb hA
  obtain ⟨hHlo,hHhi,hSlo,hShi⟩ := cycle_vgraph_ranges D ha hb hA
  change G.low< H.low at hmin
  have hGl0 : G.low<0 := B.minYneg
  have hGh0 : 0<G.high := B.maxYpos
  have hHl0 : H.low<0 := D.minYneg
  have hHh0 : 0<H.high := D.maxYpos
  have hdisG := left_graph_disjoint B D ha hb hA hdis
  have hdisR := right_graph_disjoint B D ha hb hA hdis
  have hh := nested_arches G.low G.high H.low H.high 0
    (fun z=>1-G.graph z) (fun z=>1-H.graph z) hGl0 hHl0 hGh0 hHh0 hmin
    (continuous_const.sub G.graph_cont).continuousOn (continuous_const.sub H.graph_cont).continuousOn
    (by change 1-G.graph G.low=0; rw [show G.graph G.low=1 from hGl]; ring)
    (by change 1-G.graph G.high=0; rw [show G.graph G.high=1 from hGh]; ring)
    (by change 1-H.graph H.low=0; rw [show H.graph H.low=1 from hHl]; ring)
    (by change 1-H.graph H.high=0; rw [show H.graph H.high=1 from hHh]; ring)
    (fun z hz=>sub_pos.mpr (hGp z hz)) (fun z hz=>sub_pos.mpr (hHp z hz))
    (fun z hz hz' he=>hdisG z hz hz' (by change G.graph z=H.graph z; change 1-G.graph z=1-H.graph z at he; linarith))
  have hhigh : cycleLogY D.p D.mid<cycleLogY B.p B.mid := by rwa [hGhi,hHhi] at hh
  have hsub : Icc H.low H.high⊆Icc G.low G.high := Icc_subset_Icc hmin.le hh.le
  have hcmp : G.graph H.low<H.graph H.low := by rw [hHl]; exact hGp _ ⟨hmin,hHl0.trans hGh0⟩
  have hleft := graph_order_strict H.graph G.graph H.low H.high H.low
    ⟨le_rfl,H.low_lt_high.le⟩ H.graph_cont.continuousOn G.graph_cont.continuousOn
    (fun z hz=>Ne.symm (hdisG z (hsub hz) hz)) hcmp
  have hRsub : Icc S.low S.high⊆Icc R.low R.high := by rw [hRlo,hRhi,hSlo,hShi]; exact Icc_subset_Icc (show cycleLogY B.p 0≤cycleLogY D.p 0 from hmin.le) hhigh.le
  have hRcmp : S.graph S.low<R.graph S.low := by
    rw [hSl]
    apply hRp
    rw [hRlo,hRhi,hSlo]
    exact ⟨show cycleLogY B.p 0<cycleLogY D.p 0 from hmin, D.minYneg.trans B.maxYpos⟩
  have hright := graph_order_strict R.graph S.graph S.low S.high S.low
    ⟨le_rfl,S.low_lt_high.le⟩ R.graph_cont.continuousOn S.graph_cont.continuousOn
    (fun z hz=>hdisR z (hRsub hz) hz) hRcmp
  refine ⟨hhigh,?_⟩
  intro z hz
  exact ⟨hleft z (by rwa [hHlo,hHhi]),hright z (by rwa [hSlo,hShi])⟩

#print axioms left_graph_endpoint
#print axioms right_graph_endpoint
#print axioms nested_vgraphs
end
end SevenHomoclinic
