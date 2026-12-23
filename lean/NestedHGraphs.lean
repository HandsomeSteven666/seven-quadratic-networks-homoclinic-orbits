import GraphGeometry
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem arch_xi_global_bounds {a b A : ℝ} (B : CycleArches a b A)
    (ha : 1<a) (hb : a<b) (hA : 0<A) (t : ℝ) :
    cycleXi B.p B.leftTurn≤cycleXi B.p t ∧ cycleXi B.p t≤cycleXi B.p B.rightTurn := by
  have hp := cycle_xi_period_of_period B.p B.T B.periodic
  obtain ⟨s,hs,he⟩ := hp.exists_mem_Ico B.posT t 0
  rw [zero_add] at hs
  rw [he]
  have hLR : B.leftTurn<B.rightTurn := B.leftTime.2.trans B.rightTime.1
  have hRT : B.rightTurn<B.T+B.leftTurn := by linarith [B.rightTime.2,B.leftTime.1]
  have hinc := arch_Xi_strict_increasing a b A ha hb hA B
  have hdec := arch_Xi_strict_decreasing a b A ha hb hA B
  have hP : cycleXi B.p (B.T+B.leftTurn)=cycleXi B.p B.leftTurn := by simpa [add_comm] using hp B.leftTurn
  have hDecBound (u : ℝ) (hu : u∈Icc B.rightTurn (B.T+B.leftTurn)) :
      cycleXi B.p B.leftTurn≤cycleXi B.p u ∧ cycleXi B.p u≤cycleXi B.p B.rightTurn := by
    constructor
    · rw [←hP]
      exact hdec.antitoneOn hu ⟨hRT.le,le_rfl⟩ hu.2
    · exact hdec.antitoneOn ⟨le_rfl,hRT.le⟩ hu hu.1
  rcases le_total B.leftTurn s with h|h
  · rcases le_total s B.rightTurn with h'|h'
    · exact ⟨hinc.monotoneOn ⟨le_rfl,hLR.le⟩ ⟨h,h'⟩ h,
        hinc.monotoneOn ⟨h,h'⟩ ⟨hLR.le,le_rfl⟩ h'⟩
    · exact hDecBound s ⟨h',by linarith [hs.2,B.leftTime.1]⟩
  · rw [←hp s]
    exact hDecBound (s+B.T) ⟨by linarith [B.rightTime.2,hs.1],by linarith⟩

theorem nested_x_extrema {a b A : ℝ} (B D : CycleArches a b A)
    (ha : 1<a) (hb : a<b) (hA : 0<A)
    (hdis : ∀ t s,cycleVec B.p t≠cycleVec D.p s)
    (hmin : cycleLogY B.p 0<cycleLogY D.p 0) :
    cycleXi B.p B.leftTurn<cycleXi D.p D.leftTurn ∧
      cycleXi D.p D.rightTurn<cycleXi B.p B.rightTurn := by
  obtain ⟨hhi,hord⟩ := nested_vgraphs B D ha hb hA hdis hmin
  let G := B.leftGraph ha hb hA
  let H := D.leftGraph ha hb hA
  let R := B.rightGraph ha hb hA
  let S := D.rightGraph ha hb hA
  have hL : cycleLogY D.p D.leftTurn∈Icc H.low H.high :=
    ⟨H.mono.monotoneOn ⟨le_rfl,D.midTime.1.le⟩ ⟨D.leftTime.1.le,D.leftTime.2.le⟩ D.leftTime.1.le,
      H.mono.monotoneOn ⟨D.leftTime.1.le,D.leftTime.2.le⟩ ⟨D.midTime.1.le,le_rfl⟩ D.leftTime.2.le⟩
  have hL' : cycleLogY D.p D.leftTurn∈Icc (cycleLogY D.p 0) (cycleLogY D.p D.mid) := hL
  have hgraphL : H.graph (cycleLogY D.p D.leftTurn)=cycleXi D.p D.leftTurn :=
    H.graph_at _ ⟨D.leftTime.1.le,D.leftTime.2.le⟩
  have hhL := (hord _ hL').1
  change G.graph _<H.graph _ at hhL
  rw [hgraphL] at hhL
  have hbL := (arch_xi_global_bounds B ha hb hA (G.atTime (cycleLogY D.p D.leftTurn))).1
  have hR : -D.rightTurn∈Icc S.s S.t := ⟨neg_le_neg D.rightTime.2.le,neg_le_neg D.rightTime.1.le⟩
  have hRval : cycleLogY D.p D.rightTurn∈Icc S.low S.high := by
    have hh := And.intro
      (S.mono.monotoneOn ⟨le_rfl,S.st.le⟩ hR hR.1)
      (S.mono.monotoneOn hR ⟨S.st.le,le_rfl⟩ hR.2)
    simpa [neg_neg] using hh
  have hRval' : cycleLogY D.p D.rightTurn∈Icc (cycleLogY D.p 0) (cycleLogY D.p D.mid) := by
    have hh := cycle_vgraph_ranges D ha hb hA
    rwa [hh.2.2.1,hh.2.2.2] at hRval
  have hgraphR : S.graph (cycleLogY D.p D.rightTurn)=cycleXi D.p D.rightTurn := by
    simpa using S.graph_at (-D.rightTurn) hR
  have hhR := (hord _ hRval').2
  change S.graph _<R.graph _ at hhR
  rw [hgraphR] at hhR
  have hbR := (arch_xi_global_bounds B ha hb hA (-(R.atTime (cycleLogY D.p D.rightTurn)))).2
  exact ⟨hbL.trans_lt hhL,hhR.trans_le hbR⟩

theorem upper_graph_disjoint {a b A : ℝ} (B D : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (hdis : ∀ t s,cycleVec B.p t≠cycleVec D.p s) :
    ∀ z∈Icc (B.upperGraph ha hb hA).low (B.upperGraph ha hb hA).high,
      z∈Icc (D.upperGraph ha hb hA).low (D.upperGraph ha hb hA).high →
      (B.upperGraph ha hb hA).graph z≠(D.upperGraph ha hb hA).graph z := by
  intro z hzB hzD he
  let G := B.upperGraph ha hb hA
  let H := D.upperGraph ha hb hA
  have hX1 := G.time_value z hzB
  have hX2 := H.time_value z hzD
  exact hdis _ _ (coord_eq_of_pair_eq ha hb B.p D.p _ _ (hX1.trans hX2.symm) he)

theorem lower_graph_disjoint {a b A : ℝ} (B D : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (hdis : ∀ t s,cycleVec B.p t≠cycleVec D.p s) :
    ∀ z∈Icc (B.lowerGraph ha hb hA).low (B.lowerGraph ha hb hA).high,
      z∈Icc (D.lowerGraph ha hb hA).low (D.lowerGraph ha hb hA).high →
      (B.lowerGraph ha hb hA).graph z≠(D.lowerGraph ha hb hA).graph z := by
  intro z hzB hzD he
  let G := B.lowerGraph ha hb hA
  let H := D.lowerGraph ha hb hA
  have hX1 := G.time_value z hzB
  have hX2 := H.time_value z hzD
  exact hdis _ _ (coord_eq_of_pair_eq ha hb B.p D.p _ _ (hX1.trans hX2.symm) he)

theorem upper_graph_at_one {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A) :
    (B.upperGraph ha hb hA).graph 1=cycleLogY B.p B.mid := by
  let G := B.upperGraph ha hb hA
  have hxi : cycleXi B.p B.mid=1 := by have h:=B.gapMid; rw [cycle_turn_gap] at h; linarith
  rw [←hxi]
  exact G.graph_at _ ⟨B.leftTime.2.le,B.rightTime.1.le⟩

theorem lower_graph_at_one {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A) :
    (B.lowerGraph ha hb hA).graph 1=cycleLogY B.p 0 := by
  let G := B.lowerGraph ha hb hA
  have hxi : cycleXi B.p 0=1 := by have h:=B.gap0; rw [cycle_turn_gap] at h; linarith
  have hX := cycle_xi_period_of_period B.p B.T B.periodic 0
  have hY := cycle_logY_period_of_period B.p B.T B.periodic 0
  rw [zero_add] at hX hY
  have hh := G.graph_at (-B.T) ⟨by change -(B.T+B.leftTurn)≤-B.T; linarith [B.leftTime.1],
      by change -B.T≤-B.rightTurn; linarith [B.rightTime.2]⟩
  change G.graph (cycleXi B.p (-(-B.T)))=cycleLogY B.p (-(-B.T)) at hh
  rw [neg_neg,hX,hxi,hY] at hh
  exact hh

theorem nested_hgraphs {a b A : ℝ} (B D : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (hdis : ∀ t s,cycleVec B.p t≠cycleVec D.p s)
    (hmin : cycleLogY B.p 0<cycleLogY D.p 0) :
    ∀ z∈Icc (cycleXi D.p D.leftTurn) (cycleXi D.p D.rightTurn),
      (D.upperGraph ha hb hA).graph z<(B.upperGraph ha hb hA).graph z ∧
      (B.lowerGraph ha hb hA).graph z<(D.lowerGraph ha hb hA).graph z := by
  obtain ⟨hmax,_⟩ := nested_vgraphs B D ha hb hA hdis hmin
  obtain ⟨hxL,hxR⟩ := nested_x_extrema B D ha hb hA hdis hmin
  have hs := proj_path_strip a b (D.p.X D.leftTurn) (D.p.Y D.leftTurn) ha hb
      (D.p.positiveX _) (D.p.positiveY _) (periodic_strict_saddle_strip a b A ha hb hA D.p D.nonconstant _)
  have hxD := cycle_xi_extrema D hs.1
  let G := B.upperGraph ha hb hA
  let H := D.upperGraph ha hb hA
  let R := B.lowerGraph ha hb hA
  let S := D.lowerGraph ha hb hA
  obtain ⟨hGlo,hGhi,hRlo,hRhi⟩ := cycle_hgraph_ranges B ha hb hA
  obtain ⟨hHlo,hHhi,hSlo,hShi⟩ := cycle_hgraph_ranges D ha hb hA
  have hsub : Icc H.low H.high⊆Icc G.low G.high := Icc_subset_Icc hxL.le hxR.le
  have hcmp : H.graph 1<G.graph 1 := by
    change (D.upperGraph ha hb hA).graph 1<(B.upperGraph ha hb hA).graph 1
    rw [upper_graph_at_one,upper_graph_at_one]
    exact hmax
  have h1 : (1:ℝ)∈Icc H.low H.high := ⟨hxD.1.le,hxD.2.le⟩
  have hdisG := upper_graph_disjoint B D ha hb hA hdis
  have hu := graph_order_strict G.graph H.graph H.low H.high 1 h1 G.graph_cont.continuousOn H.graph_cont.continuousOn
    (fun z hz=>hdisG z (hsub hz) hz) hcmp
  have hsubR : Icc S.low S.high⊆Icc R.low R.high := by rw [hSlo,hShi,hRlo,hRhi]; exact Icc_subset_Icc hxL.le hxR.le
  have hcmpR : R.graph 1<S.graph 1 := by
    change (B.lowerGraph ha hb hA).graph 1<(D.lowerGraph ha hb hA).graph 1
    rw [lower_graph_at_one,lower_graph_at_one]
    exact hmin
  have h1R : (1:ℝ)∈Icc S.low S.high := by rw [hSlo,hShi]; exact ⟨hxD.1.le,hxD.2.le⟩
  have hdisR := lower_graph_disjoint B D ha hb hA hdis
  have hl := graph_order_strict S.graph R.graph S.low S.high 1 h1R S.graph_cont.continuousOn R.graph_cont.continuousOn
    (fun z hz=>Ne.symm (hdisR z (hsubR hz) hz)) hcmpR
  intro z hz
  exact ⟨hu z (by rwa [hHlo,hHhi]),hl z (by rwa [hSlo,hShi])⟩

#print axioms arch_xi_global_bounds
#print axioms nested_x_extrema
#print axioms nested_hgraphs
end
end SevenHomoclinic
