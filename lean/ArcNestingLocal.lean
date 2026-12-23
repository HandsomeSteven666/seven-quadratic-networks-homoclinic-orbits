import ProjectiveArcs
open Set Filter
namespace SevenHomoclinic
noncomputable section

/-- Local version of graph nonintersection: no shared states of the two actual
arcs, rather than global injectivity of an infinite-time trajectory. -/
theorem ascending_graph_disjoint {u : ℝ→(ℝ×ℝ)} (C D : AscendingArc u)
    (hdis : ∀ s∈Icc C.s C.t,∀ t∈Icc D.s D.t,u s≠u t)
    (y : ℝ) (hyC : y∈Icc C.low C.high) (hyD : y∈Icc D.low D.high) : C.graph y≠D.graph y := by
  intro he
  obtain ⟨s,hs,hY,hG⟩ := graph_value C y hyC
  obtain ⟨t,ht,hY',hG'⟩ := graph_value D y hyD
  have h2 : (u s).2=(u t).2 := hY.trans hY'.symm
  have hGap : heightGap (u s)=heightGap (u t) := hG.trans (he.trans hG'.symm)
  have h1 : (u s).1=(u t).1 := by unfold heightGap at hGap; linarith
  exact hdis s hs t ht (Prod.ext h1 h2)

theorem ascending_arc_nesting_local {u : ℝ→(ℝ×ℝ)} (C D : AscendingArc u)
    (hdis : ∀ s∈Icc C.s C.t,∀ t∈Icc D.s D.t,u s≠u t)
    (m : ℝ) (hC : C.low<m ∧ m<C.high) (hD : D.low<m ∧ m<D.high)
    (hL : C.low<D.low) : D.high<C.high :=
  nested_arches C.low C.high D.low D.high m C.graph D.graph hC.1 hD.1 hC.2 hD.2
    hL (graph_cont C).continuousOn (graph_cont D).continuousOn
    (graph_endpoint_values C).1 (graph_endpoint_values C).2
    (graph_endpoint_values D).1 (graph_endpoint_values D).2
    (graph_positive C) (graph_positive D) (ascending_graph_disjoint C D hdis)

theorem descending_arc_nesting_local {u : ℝ→(ℝ×ℝ)} (C D : DescendingArc u)
    (hdis : ∀ s∈Icc C.s C.t,∀ t∈Icc D.s D.t,u s≠u t)
    (m : ℝ) (hC : C.low<m ∧ m<C.high) (hD : D.low<m ∧ m<D.high)
    (hL : C.low<D.low) : D.high<C.high := by
  have hinj : ∀ s∈Icc C.toAscending.s C.toAscending.t,∀ t∈Icc D.toAscending.s D.toAscending.t,
      reversedReflect u s≠reversedReflect u t := by
    intro s hs t ht he
    change s∈Icc (-C.t) (-C.s) at hs
    change t∈Icc (-D.t) (-D.s) at ht
    have hs' : -s∈Icc C.s C.t := ⟨by linarith [hs.2],by linarith [hs.1]⟩
    have ht' : -t∈Icc D.s D.t := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have h2 := congrArg Prod.snd he
    have h1 := congrArg Prod.fst he
    change (u (-s)).2=(u (-t)).2 at h2
    unfold reversedReflect reflectHeight at h1
    dsimp at h1
    exact hdis _ hs' _ ht' (Prod.ext (by linarith) h2)
  have hC' : C.toAscending.low<m ∧ m<C.toAscending.high := by simpa only [(descend_ascending_heights C).1,(descend_ascending_heights C).2] using hC
  have hD' : D.toAscending.low<m ∧ m<D.toAscending.high := by simpa only [(descend_ascending_heights D).1,(descend_ascending_heights D).2] using hD
  have hL' : C.toAscending.low<D.toAscending.low := by rwa [(descend_ascending_heights C).1,(descend_ascending_heights D).1]
  have hh := ascending_arc_nesting_local C.toAscending D.toAscending hinj m hC' hD' hL'
  simpa only [(descend_ascending_heights C).2,(descend_ascending_heights D).2] using hh

theorem last_earlier_turn (F : ℝ→ℝ) (hcont : Continuous F) (t d : ℝ)
    (hd : HasDerivAt F d t) (h0 : F t=0) (hn : d≠0)
    (hex : ∃ s<t,F s=0) :
    ∃ s<t,F s=0 ∧ ∀ q∈Ioo s t,F q≠0 := by
  let G := fun r=>F (-r)
  have hg := hcont.comp continuous_neg
  have hG : HasDerivAt G (-d) (-t) := by
    have ht : HasDerivAt (fun r : ℝ=>-r) (-1) (-t) := (hasDerivAt_id (-t)).neg
    have hd' : HasDerivAt F d (-(-t)) := by simpa using hd
    simpa [G,Function.comp_def] using hd'.comp (-t) ht
  have hG0 : G (-t)=0 := by simpa [G] using h0
  obtain ⟨s,hs,hs0⟩ := hex
  obtain ⟨r,hr,hr0,hno⟩ := first_later_turn G hg (-t) (-d) hG hG0 (neg_ne_zero.mpr hn)
    ⟨-s,neg_lt_neg hs,by simpa [G] using hs0⟩
  refine ⟨-r,by linarith,hr0,?_⟩
  intro q hq he
  exact hno (-q) ⟨by linarith [hq.2],by linarith [hq.1]⟩ (by simpa [G] using he)

#print axioms ascending_arc_nesting_local
#print axioms descending_arc_nesting_local
#print axioms last_earlier_turn
end
end SevenHomoclinic
