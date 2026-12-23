import TurnSequence
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem axis_height_inj {u : ℝ→(ℝ×ℝ)} (hinj : Function.Injective u)
    (s t : ℝ) (hs : heightGap (u s)=0) (ht : heightGap (u t)=0)
    (hY : (u s).2=(u t).2) : s=t := by
  unfold heightGap at hs ht
  have hX : (u s).1=(u t).1 := by linarith
  exact hinj (Prod.ext hX hY)

theorem asc_nesting_both {u : ℝ→(ℝ×ℝ)} (C D : AscendingArc u) (hinj : Function.Injective u)
    (hsep : C.t<D.s) (m : ℝ) (hC : C.low<m ∧ m<C.high) (hD : D.low<m ∧ m<D.high) :
    (C.low<D.low ↔ D.high<C.high) ∧ (D.low<C.low ↔ C.high<D.high) := by
  have hne : C.low≠D.low := by
    intro h
    have hh := axis_height_inj hinj C.s D.s C.leftZero D.leftZero h
    linarith [C.st]
  have h1 := ascending_arc_nesting C D hinj hsep m hC hD
  have h2 (hL : D.low<C.low) : C.high<D.high := by
    exact nested_arches D.low D.high C.low C.high m D.graph C.graph hD.1 hC.1 hD.2 hC.2
      hL (graph_cont D).continuousOn (graph_cont C).continuousOn
      (graph_endpoint_values D).1 (graph_endpoint_values D).2
      (graph_endpoint_values C).1 (graph_endpoint_values C).2
      (graph_positive D) (graph_positive C)
      (fun y hyD hyC=>Ne.symm (ascending_graph_nonintersect C D hinj hsep y hyC hyD))
  exact ⟨⟨h1,fun h=>by
      rcases lt_or_gt_of_ne hne with hL|hL
      · exact hL
      · exact False.elim ((not_lt_of_ge (le_of_lt (h2 hL))) h)⟩,
    ⟨h2,fun h=>by
      rcases lt_or_gt_of_ne hne with hL|hL
      · exact False.elim ((not_lt_of_ge (le_of_lt (h1 hL))) h)
      · exact hL⟩⟩

theorem desc_nesting_both {u : ℝ→(ℝ×ℝ)} (C D : DescendingArc u) (hinj : Function.Injective u)
    (hsep : C.t<D.s) (m : ℝ) (hC : C.low<m ∧ m<C.high) (hD : D.low<m ∧ m<D.high) :
    (C.low<D.low ↔ D.high<C.high) ∧ (D.low<C.low ↔ C.high<D.high) := by
  have hsep' : D.toAscending.t<C.toAscending.s := neg_lt_neg hsep
  have hC' : C.toAscending.low<m ∧ m<C.toAscending.high := by simpa only [(descend_ascending_heights C).1,(descend_ascending_heights C).2] using hC
  have hD' : D.toAscending.low<m ∧ m<D.toAscending.high := by simpa only [(descend_ascending_heights D).1,(descend_ascending_heights D).2] using hD
  obtain ⟨h1,h2⟩ := asc_nesting_both D.toAscending C.toAscending (reversed_reflect_injective hinj) hsep' m hD' hC'
  simpa only [(descend_ascending_heights C).1,(descend_ascending_heights C).2,
    (descend_ascending_heights D).1,(descend_ascending_heights D).2] using And.intro h2 h1

theorem extrema_strict_order (a b A ε ξ : ℝ) (hε : 0<ε) (u : ℝ→(ℝ×ℝ))
    (hu : regularEndpoint a b A ε ξ u) (hinj : Function.Injective u)
    (O : Oscillation u (Sy b)) :
    let L := fun n=>(u (O.lo n)).2
    let U := fun n=>(u (O.hi n)).2
    (StrictMono L ∧ StrictAnti U) ∨ (StrictAnti L ∧ StrictMono U) := by
  intro L U
  choose up hup1 hup2 using (fun n=>actual_ascending_arc a b A ε ξ hε u hu
    (O.lo n) (O.hi n) (O.order1 n) (O.loAxis n) (O.hiAxis n) (O.asc n))
  choose down hdown1 hdown2 using (fun n=>actual_descending_arc a b A ε ξ hε u hu
    (O.hi n) (O.lo (n+1)) (O.order2 n) (O.hiAxis n) (O.loAxis (n+1)) (O.desc n))
  have hupL (n : ℕ) : (up n).low=L n := by unfold AscendingArc.low L; rw [hup1]
  have hupU (n : ℕ) : (up n).high=U n := by unfold AscendingArc.high U; rw [hup2]
  have hdL (n : ℕ) : (down n).low=L (n+1) := by unfold DescendingArc.low L; rw [hdown2]
  have hdU (n : ℕ) : (down n).high=U n := by unfold DescendingArc.high U; rw [hdown1]
  have hAsc (n : ℕ) : (L n<L (n+1) ↔ U (n+1)<U n) ∧
      (L (n+1)<L n ↔ U n<U (n+1)) := by
    have hsep : (up n).t<(up (n+1)).s := by rw [hup2,hup1]; exact O.order2 n
    have hh := asc_nesting_both (up n) (up (n+1)) hinj hsep (Sy b)
      (by rw [hupL,hupU]; exact ⟨O.loBelow n,O.hiAbove n⟩)
      (by rw [hupL,hupU]; exact ⟨O.loBelow (n+1),O.hiAbove (n+1)⟩)
    simpa only [hupL,hupU] using hh
  have hDesc (n : ℕ) : (L (n+1)<L (n+2) ↔ U (n+1)<U n) ∧
      (L (n+2)<L (n+1) ↔ U n<U (n+1)) := by
    have hsep : (down n).t<(down (n+1)).s := by rw [hdown2,hdown1]; exact O.order1 (n+1)
    have hh := desc_nesting_both (down n) (down (n+1)) hinj hsep (Sy b)
      (by rw [hdL,hdU]; exact ⟨O.loBelow (n+1),O.hiAbove n⟩)
      (by rw [hdL,hdU]; exact ⟨O.loBelow (n+2),O.hiAbove (n+1)⟩)
    simpa only [hdL,hdU] using hh
  have hne : L 0≠L 1 := by
    intro he
    have hh := axis_height_inj hinj (O.lo 0) (O.lo 1) (O.loAxis 0) (O.loAxis 1) he
    exact (ne_of_lt ((oscillation_lo_strictMono O) (by omega : 0<1))) hh
  rcases lt_or_gt_of_ne hne with h0|h0
  · have hl (n : ℕ) : L n<L (n+1) := by
      induction n with
      | zero => exact h0
      | succ n ih => exact (hDesc n).1.mpr ((hAsc n).1.mp ih)
    exact Or.inl ⟨strictMono_nat_of_lt_succ hl,strictAnti_nat_of_succ_lt (fun n=>(hAsc n).1.mp (hl n))⟩
  · have hl (n : ℕ) : L (n+1)<L n := by
      induction n with
      | zero => exact h0
      | succ n ih => exact (hDesc n).2.mpr ((hAsc n).2.mp ih)
    exact Or.inr ⟨strictAnti_nat_of_succ_lt hl,strictMono_nat_of_lt_succ (fun n=>(hAsc n).2.mp (hl n))⟩

#print axioms axis_height_inj
#print axioms asc_nesting_both
#print axioms desc_nesting_both
#print axioms extrema_strict_order
end
end SevenHomoclinic
