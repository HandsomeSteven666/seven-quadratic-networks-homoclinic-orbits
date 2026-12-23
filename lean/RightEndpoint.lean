import RightPersistence
open Set Filter
namespace SevenHomoclinic
noncomputable section
theorem first_right_cycle_endpoint (a b : ℝ) (ha : 1<a) (hb : a<b)
    (hHopf : HopfStart a b) (hPersist : RightCyclePersistence a b) :
    ∃ Astar, hopfValue a b < Astar ∧ Astar≤nodeValue a b ∧
      (∀ A, hopfValue a b<A → A<Astar → cycleExists a b A) ∧
      ¬ cycleExists a b Astar := by
  classical
  let AH := hopfValue a b
  let AN := nodeValue a b
  let good := {B : ℝ | AH<B ∧ ∀ A, AH<A → A<B → cycleExists a b A}
  obtain ⟨δ,hδ,hgood⟩ := hHopf
  have hne : good.Nonempty := ⟨AH+δ,by
    refine ⟨by linarith,?_⟩
    exact hgood⟩
  have hbnd : ∀ B∈good, B≤AN := by
    intro B hB
    by_contra! hh
    exact cycle_absent_above_node a b AN ha hb le_rfl
      (hB.2 AN (nodeValue_gt_hopf a b ha hb) hh)
  have hba : BddAbove good := ⟨AN,hbnd⟩
  let Astar := sSup good
  have hAH : AH<Astar := by
    obtain ⟨B,hB⟩ := hne
    exact hB.1.trans_le (le_csSup hba hB)
  have hAN : Astar≤AN := csSup_le hne hbnd
  have hbelow : ∀ A, AH<A → A<Astar → cycleExists a b A := by
    intro A hA1 hA2
    obtain ⟨B,hB,hBA⟩ := exists_lt_of_lt_csSup hne hA2
    exact hB.2 A hA1 hBA
  refine ⟨Astar,hAH,hAN,hbelow,?_⟩
  intro hc
  obtain ⟨ε,hε,hclose⟩ := hPersist Astar hAH hc
  let B := Astar+ε
  have hB : B∈good := by
    refine ⟨by dsimp [B]; linarith,?_⟩
    intro A hA hAB
    by_cases h : A<Astar
    · exact hbelow A hA h
    · exact hclose A (le_of_not_gt h) (by simpa [B] using hAB)
  have hh := le_csSup hba hB
  change B≤Astar at hh
  dsimp [B] at hh
  linarith

theorem first_right_cycle_endpoint_compact (a b : ℝ) (ha : 1<a) (hb : a<b)
    (hHopf : HopfStart a b) (hPersist : RightCyclePersistence a b) :
    ∃ Astar, EndpointData a b Astar := by
  obtain ⟨Astar,hAH,hAN,hbelow,hAbs⟩ := first_right_cycle_endpoint a b ha hb hHopf hPersist
  have hh : 1<Astar*(b-a) := (div_lt_iff₀ (sub_pos.mpr hb)).mp hAH
  have hAHp : 0<hopfValue a b := one_div_pos.mpr (sub_pos.mpr hb)
  have hAs : 0<Astar := hAHp.trans hAH
  let A0 := (hopfValue a b+Astar)/2
  have hA0 : 0<A0 := by dsimp [A0]; linarith
  have hA0s : A0<Astar := by dsimp [A0]; linarith
  obtain ⟨ε,hε,hsep⟩ := uniform_boundary_separation a b A0 Astar ha hb hA0 (le_of_lt hA0s)
  obtain ⟨η,hη,ξ,hξ,hsrc⟩ := uniform_source_exclusion a b Astar ha hb hh
  let δ := min η (Astar-A0)
  have hδ : 0<δ := lt_min hη (sub_pos.mpr hA0s)
  refine ⟨Astar,hAH,hAN,hbelow,hAbs,δ,hδ,ε,hε,ξ,hξ,?_⟩
  intro A hAlo hAhi p hp
  have hd1 : δ≤η := min_le_left _ _
  have hd2 : δ≤Astar-A0 := min_le_right _ _
  have hAl : A0≤A := by linarith
  have hAp : 0<A := hA0.trans_le hAl
  have hnear : |A-Astar|<η := by
    rw [abs_of_neg (sub_neg.mpr hAhi)]
    linarith
  have hsource := hsrc A hAp hnear p hp
  have hbound := hsep A hAl (le_of_lt hAhi) p
  have hrect := periodic_rectangle a b A ha hb hAp p
  refine ⟨fun t=>⟨(hbound t).2,(hrect t).1,(hbound t).1,(hrect t).2,hsource t⟩,
    periodic_meets_focus_height a b A ha hb hAp p hp⟩

theorem normalized_existence_of_right_persistence
    (hPersist : ∀ a b,1<a→a<b→RightCyclePersistence a b) : NormalizedExistence := by
  intro a b ha hb
  obtain ⟨Astar,he⟩ := first_right_cycle_endpoint_compact a b ha hb
    (hopf_start_unconditional a b ha hb) (hPersist a b ha hb)
  have hAHp : 0<hopfValue a b := one_div_pos.mpr (sub_pos.mpr hb)
  have hA : 0<Astar := hAHp.trans he.1
  have hAlo : 1<Astar*(b-a) := (div_lt_iff₀ (sub_pos.mpr hb)).mp he.1
  have hAhi : Astar*(b-a)≤nodeThreshold b := (le_div_iff₀ (sub_pos.mpr hb)).mp he.2.1
  exact ⟨Astar,hA,hAlo,hAhi,saddle_termination_unconditional a b ha hb Astar he⟩

theorem normalized_existence_of_no_bad_pair
    (h : ∀ a b,1<a→a<b→NoBadPair a b) : NormalizedExistence :=
  normalized_existence_of_right_persistence (fun a b ha hb=>right_persistence_of_no_bad_pair a b ha hb (h a b ha hb))

#print axioms normalized_existence_of_no_bad_pair

end
end SevenHomoclinic
