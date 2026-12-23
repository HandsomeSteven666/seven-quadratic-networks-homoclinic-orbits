import ExcludeSource
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

def cycleExists (a b A : ℝ) : Prop :=
  ∃ p : PositivePeriodic a b A, NonconstantPeriodic p

def hopfValue (a b : ℝ) := 1/(b-a)
def nodeValue (a b : ℝ) := nodeThreshold b/(b-a)

/-- Explicit local bifurcation input: genuine periodic trajectories emerge
on the supercritical side of the Hopf parameter. -/
def HopfStart (a b : ℝ) : Prop :=
  ∃ δ>0, ∀ A, hopfValue a b<A → A<hopfValue a b+δ → cycleExists a b A

/-- Explicit local continuation input: regular cycles persist under parameter
perturbation. The manuscript invokes hyperbolicity of invariant-line cycles. -/
def CyclePersistence (a b : ℝ) : Prop :=
  ∀ A, hopfValue a b<A → cycleExists a b A →
      ∃ δ>0, ∀ B, |B-A|<δ → cycleExists a b B

theorem nodeValue_gt_hopf (a b : ℝ) (ha : 1<a) (hb : a<b) :
    hopfValue a b<nodeValue a b := by
  unfold hopfValue nodeValue
  exact div_lt_div_of_pos_right (node_threshold_gt_one b (lt_trans ha hb)) (sub_pos.mpr hb)

theorem cycle_absent_above_node (a b A : ℝ) (ha : 1<a) (hb : a<b)
    (hA : nodeValue a b≤A) : ¬ cycleExists a b A := by
  rintro ⟨p,hn⟩
  have hpos : 0<A := by
    have hh : 0<hopfValue a b := one_div_pos.mpr (sub_pos.mpr hb)
    exact hh.trans ((nodeValue_gt_hopf a b ha hb).trans_le hA)
  have hN : nodeThreshold b≤A*(b-a) := by
    unfold nodeValue at hA
    exact (div_le_iff₀ (sub_pos.mpr hb)).mp hA
  have hconst := no_nonconstant_high_periodic a b A ha hb hpos hN p
  obtain ⟨t,ht⟩ := hn
  exact ht.elim (fun h=>h (hconst t).1) (fun h=>h (hconst t).2)

theorem first_cycle_endpoint (a b : ℝ) (ha : 1<a) (hb : a<b)
    (hHopf : HopfStart a b) (hPersist : CyclePersistence a b) :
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
    · exact hclose A (by
        rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))]
        dsimp [B] at hAB
        linarith)
  have hh := le_csSup hba hB
  change B≤Astar at hh
  dsimp [B] at hh
  linarith

theorem periodic_meets_focus_height (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) : ∃ t,p.Y t=Sy b := by
  have hc : Continuous p.Y := continuous_iff_continuousAt.mpr (fun t=>(p.dY t).continuousAt)
  obtain ⟨tmin,hmin⟩ := periodic_min_exists p.Y p.T p.posT p.periodicY hc
  obtain ⟨tmax,hmax⟩ := periodic_max_exists p.Y p.T p.posT p.periodicY hc
  have hh := strict_periodic_rectangle a b A ha hb hA p hn tmin
  have hlo : p.Y tmin≤Sy b := by
    rcases min_Y_outside_interval a b A ha hb hA p tmin hmin with h | h
    · exact h
    · exact False.elim ((not_lt_of_ge h) hh.2)
  have hhi := (strict_max_Y_interval a b A ha hb hA p hn tmax hmax).1
  exact intermediate_value_univ₂ hc continuous_const hlo (le_of_lt hhi)

/-- The exact compact right-endpoint data available for a planar global
termination theorem; all analytic estimates in these data are verified. -/
def EndpointData (a b Astar : ℝ) : Prop :=
    hopfValue a b<Astar ∧ Astar≤nodeValue a b ∧
    (∀ A, hopfValue a b<A → A<Astar → cycleExists a b A) ∧
    ¬cycleExists a b Astar ∧
    ∃ δ>0, ∃ ε>0, ∃ ξ>0,
      ∀ A, Astar-δ<A → A<Astar →
      ∀ p : PositivePeriodic a b A, NonconstantPeriodic p →
      (∀ t, ε≤p.X t ∧ p.X t≤b/(a-1) ∧ ε≤p.Y t ∧ p.Y t≤Sy a ∧
        ξ≤‖focusZ b p.X p.Y t‖) ∧ (∃ t, p.Y t=Sy b)

theorem first_cycle_endpoint_compact (a b : ℝ) (ha : 1<a) (hb : a<b)
    (hHopf : HopfStart a b) (hPersist : CyclePersistence a b) :
    ∃ Astar, EndpointData a b Astar := by
  obtain ⟨Astar,hAH,hAN,hbelow,hAbs⟩ := first_cycle_endpoint a b ha hb hHopf hPersist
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

/-- An intermediate planar limit interface: a compact endpoint
as above, no regular cycle at the endpoint, and only the available two
equilibria, yields a genuine positive saddle homoclinic trajectory. -/
def SaddleTermination (a b : ℝ) : Prop :=
  ∀ Astar, EndpointData a b Astar →
    Nonempty (PositiveHomoclinic (f a b Astar) g (Sx a) (Sy a))

theorem normalized_existence_of_planar_inputs
    (hHopf : ∀ a b, 1<a → a<b → HopfStart a b)
    (hPersist : ∀ a b, 1<a → a<b → CyclePersistence a b)
    (hTerm : ∀ a b, 1<a → a<b → SaddleTermination a b) :
    NormalizedExistence := by
  intro a b ha hb
  obtain ⟨Astar,he⟩ := first_cycle_endpoint_compact a b ha hb
    (hHopf a b ha hb) (hPersist a b ha hb)
  have hAHp : 0<hopfValue a b := one_div_pos.mpr (sub_pos.mpr hb)
  have hA : 0<Astar := hAHp.trans he.1
  have hAlo : 1<Astar*(b-a) := (div_lt_iff₀ (sub_pos.mpr hb)).mp he.1
  have hAhi : Astar*(b-a)≤nodeThreshold b := (le_div_iff₀ (sub_pos.mpr hb)).mp he.2.1
  exact ⟨Astar,hA,hAlo,hAhi,hTerm a b ha hb Astar he⟩

#print axioms first_cycle_endpoint
#print axioms periodic_meets_focus_height
#print axioms first_cycle_endpoint_compact
#print axioms normalized_existence_of_planar_inputs
end
end SevenHomoclinic

