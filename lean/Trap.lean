import OuterEnergy
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

def innerCoordinates (b : ℝ) (z : ℝ×ℝ) : ℝ×ℝ := (z.1,-Real.sqrt (b-1)*z.2)
def innerEnergy (a b A : ℝ) (z : ℝ×ℝ) :=
  sourceForm (A*(b-a)*(b-1)) (A*(b-a)-1) (innerCoordinates b z).1 (innerCoordinates b z).2
def innerSlope (a b A : ℝ) (z : ℝ×ℝ) :=
  Real.sqrt (b-1)*scaledSource a b A (innerCoordinates b z) (1,A)

theorem innerCoordinates_nonzero (b : ℝ) (hb : 1<b) (z : ℝ×ℝ) (hz : z≠0) :
    innerCoordinates b z≠0 := by
  intro h
  have h1 : z.1=0 := congrArg Prod.fst h
  have h2 : -Real.sqrt (b-1)*z.2=0 := congrArg Prod.snd h
  have hs : Real.sqrt (b-1)>0 := Real.sqrt_pos.mpr (sub_pos.mpr hb)
  exact hz (Prod.ext h1 ((mul_eq_zero.mp h2).resolve_left (by linarith)))

theorem inner_energy_pos (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 1<A*(b-a))
    (z : ℝ×ℝ) (hz : z≠0) : 0 < innerEnergy a b A z := by
  let H := A*(b-a)*(b-1)
  let D := A*(b-a)-1
  have hH : 0<H := mul_pos (by linarith) (sub_pos.mpr (lt_trans ha hb))
  have hD : 0<D := sub_pos.mpr hA
  let w := innerCoordinates b z
  have hw : w≠0 := innerCoordinates_nonzero b (lt_trans ha hb) z hz
  have hw' : w.1≠0 ∨ w.2≠0 := by
    classical
    by_contra! h
    exact hw (Prod.ext h.1 h.2)
  have hpos : 0<H*w.1^2+w.2^2 := by
    rcases hw' with h|h
    · exact add_pos_of_pos_of_nonneg (mul_pos hH (sq_pos_of_ne_zero h)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hH) (sq_nonneg _)) (sq_pos_of_ne_zero h)
  exact (div_pos hpos (by norm_num)).trans_le (source_form_coercive H D w.1 w.2 hH hD)

theorem inner_energy_cont (a b A : ℝ) : Continuous (innerEnergy a b A) := by
  unfold innerEnergy sourceForm innerCoordinates
  fun_prop

/-- An explicit cap in the critical chart guaranteeing positive concentrations
and strict separation from the saddle height. -/
theorem positive_chart_cap (a b : ℝ) (ha : 1<a) (hb : a<b) :
    ∃ Rcap>0, ∀ z : ℝ×ℝ, ‖z‖≤Rcap →
      0<criticalChartX b z.1 z.2 ∧ 0<criticalChartY b z.1 ∧ criticalChartY b z.1<Sy a := by
  have hb1 : 1<b := lt_trans ha hb
  have hSy : 0<Sy b := (saddle_coords b hb1).2.1
  have hSx : 0<Sx b := (saddle_coords b hb1).1
  have hgap : Sy b<Sy a := one_div_lt_one_div_of_lt (sub_pos.mpr ha) (by linarith)
  have hs : 0<Real.sqrt (b-1) := Real.sqrt_pos.mpr (sub_pos.mpr hb1)
  let C1 := Sy b/2
  let C2 := Sx b/(2*(1+Real.sqrt (b-1)))
  let C3 := (Sy a-Sy b)/2
  let Rcap := min C1 (min C2 C3)
  have hRcap : 0<Rcap := lt_min (by dsimp [C1]; positivity) (lt_min (by dsimp [C2]; positivity) (by dsimp [C3]; linarith))
  refine ⟨Rcap,hRcap,?_⟩
  intro z hz
  have h1 : |z.1|≤Rcap := by exact (le_max_left _ _).trans hz
  have h2 : |z.2|≤Rcap := by exact (le_max_right _ _).trans hz
  have h1u : z.1≤Rcap := (le_abs_self _).trans h1
  have h1l : -Rcap≤z.1 := by linarith [neg_abs_le z.1]
  have h2u : z.2≤Rcap := (le_abs_self _).trans h2
  have hr1 : Rcap≤C1 := min_le_left _ _
  have hr2 : Rcap≤C2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : Rcap≤C3 := (min_le_right _ _).trans (min_le_right _ _)
  have hr2' := (le_div_iff₀ (show 0<2*(1+Real.sqrt (b-1)) by positivity)).mp hr2
  have hmul := mul_le_mul_of_nonneg_left h2u (le_of_lt hs)
  unfold criticalChartX criticalChartY
  dsimp [C1,C2,C3] at *
  exact ⟨by nlinarith,by linarith,by linarith⟩

structure CriticalTrap (a b A : ℝ) where
  R : ℝ
  c : ℝ
  d : ℝ
  posR : 0<R
  posc : 0<c
  posd : 0<d
  nonempty : ∃ z : ℝ×ℝ, ‖z‖≤R ∧ criticalEnergy a b z≤c ∧ d ≤ innerEnergy a b A z
  sphereOutside : ∀ z : ℝ×ℝ, ‖z‖=R → c<criticalEnergy a b z
  outerInward : ∀ z : ℝ×ℝ, ‖z‖≤R → criticalEnergy a b z=c → criticalEnergySlope a b A z<0
  innerOutward : ∀ z : ℝ×ℝ, innerEnergy a b A z=d → 0 < innerSlope a b A z
  physPositive : ∀ z : ℝ×ℝ, ‖z‖≤R → 0<criticalChartX b z.1 z.2 ∧ 0<criticalChartY b z.1
  noEquilibrium : ∀ z : ℝ×ℝ, ‖z‖≤R → d ≤ innerEnergy a b A z →
    f a b A (criticalChartX b z.1 z.2) (criticalChartY b z.1)≠0 ∨
      g (criticalChartX b z.1 z.2) (criticalChartY b z.1)≠0

theorem critical_trap_exists (a b : ℝ) (ha : 1<a) (hb : a<b) :
    ∃ δ>0, ∀ A, hopfValue a b<A → A<hopfValue a b+δ → Nonempty (CriticalTrap a b A) := by
  obtain ⟨Rcap,hcap,hgeom⟩ := positive_chart_cap a b ha hb
  obtain ⟨R,hR,hRcap,c,hc,δ,hδ,houtside,hin,zout,hzoutR,hzoutc⟩ :=
    outer_energy_level a b Rcap ha hb hcap
  refine ⟨δ,hδ,?_⟩
  intro A hA1 hA2
  have hb1 : 1<b := lt_trans ha hb
  have hAHp : 0<hopfValue a b := one_div_pos.mpr (sub_pos.mpr hb)
  have hAp : 0<A := hAHp.trans hA1
  have hh : 1<A*(b-a) := (div_lt_iff₀ (sub_pos.mpr hb)).mp hA1
  have hnear : |A-hopfValue a b|<δ := by rw [abs_of_pos (sub_pos.mpr hA1)]; linarith
  obtain ⟨η,hη,hout⟩ := uniform_source_derivative a b A ha hb hh
  let H := A*(b-a)*(b-1)
  let D := A*(b-a)-1
  have hH : 0<H := mul_pos (by linarith) (sub_pos.mpr hb1)
  have hD : 0<D := sub_pos.mpr hh
  have hzne : zout≠0 := by
    intro h
    rw [h] at hzoutc
    unfold criticalEnergy hopfEnergy H2 H3 H4 at hzoutc
    simp at hzoutc
    linarith
  have hzpos := inner_energy_pos a b A ha hb hh zout hzne
  let lam := min H 1*η^2/4
  have hlam : 0<lam := div_pos (mul_pos (lt_min hH (by norm_num)) (sq_pos_of_pos hη)) (by norm_num)
  let d := min (innerEnergy a b A zout/2) (lam/2)
  have hd : 0<d := lt_min (by positivity) (by positivity)
  have hdz : d < innerEnergy a b A zout := (min_le_left _ _).trans_lt (by linarith)
  have hdlam : d<lam := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨⟨R,c,d,hR,hc,hd,⟨zout,le_of_lt hzoutR,le_of_eq hzoutc,le_of_lt hdz⟩,
    houtside,fun z hz he=>hin z hz he A hnear,?_,?_,?_⟩⟩
  · intro z hz
    have hsmall : sourceForm H D (innerCoordinates b z).1 (innerCoordinates b z).2 < min H 1*η^2/4 := by
      change innerEnergy a b A z<lam
      rw [hz]
      exact hdlam
    have hzsmall : ‖innerCoordinates b z‖<η :=
      source_small_sublevel_contained H D η hH hD hη _ hsmall
    have hzne : innerCoordinates b z≠0 := by
      intro h
      have he := hz
      unfold innerEnergy at he
      rw [h] at he
      unfold sourceForm at he
      simp at he
      linarith
    have hp := hout A (innerCoordinates b z) (by simpa using hη) hzsmall hzne
    unfold innerSlope
    exact mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr hb1)) hp
  · intro z hz
    have he := hgeom z (hz.trans (le_of_lt hRcap))
    exact ⟨he.1,he.2.1⟩
  · intro z hz hzE
    classical
    have hpos := hgeom z (hz.trans (le_of_lt hRcap))
    by_cases hf : f a b A (criticalChartX b z.1 z.2) (criticalChartY b z.1)=0
    · right
      intro hg
      have he := (equilibria a b A _ _ ha hb hAp hpos.2.1).mp ⟨hf,hg⟩
      rcases he with ⟨_,hy⟩|⟨hx,hy⟩
      · linarith [hpos.2.2]
      · have hu : z.1=0 := by unfold criticalChartY at hy; linarith
        have hv : z.2=0 := by
          unfold criticalChartX at hx
          rw [hu] at hx
          have hh : Real.sqrt (b-1)*z.2=0 := by linarith
          exact (mul_eq_zero.mp hh).resolve_left (ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr hb1)))
        have hz0 : z=0 := Prod.ext hu hv
        rw [hz0] at hzE
        unfold innerEnergy innerCoordinates sourceForm at hzE
        simp at hzE
        linarith
    · exact Or.inl hf

/-- An optional Poincaré–Bendixson-style interface for explicit nonempty
compact trapping data with rigorously oriented level sets and no equilibrium. -/
def TrapPeriodicInput (a b : ℝ) : Prop :=
  ∀ A, 0<A → CriticalTrap a b A → cycleExists a b A

theorem hopfStart_of_trap (a b : ℝ) (ha : 1<a) (hb : a<b)
    (hPB : TrapPeriodicInput a b) : HopfStart a b := by
  obtain ⟨δ,hδ,htrap⟩ := critical_trap_exists a b ha hb
  exact ⟨δ,hδ,fun A hA1 hA2 =>
    let ⟨p⟩ := htrap A hA1 hA2
    hPB A ((one_div_pos.mpr (sub_pos.mpr hb)).trans hA1) p⟩

#print axioms positive_chart_cap
#print axioms critical_trap_exists
#print axioms hopfStart_of_trap
end
end SevenHomoclinic

