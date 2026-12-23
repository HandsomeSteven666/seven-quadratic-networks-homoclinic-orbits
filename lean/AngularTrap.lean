import Angular
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem critical_trap_positive_angular_exists (a b : ℝ) (ha : 1<a) (hb : a<b) :
    ∃ δ>0, ∀ A, hopfValue a b<A → A<hopfValue a b+δ → ∃ T : CriticalTrap a b A, ∀ z : ℝ×ℝ, ‖z‖≤T.R → (z.1^2+z.2^2)/2 ≤ angularCross a b A z := by
  obtain ⟨Rcap0,hcap0,hgeom0⟩ := positive_chart_cap a b ha hb
  obtain ⟨ε,hε,hangle⟩ := angular_pos_near_hopf a b ha hb
  let Rcap := min Rcap0 ε
  have hcap : 0<Rcap := lt_min hcap0 hε
  have hgeom (z : ℝ×ℝ) (hz : ‖z‖≤Rcap) := hgeom0 z (hz.trans (min_le_left _ _))
  obtain ⟨R,hR,hRcap,c,hc,δ0,hδ0,houtside,hin,zout,hzoutR,hzoutc⟩ :=
    outer_energy_level a b Rcap ha hb hcap
  let δ := min δ0 ε
  have hδ : 0<δ := lt_min hδ0 hε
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
    houtside,fun z hz he=>hin z hz he A (hnear.trans_le (min_le_left _ _)),?_,?_,?_⟩,?_⟩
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

  · intro z hz
    exact hangle A z (hnear.trans_le (min_le_right _ _)) (hz.trans_lt (hRcap.trans_le (min_le_right _ _)))


#print axioms critical_trap_positive_angular_exists
end
end SevenHomoclinic
