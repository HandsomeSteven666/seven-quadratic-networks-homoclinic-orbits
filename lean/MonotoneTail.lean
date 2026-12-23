import Remaining
import Turning
import Mathlib.Topology.Order.MonotoneConvergence
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem eventual_mono_bounded_tendsto (f : ℝ→ℝ) (T M : ℝ)
    (hm : MonotoneOn f (Ici T)) (hb : ∀ t≥T,f t≤M) :
    ∃ l, Tendsto f atTop (𝓝 l) := by
  let g := fun t=>f (max T t)
  have hm' : Monotone g := fun s t h=>hm (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr (le_max_left _ _)) (max_le_max le_rfl h)
  have hb' : BddAbove (range g) := ⟨M,by rintro _ ⟨t,rfl⟩; exact hb _ (le_max_left _ _)⟩
  have hlim := tendsto_atTop_ciSup hm' hb'
  refine ⟨_,hlim.congr' ?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  simp [g,max_eq_right ht]

theorem eventual_anti_bounded_tendsto (f : ℝ→ℝ) (T m : ℝ)
    (hm : AntitoneOn f (Ici T)) (hb : ∀ t≥T,m≤f t) :
    ∃ l, Tendsto f atTop (𝓝 l) := by
  let g := fun t=>f (max T t)
  have hm' : Antitone g := fun s t h=>hm (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr (le_max_left _ _)) (max_le_max le_rfl h)
  have hb' : BddBelow (range g) := ⟨m,by rintro _ ⟨t,rfl⟩; exact hb _ (le_max_left _ _)⟩
  have hlim := tendsto_atTop_ciInf hm' hb'
  refine ⟨_,hlim.congr' ?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  simp [g,max_eq_right ht]

theorem height_limit_if_no_late_turns (a b A ε ξ : ℝ) (hε : 0<ε)
    (u : ℝ→(ℝ×ℝ)) (hu : ∀ t,u t∈endpointK a b ε ξ ∧ HasDerivAt u (normalField a b A (u t)) t)
    (T : ℝ) (hno : ∀ t≥T,heightGap (u t)≠0) :
    ∃ l,Tendsto (fun t=>(u t).2) atTop (𝓝 l) := by
  have hcont : Continuous (fun t=>heightGap (u t)) :=
    continuous_iff_continuousAt.mpr (fun t=>(heightGap_deriv a b A u (fun t=>(hu t).2) t).continuousAt)
  have hsign : (∀ t≥T,0<heightGap (u t)) ∨ (∀ t≥T,heightGap (u t)<0) := by
    have h := hno T le_rfl
    rcases lt_or_gt_of_ne h with h|h
    · right
      intro t ht
      by_contra! hh
      obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht hcont.continuousOn ⟨le_of_lt h,hh⟩
      exact hno s hs.1 he
    · left
      intro t ht
      by_contra! hh
      obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht hcont.continuousOn ⟨hh,le_of_lt h⟩
      exact hno s hs.1 he
  have hyc : Continuous (fun t=>(u t).2) :=
    (continuous_iff_continuousAt.mpr (fun t=>(hu t).2.continuousAt)).snd
  rcases hsign with hp|hn
  · apply eventual_mono_bounded_tendsto _ T (Sy a) _ (fun t _=>(hu t).1.2.2.2.1)
    apply (strictMonoOn_of_deriv_pos (convex_Ici T) hyc.continuousOn ?_).monotoneOn
    intro t ht
    exact (endpoint_height_deriv_sign a b A ε ξ hε u hu t).1.mpr (hp t (interior_subset ht))
  · apply eventual_anti_bounded_tendsto _ T ε _ (fun t _=>(hu t).1.2.2.1)
    apply (strictAntiOn_of_deriv_neg (convex_Ici T) hyc.continuousOn ?_).antitoneOn
    intro t ht
    exact (endpoint_height_deriv_sign a b A ε ξ hε u hu t).2.mpr (hn t (interior_subset ht))

#print axioms eventual_mono_bounded_tendsto
#print axioms eventual_anti_bounded_tendsto
#print axioms height_limit_if_no_late_turns
end
end SevenHomoclinic
