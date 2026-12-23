import ReverseSaddle
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem restoring_height_limit_no_late_turns (u : ℝ→(ℝ×ℝ)) (m lower upper : ℝ)
    (hu : RestoringData u m) (hb : ∀ t,lower≤(u t).2 ∧ (u t).2≤upper)
    (T : ℝ) (hno : ∀ t≥T,heightGap (u t)≠0) :
    ∃ l,Tendsto (fun t=>(u t).2) atTop (𝓝 l) := by
  have hcont : Continuous (fun t=>heightGap (u t)) :=
    restoring_H_cont hu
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
    hu.cont.snd
  rcases hsign with hp|hn
  · apply eventual_mono_bounded_tendsto _ T upper _ (fun t _=>(hb t).2)
    apply (strictMonoOn_of_deriv_pos (convex_Ici T) hyc.continuousOn ?_).monotoneOn
    intro t ht
    rw [(hu.dY t).deriv]
    exact mul_pos (hu.positive t) (hp t (interior_subset ht))
  · apply eventual_anti_bounded_tendsto _ T lower _ (fun t _=>(hb t).1)
    apply (strictAntiOn_of_deriv_neg (convex_Ici T) hyc.continuousOn ?_).antitoneOn
    intro t ht
    rw [(hu.dY t).deriv]
    exact mul_neg_of_pos_of_neg (hu.positive t) (hn t (interior_subset ht))

theorem saddle_termination_unconditional (a b : ℝ) (ha : 1<a) (hb : a<b) : SaddleTermination a b := by
  intro Astar he
  classical
  have hA : 0<Astar := (one_div_pos.mpr (sub_pos.mpr hb)).trans he.1
  obtain ⟨ε,hε,ξ,hξ,u,hY,hinj,hu⟩ := endpoint_limit_regular a b Astar ha hb he
  have hno : ¬cycleExists a b Astar := he.2.2.2.1
  have hu' : regularEndpoint a b Astar ε ξ u := hu
  by_cases hf : ∀ t,∃ s>t,heightGap (u s)=0
  · obtain ⟨O⟩ := oscillation_of_unbounded_turns a b Astar ε ξ ha hb hA u hu hf
    exact oscillatory_endpoint_homoclinic a b Astar ε ξ ha hb hA hε hξ u hu' hinj hno O
  · let v := reversedReflect u
    have hR := restoring_reverse (restoring_endpoint a b Astar ε ξ ha hb hA hε u hu')
    by_cases hrev : ∀ t,∃ s>t,heightGap (v s)=0
    · obtain ⟨O⟩ := restoring_oscillation_of_unbounded_turns v (Sy b) hR hrev
      exact reverse_oscillation_homoclinic a b Astar ε ξ ha hb hA hε hξ u hu' hinj hno O
    · push_neg at hf hrev
      obtain ⟨T,hT⟩ := hf
      obtain ⟨S,hS⟩ := hrev
      obtain ⟨Ltop,htop⟩ := height_limit_if_no_late_turns a b Astar ε ξ hε u
        (fun t=>⟨(hu t).1,(hu t).2.1⟩) (T+1) (fun t ht=>hT t (by linarith))
      obtain ⟨Lbot,hbot'⟩ := restoring_height_limit_no_late_turns v (Sy b) ε (Sy a) hR
        (fun t=>⟨(hu (-t)).1.2.2.1,(hu (-t)).1.2.2.2.1⟩) (S+1) (fun t ht=>hS t (by linarith))
      have hbot : Tendsto (fun t=>(u t).2) atBot (𝓝 Lbot) := by
        have hh := hbot'.comp tendsto_neg_atBot_atTop
        simpa [v,reversedReflect,reflectHeight,Function.comp_def] using hh
      exact endpoint_height_limits_imply_homoclinic a b Astar ε ξ ha hb hA hε hξ u hY
        (fun t=>⟨(hu t).1,(hu t).2.1⟩) Ltop Lbot htop hbot

theorem normalized_existence_of_persistence
    (hPersist : ∀ a b, 1<a → a<b → CyclePersistence a b) : NormalizedExistence :=
  normalized_existence_of_planar_inputs hopf_start_unconditional hPersist saddle_termination_unconditional

#print axioms restoring_height_limit_no_late_turns
#print axioms saddle_termination_unconditional
#print axioms normalized_existence_of_persistence
end
end SevenHomoclinic
