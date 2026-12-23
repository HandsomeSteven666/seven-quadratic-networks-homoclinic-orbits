import OscillationSaddle
open scoped Topology
open Set Filter Metric
namespace SevenHomoclinic
noncomputable section

theorem homoclinic_from_gap_tails (a b A ε ξ : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (hε : 0<ε) (hξ : 0<ξ) (B : BoundedField) (z : ℝ×ℝ)
    (hF : ∀ q∈endpointK a b ε ξ,B.F q=normalField a b A q)
    (htraj : ∀ t,B.flow z t∈endpointK a b ε ξ)
    (hneq : z≠(Sx a,Sy a))
    (hHpos : ∀ t≥0,0≤heightGap (B.flow z t))
    (hHneg : ∀ t≤0,heightGap (B.flow z t)≤0) :
    Nonempty (PositiveHomoclinic (f a b A) g (Sx a) (Sy a)) := by
  classical
  let w : ℝ×ℝ := (Sx a,Sy a)
  have hzDeriv (t : ℝ) : HasDerivAt (B.flow z) (normalField a b A (B.flow z t)) t := by
    rw [←hF _ (htraj t)]
    exact flow_deriv B z t
  let Y := fun t=>(B.flow z t).2
  have hYd (t : ℝ) : HasDerivAt Y (g (B.flow z t).1 (B.flow z t).2) t := (hzDeriv t).snd
  have hYc : Continuous Y := continuous_iff_continuousAt.mpr (fun t=>(hYd t).continuousAt)
  have hmono : MonotoneOn Y (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0) hYc.continuousOn
    (fun t _=>(hYd t).differentiableAt.differentiableWithinAt)
    (fun t ht=>by
      rw [(hYd t).deriv]
      exact mul_nonneg (le_of_lt (hε.trans_le (htraj t).2.2.1)) (hHpos t (interior_subset ht)))
  have hmonoRev : MonotoneOn (fun t=>Y (-t)) (Ici 0) := by
    have hd (t : ℝ) : HasDerivAt (fun t=>Y (-t)) (-g (B.flow z (-t)).1 (B.flow z (-t)).2) t := by
      have ht : HasDerivAt (fun q : ℝ=>-q) (-1) t := (hasDerivAt_id t).neg
      simpa [Function.comp_def] using (hYd (-t)).comp t ht
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (hYc.comp continuous_neg).continuousOn
      (fun t _=>(hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    change 0≤deriv (fun t=>Y (-t)) t
    rw [(hd t).deriv]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hε.trans_le (htraj (-t)).2.2.1))
      (hHneg (-t) (neg_nonpos.mpr (interior_subset ht))))
  obtain ⟨Ltop,htop⟩ := eventual_mono_bounded_tendsto Y 0 (Sy a) hmono (fun t _=>(htraj t).2.2.2.1)
  obtain ⟨Lbot,hbot'⟩ := eventual_mono_bounded_tendsto (fun t=>Y (-t)) 0 (Sy a) hmonoRev
    (fun t _=>(htraj (-t)).2.2.2.1)
  have hbot : Tendsto Y atBot (𝓝 Lbot) := by simpa [Function.comp_def] using hbot'.comp tendsto_neg_atBot_atTop
  have hFpos (q : ℝ×ℝ) (hq : q∈endpointK a b ε ξ) : B.F q=(1:ℝ) • normalField a b A q := by simp [hF q hq]
  have hFneg (q : ℝ×ℝ) (hq : q∈endpointK a b ε ξ) : B.reverse.F q=(-1:ℝ) • normalField a b A q := by
    change -B.F q=_
    rw [hF q hq]
    simp
  have hTop := saddle_limit_forward_signed a b A ε ξ 1 (by norm_num) ha hb hA hε hξ
    B z hFpos (fun t _=>htraj t) Ltop htop
  have hbot'' : Tendsto (fun t=>(B.reverse.flow z t).2) atTop (𝓝 Lbot) := by simpa [Y,flow_reverse] using hbot'
  have hBot := saddle_limit_forward_signed a b A ε ξ (-1) (by norm_num) ha hb hA hε hξ
    B.reverse z hFneg (fun t _=>by rw [flow_reverse]; exact htraj (-t)) Lbot hbot''
  have hBot' : Tendsto (B.flow z) atBot (𝓝 w) := by
    have hh := hBot.comp tendsto_neg_atBot_atTop
    simpa [w,Function.comp_def,flow_reverse] using hh
  refine ⟨⟨fun t=>(B.flow z t).1,Y,
    fun t=>hε.trans_le (htraj t).1,fun t=>hε.trans_le (htraj t).2.2.1,
    fun t=>(hzDeriv t).fst,hYd,
    continuous_fst.continuousAt.tendsto.comp hTop,continuous_fst.continuousAt.tendsto.comp hBot',
    continuous_snd.continuousAt.tendsto.comp hTop,continuous_snd.continuousAt.tendsto.comp hBot',?_⟩⟩
  refine ⟨0,?_⟩
  change (B.flow z 0).1≠Sx a ∨ (B.flow z 0).2≠Sy a
  rw [flow_zero]
  by_contra! h
  exact hneq (Prod.ext h.1 h.2)

#print axioms homoclinic_from_gap_tails
end
end SevenHomoclinic
