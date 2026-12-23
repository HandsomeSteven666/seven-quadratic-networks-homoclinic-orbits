import LimitCycleContradiction
import MonotoneTail
open scoped Topology
open Set Filter Metric
namespace SevenHomoclinic
noncomputable section

theorem saddle_state_field_zero (a b A : ℝ) (ha : 1<a) :
    normalField a b A (Sx a,Sy a)=0 := by
  have hs := saddle_coords a ha
  unfold normalField f g
  apply Prod.ext
  · change A*(Sx a-a*Sy a)*(Sx a-b*Sy a)=0
    unfold Sx Sy
    field_simp [ne_of_gt (sub_pos.mpr ha)]
  · change Sy a*(Sx a-Sy a-1)=0
    unfold Sx Sy
    field_simp [ne_of_gt (sub_pos.mpr ha)]

theorem saddle_state_height (a : ℝ) (ha : 1<a) :
    (1+Sy a,Sy a)=(Sx a,Sy a) := by
  apply Prod.ext
  · change 1+Sy a=Sx a
    unfold Sx Sy
    field_simp [ne_of_gt (sub_pos.mpr ha)]
  · rfl

theorem flight_time_diverges_of_distinct_limit (B : BoundedField) (u : ℝ→(ℝ×ℝ))
    (he : u=B.flow (u 0)) (s τ : ℕ→ℝ) (z w : ℝ×ℝ)
    (ht : ∀ n,0≤τ n)
    (hstart : Tendsto (fun n=>u (s n)) atTop (𝓝 z))
    (hend : Tendsto (fun n=>u (s n+τ n)) atTop (𝓝 w))
    (hno : ∀ T≥0,B.flow z T≠w) :
    Tendsto τ atTop atTop := by
  classical
  by_contra! h
  rw [Filter.tendsto_atTop] at h
  push_neg at h
  obtain ⟨M,hM⟩ := h
  have hf : ∃ᶠ n in atTop,τ n∈Icc (0:ℝ) M := by
    have hbad := not_eventually.mp hM
    exact hbad.mono (fun n hn=>⟨ht n,le_of_lt (lt_of_not_ge hn)⟩)
  obtain ⟨T,hT,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq' hf
  have hh := flow_return_limit B u he (s ∘ φ) (τ ∘ φ) z w T
    (hstart.comp hφ.tendsto_atTop) hlim (hend.comp hφ.tendsto_atTop)
  exact hno T hT.1 hh

theorem oscillatory_endpoint_homoclinic (a b A ε ξ : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (hε : 0<ε) (hξ : 0<ξ) (u : ℝ→(ℝ×ℝ)) (hu : regularEndpoint a b A ε ξ u)
    (hinj : Function.Injective u) (hno : ¬cycleExists a b A) (O : Oscillation u (Sy b)) :
    Nonempty (PositiveHomoclinic (f a b A) g (Sx a) (Sy a)) := by
  obtain ⟨l,r,hl0,hl1,hr0,hr1,hL,hU⟩ := extrema_height_limits a b A ε ξ (ha.trans hb) hε u hu hinj O
  have hl : l<Sy b := by linarith
  have hr := osc_max_limit_saddle a b A ε ξ ha hb hA hε hξ u hu hno O l r hl hr1 hL hU
  subst r
  obtain ⟨hLo,hHi⟩ := extrema_state_limit O l (Sy a) hL hU
  rw [saddle_state_height a ha] at hHi
  let z : ℝ×ℝ := (1+l,l)
  let w : ℝ×ℝ := (Sx a,Sy a)
  have hneq : z≠w := by
    intro h
    have h2 := congrArg Prod.snd h
    change l=Sy a at h2
    have hh : Sy b<Sy a := one_div_lt_one_div_of_lt (sub_pos.mpr ha) (by linarith)
    linarith
  obtain ⟨B,hF,he⟩ := endpoint_bounded_flow a b A ε ξ u hu
  have htraj := flow_compact_shift_limit B u he O.lo z hLo _
    (endpointK_compact a b ε ξ).isClosed (fun t=>(hu t).1)
  have htrajw := flow_compact_shift_limit B u he O.hi w hHi _
    (endpointK_compact a b ε ξ).isClosed (fun t=>(hu t).1)
  have hzDeriv (t : ℝ) : HasDerivAt (B.flow z) (normalField a b A (B.flow z t)) t := by
    rw [←hF _ (htraj t)]
    exact flow_deriv B z t
  have hwDeriv (t : ℝ) : HasDerivAt (B.flow w) (normalField a b A (B.flow w t)) t := by
    rw [←hF _ (htrajw t)]
    exact flow_deriv B w t
  have hnotw (T : ℝ) (hT : 0≤T) : B.flow z T≠w := by
    intro h
    have heq : normalField a b A (B.flow z T)=0 := by rw [h]; exact saddle_state_field_zero a b A ha
    have hh := normal_equilibrium_hit_const a b A (B.flow z) hzDeriv T heq 0
    rw [flow_zero,h] at hh
    exact hneq hh
  have hnotz (T : ℝ) (hT : 0≤T) : B.flow w T≠z := by
    intro h
    have heq : normalField a b A (B.flow w 0)=0 := by rw [flow_zero]; exact saddle_state_field_zero a b A ha
    have hh := normal_equilibrium_hit_const a b A (B.flow w) hwDeriv 0 heq T
    rw [flow_zero,h] at hh
    exact hneq hh
  let τa := fun n=>O.hi n-O.lo n
  let τd := fun n=>O.lo (n+1)-O.hi n
  have haLim : Tendsto τa atTop atTop := by
    apply flight_time_diverges_of_distinct_limit B u he O.lo τa z w
      (fun n=>sub_nonneg.mpr (le_of_lt (O.order1 n))) hLo _ hnotw
    convert hHi using 1
    funext n
    dsimp [τa]
    rw [show O.lo n+(O.hi n-O.lo n)=O.hi n by ring]
  have hsucc : Tendsto (fun n : ℕ=>n+1) atTop atTop :=
    tendsto_atTop_mono (fun n=>Nat.le_succ n) tendsto_id
  have hLo' := hLo.comp hsucc
  have hdLim : Tendsto τd atTop atTop := by
    apply flight_time_diverges_of_distinct_limit B u he O.hi τd w z
      (fun n=>sub_nonneg.mpr (le_of_lt (O.order2 n))) hHi _ hnotz
    convert hLo' using 1
    funext n
    dsimp [τd,Function.comp_def]
    rw [show O.hi n+(O.lo (n+1)-O.hi n)=O.lo (n+1) by ring]
  have hHpos (t : ℝ) (ht : 0≤t) : 0≤heightGap (B.flow z t) := by
    have hshift := flow_shift_limit B u he (fun n=>O.lo (n+1)) z hLo' t
    have hc : Continuous (fun z : ℝ×ℝ=>heightGap z) := by unfold heightGap; fun_prop
    have hh := hc.continuousAt.tendsto.comp hshift
    have hev : ∀ᶠ n in atTop, heightGap (u (O.lo (n+1)+t))∈Ici 0 := by
      have hlim := haLim.comp hsucc
      filter_upwards [hlim.eventually (eventually_ge_atTop (t+1))] with n hn
      have hq : O.lo (n+1)+t<O.hi (n+1) := by dsimp [τa,Function.comp_def] at hn; linarith
      rcases lt_or_eq_of_le ht with ht|ht
      · exact le_of_lt (O.asc (n+1) _ ⟨by linarith,hq⟩)
      · rw [←ht,add_zero,O.loAxis]
        first | exact mem_Ici.mpr le_rfl | exact mem_Iic.mpr le_rfl
    exact isClosed_Ici.mem_of_tendsto hh hev
  have hHneg (t : ℝ) (ht : t≤0) : heightGap (B.flow z t)≤0 := by
    have hshift := flow_shift_limit B u he (fun n=>O.lo (n+1)) z hLo' t
    have hc : Continuous (fun z : ℝ×ℝ=>heightGap z) := by unfold heightGap; fun_prop
    have hh := hc.continuousAt.tendsto.comp hshift
    have hev : ∀ᶠ n in atTop, heightGap (u (O.lo (n+1)+t))∈Iic 0 := by
      filter_upwards [hdLim.eventually (eventually_ge_atTop (1-t))] with n hn
      have hq : O.hi n<O.lo (n+1)+t := by dsimp [τd] at hn; linarith
      rcases lt_or_eq_of_le ht with ht|ht
      · exact le_of_lt (O.desc n _ ⟨hq,by linarith⟩)
      · rw [ht,add_zero,O.loAxis]
        first | exact mem_Ici.mpr le_rfl | exact mem_Iic.mpr le_rfl
    exact isClosed_Iic.mem_of_tendsto hh hev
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
  refine ⟨0,Or.inr ?_⟩
  change (B.flow z 0).2≠Sy a
  rw [flow_zero]
  exact ne_of_lt (hl.trans (one_div_lt_one_div_of_lt (sub_pos.mpr ha) (by linarith)))

#print axioms flight_time_diverges_of_distinct_limit
#print axioms oscillatory_endpoint_homoclinic
end
end SevenHomoclinic
