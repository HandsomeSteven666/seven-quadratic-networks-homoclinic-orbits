import EndpointFlow
import FlightBound
open scoped Topology
open Set Filter Metric
namespace SevenHomoclinic
noncomputable section

theorem cycle_from_endpoint_flow_return (a b A ε ξ : ℝ) (hε : 0<ε)
    (B : BoundedField) (z : ℝ×ℝ)
    (hF : ∀ x∈endpointK a b ε ξ,B.F x=normalField a b A x)
    (htraj : ∀ t,B.flow z t∈endpointK a b ε ξ) (P : ℝ) (hP : 0<P)
    (hper : B.flow z P=z) (hn : normalField a b A z≠0) : cycleExists a b A := by
  classical
  let p : PositivePeriodic a b A :=
    ⟨fun t=>(B.flow z t).1,fun t=>(B.flow z t).2,P,hP,
      fun t=>by change (B.flow z (t+P)).1=(B.flow z t).1; rw [add_comm,←flow_add,hper],
      fun t=>by change (B.flow z (t+P)).2=(B.flow z t).2; rw [add_comm,←flow_add,hper],
      fun t=>hε.trans_le (htraj t).1,fun t=>hε.trans_le (htraj t).2.2.1,
      fun t=>by have h := (flow_deriv B z t).fst; rw [hF _ (htraj t)] at h; exact h,
      fun t=>by have h := (flow_deriv B z t).snd; rw [hF _ (htraj t)] at h; exact h⟩
  refine ⟨p,?_⟩
  by_contra! he
  unfold NonconstantPeriodic at he
  push_neg at he
  have hx : (fun t=>(B.flow z t).1) = fun _=>z.1 := by
    funext t
    have hh := (he t).1
    change (B.flow z t).1=(B.flow z 0).1 at hh
    rwa [flow_zero] at hh
  have hy : (fun t=>(B.flow z t).2) = fun _=>z.2 := by
    funext t
    have hh := (he t).2
    change (B.flow z t).2=(B.flow z 0).2 at hh
    rwa [flow_zero] at hh
  have hf : f a b A z.1 z.2=0 := by
    have hh := p.dX 0
    change HasDerivAt (fun t=>(B.flow z t).1) (f a b A (B.flow z 0).1 (B.flow z 0).2) 0 at hh
    rw [hx,flow_zero] at hh
    exact hh.unique (hasDerivAt_const _ _)
  have hg : g z.1 z.2=0 := by
    have hh := p.dY 0
    change HasDerivAt (fun t=>(B.flow z t).2) (g (B.flow z 0).1 (B.flow z 0).2) 0 at hh
    rw [hy,flow_zero] at hh
    exact hh.unique (hasDerivAt_const _ _)
  exact hn (Prod.ext hf hg)

theorem min_axis_nonzero (a b A l : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (hl : l<Sy b) : normalField a b A (1+l,l)≠0 := by
  have hYeYs : Sy b<Sy a := one_div_lt_one_div_of_lt (sub_pos.mpr ha) (by linarith)
  have haxis : heightGap (1+l,l)=0 := by unfold heightGap; dsimp; ring
  have hf := (heightGap_on_axis a b A (1+l,l) haxis).2
  have hp : 0<1-(a-1)*l := by
    have hh := (lt_div_iff₀ (sub_pos.mpr ha)).mp (hl.trans hYeYs)
    linarith
  have hp' : 0<1-(b-1)*l := by
    have hh := (lt_div_iff₀ (sub_pos.mpr (ha.trans hb))).mp hl
    linarith
  intro he
  have hh := congrArg Prod.fst he
  change f a b A (1+l) l=0 at hh
  rw [hh] at hf
  exact (ne_of_gt (mul_pos (mul_pos hA hp) hp')) hf.symm

theorem osc_max_limit_saddle (a b A ε ξ : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (hε : 0<ε) (hξ : 0<ξ) (u : ℝ→(ℝ×ℝ)) (hu : regularEndpoint a b A ε ξ u)
    (hno : ¬cycleExists a b A) (O : Oscillation u (Sy b)) (l r : ℝ)
    (hl : l<Sy b) (hr : r≤Sy a)
    (hL : Tendsto (fun n=>(u (O.lo n)).2) atTop (𝓝 l))
    (hU : Tendsto (fun n=>(u (O.hi n)).2) atTop (𝓝 r)) : r=Sy a := by
  by_contra! hneq
  have hlt : r<Sy a := lt_of_le_of_ne hr hneq
  let cap := (r+Sy a)/2
  have hcap : cap<Sy a := by dsimp [cap]; linarith
  have hrc : r<cap := by dsimp [cap]; linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hU.eventually (Iio_mem_nhds hrc))
  have hasc (n : ℕ) (hn : N≤n) (t : ℝ) (ht : t∈Icc (O.lo n) (O.hi n)) :
      u t∈flightK a b ε ξ cap 1 := by
    have hmono : MonotoneOn (fun t=>(u t).2) (Icc (O.lo n) (O.hi n)) := by
      obtain ⟨C,hs,ht⟩ := actual_ascending_arc a b A ε ξ hε u hu _ _ (O.order1 n)
        (O.loAxis n) (O.hiAxis n) (O.asc n)
      have hh := C.mono.monotoneOn
      rwa [hs,ht] at hh
    have hY := hmono ht ⟨le_of_lt (O.order1 n),le_rfl⟩ ht.2
    have hH : 0≤heightGap (u t) := by
      rcases lt_or_eq_of_le ht.1 with hs|hs
      · rcases lt_or_eq_of_le ht.2 with ht|ht
        · exact le_of_lt (O.asc n t ⟨hs,ht⟩)
        · rw [ht,O.hiAxis]
      · rw [←hs,O.loAxis]
    exact ⟨(hu t).1,hY.trans (le_of_lt (hN n hn)),by simpa using hH⟩
  have hdesc (n : ℕ) (hn : N≤n) (t : ℝ) (ht : t∈Icc (O.hi n) (O.lo (n+1))) :
      u t∈flightK a b ε ξ cap (-1) := by
    have hmono : AntitoneOn (fun t=>(u t).2) (Icc (O.hi n) (O.lo (n+1))) := by
      obtain ⟨C,hs,ht⟩ := actual_descending_arc a b A ε ξ hε u hu _ _ (O.order2 n)
        (O.hiAxis n) (O.loAxis (n+1)) (O.desc n)
      have hh := C.mono.antitoneOn
      rwa [hs,ht] at hh
    have hY := hmono ⟨le_rfl,le_of_lt (O.order2 n)⟩ ht ht.1
    have hH : heightGap (u t)≤0 := by
      rcases lt_or_eq_of_le ht.1 with hs|hs
      · rcases lt_or_eq_of_le ht.2 with ht|ht
        · exact le_of_lt (O.desc n t ⟨hs,ht⟩)
        · rw [ht,O.loAxis]
      · rw [←hs,O.hiAxis]
    exact ⟨(hu t).1,hY.trans (le_of_lt (hN n hn)),by simpa using neg_nonneg.mpr hH⟩
  have hne1 : (flightK a b ε ξ cap 1).Nonempty :=
    ⟨u (O.lo N),hasc N le_rfl _ ⟨le_rfl,le_of_lt (O.order1 N)⟩⟩
  have hne2 : (flightK a b ε ξ cap (-1)).Nonempty :=
    ⟨u (O.hi N),hdesc N le_rfl _ ⟨le_rfl,le_of_lt (O.order2 N)⟩⟩
  obtain ⟨M1,hM1,hB1⟩ := flight_duration_bound a b A ε ξ cap 1 ha hb hA hε hξ hcap (Or.inl rfl) hne1
  obtain ⟨M2,hM2,hB2⟩ := flight_duration_bound a b A ε ξ cap (-1) ha hb hA hε hξ hcap (Or.inr rfl) hne2
  let τ := fun n=>O.lo (n+1)-O.lo n
  have hτUp (n : ℕ) (hn : N≤n) : τ n≤M1+M2 := by
    have h1 := hB1 u (fun t=>(hu t).2.1) _ _ (le_of_lt (O.order1 n)) (hasc n hn)
    have h2 := hB2 u (fun t=>(hu t).2.1) _ _ (le_of_lt (O.order2 n)) (hdesc n hn)
    dsimp [τ]
    linarith
  obtain ⟨B,hF,he⟩ := endpoint_bounded_flow a b A ε ξ u hu
  have hC0 : 0≤B.C := (norm_nonneg _).trans (B.bounded (u 0))
  have hτDown (n : ℕ) : ξ/(B.C+1)≤τ n := by
    have hLo := (hu (O.lo n)).1.2.2.2.2
    rw [axis_focus_distance b (ha.trans hb) _ (O.loAxis n),abs_of_neg (sub_neg.mpr (O.loBelow n))] at hLo
    have hUp := (hu (O.hi n)).1.2.2.2.2
    rw [axis_focus_distance b (ha.trans hb) _ (O.hiAxis n),abs_of_pos (sub_pos.mpr (O.hiAbove n))] at hUp
    have hd := flow_time_dist B (u 0) (O.hi n) (O.lo n)
    rw [←congrFun he (O.hi n),←congrFun he (O.lo n),abs_of_pos (sub_pos.mpr (O.order1 n))] at hd
    have hh : |(u (O.hi n)).2-(u (O.lo n)).2|≤dist (u (O.hi n)) (u (O.lo n)) := by
      rw [Prod.dist_eq,Real.dist_eq]
      exact le_max_right _ _
    rw [abs_of_pos (sub_pos.mpr ((O.loBelow n).trans (O.hiAbove n)))] at hh
    have hdt : O.hi n-O.lo n≤τ n := by dsimp [τ]; linarith [O.order2 n]
    have hm := mul_le_mul_of_nonneg_left hdt hC0
    apply (div_le_iff₀ (by linarith : 0<B.C+1)).mpr
    nlinarith [O.order1 n,O.order2 n]
  let lb := ξ/(B.C+1)
  have hlb : 0<lb := div_pos hξ (by linarith)
  have hIn (n : ℕ) : τ (n+N)∈Icc lb (M1+M2) :=
    ⟨hτDown _,hτUp _ (by omega)⟩
  obtain ⟨T,hT,φ,hφ,hτlim⟩ := isCompact_Icc.tendsto_subseq hIn
  let k := fun n=>φ n+N
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono (fun n=>Nat.le_add_right _ _) hφ.tendsto_atTop
  have hk1 : Tendsto (fun n=>k n+1) atTop atTop := tendsto_atTop_mono (fun n=>Nat.le_succ _) hk
  have hτlim' : Tendsto (fun n=>τ (k n)) atTop (𝓝 T) := hτlim
  obtain ⟨hloState,hhiState⟩ := extrema_state_limit O l r hL hU
  have hi0 := hloState.comp hk
  have hi1 := hloState.comp hk1
  let z : ℝ×ℝ := (1+l,l)
  have heReturn : B.flow z T=z := by
    apply flow_return_limit B u he (fun n=>O.lo (k n)) (fun n=>τ (k n)) z z T hi0 hτlim'
    convert hi1 using 1
    funext n
    dsimp [Function.comp_def,τ]
    rw [show O.lo (k n)+(O.lo (k n+1)-O.lo (k n))=O.lo (k n+1) by ring]
  have htraj := flow_compact_shift_limit B u he (fun n=>O.lo (k n)) z hi0 _
    (endpointK_compact a b ε ξ).isClosed (fun t=>(hu t).1)
  exact hno (cycle_from_endpoint_flow_return a b A ε ξ hε B z hF htraj T
    (hlb.trans_le hT.1) heReturn (min_axis_nonzero a b A l ha hb hA hl))

#print axioms cycle_from_endpoint_flow_return
#print axioms min_axis_nonzero
#print axioms osc_max_limit_saddle
end
end SevenHomoclinic
