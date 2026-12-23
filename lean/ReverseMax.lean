import ReverseLimits
open scoped Topology
open Set Filter Metric
namespace SevenHomoclinic
noncomputable section

theorem reverse_flow_rep (B : BoundedField) (u : ℝ→(ℝ×ℝ)) (he : u=B.flow (u 0)) :
    (fun t=>u (-t))=B.reverse.flow (u 0) := by
  funext t
  rw [flow_reverse,←congrFun he (-t)]

theorem reverse_return_period (B : BoundedField) (z : ℝ×ℝ) (T : ℝ)
    (h : B.reverse.flow z T=z) : B.flow z T=z := by
  rw [flow_reverse] at h
  have hh := flow_add B z (-T) T
  rw [h,neg_add_cancel,flow_zero] at hh
  exact hh

theorem reverse_max_limit_saddle (a b A ε ξ : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (hε : 0<ε) (hξ : 0<ξ) (u : ℝ→(ℝ×ℝ)) (hu : regularEndpoint a b A ε ξ u)
    (hno : ¬cycleExists a b A) (O : Oscillation (reversedReflect u) (Sy b)) (l r : ℝ)
    (hl : l<Sy b) (hr : r≤Sy a)
    (hL : Tendsto (fun n=>(u (-O.lo n)).2) atTop (𝓝 l))
    (hU : Tendsto (fun n=>(u (-O.hi n)).2) atTop (𝓝 r)) : r=Sy a := by
  by_contra! hneq
  have hlt : r<Sy a := lt_of_le_of_ne hr hneq
  let cap := (r+Sy a)/2
  have hcap : cap<Sy a := by dsimp [cap]; linarith
  have hrc : r<cap := by dsimp [cap]; linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hU.eventually (Iio_mem_nhds hrc))
  let v := fun t : ℝ=>u (-t)
  have hR := restoring_reverse (restoring_endpoint a b A ε ξ ha hb hA hε u hu)
  have hasc (n : ℕ) (hn : N≤n) (t : ℝ) (ht : t∈Icc (O.lo n) (O.hi n)) :
      v t∈flightK a b ε ξ cap (-1) := by
    have hmono : MonotoneOn (fun t=>(v t).2) (Icc (O.lo n) (O.hi n)) := by
      obtain ⟨C,hs,ht⟩ := restoring_ascending hR _ _ (O.order1 n)
        (O.loAxis n) (O.hiAxis n) (O.asc n)
      have hh := C.mono.monotoneOn
      rw [hs,ht] at hh
      exact hh
    have hY := hmono ht ⟨le_of_lt (O.order1 n),le_rfl⟩ ht.2
    have hH : 0≤heightGap (reversedReflect u t) := by
      rcases lt_or_eq_of_le ht.1 with hs|hs
      · rcases lt_or_eq_of_le ht.2 with ht|ht
        · exact le_of_lt (O.asc n t ⟨hs,ht⟩)
        · rw [ht,O.hiAxis]
      · rw [←hs,O.loAxis]
    unfold reversedReflect at hH
    rw [reflect_gap] at hH
    exact ⟨(hu (-t)).1,hY.trans (le_of_lt (hN n hn)),by simpa [v] using hH⟩
  have hdesc (n : ℕ) (hn : N≤n) (t : ℝ) (ht : t∈Icc (O.hi n) (O.lo (n+1))) :
      v t∈flightK a b ε ξ cap 1 := by
    have hmono : AntitoneOn (fun t=>(v t).2) (Icc (O.hi n) (O.lo (n+1))) := by
      obtain ⟨C,hs,ht⟩ := restoring_descending hR _ _ (O.order2 n)
        (O.hiAxis n) (O.loAxis (n+1)) (O.desc n)
      have hh := C.mono.antitoneOn
      rw [hs,ht] at hh
      exact hh
    have hY := hmono ⟨le_rfl,le_of_lt (O.order2 n)⟩ ht ht.1
    have hH : heightGap (reversedReflect u t)≤0 := by
      rcases lt_or_eq_of_le ht.1 with hs|hs
      · rcases lt_or_eq_of_le ht.2 with ht|ht
        · exact le_of_lt (O.desc n t ⟨hs,ht⟩)
        · rw [ht,O.loAxis]
      · rw [←hs,O.hiAxis]
    unfold reversedReflect at hH
    rw [reflect_gap] at hH
    exact ⟨(hu (-t)).1,hY.trans (le_of_lt (hN n hn)),by simpa [v] using hH⟩
  have hne1 : (flightK a b ε ξ cap (-1)).Nonempty :=
    ⟨v (O.lo N),hasc N le_rfl _ ⟨le_rfl,le_of_lt (O.order1 N)⟩⟩
  have hne2 : (flightK a b ε ξ cap 1).Nonempty :=
    ⟨v (O.hi N),hdesc N le_rfl _ ⟨le_rfl,le_of_lt (O.order2 N)⟩⟩
  obtain ⟨M1,hM1,hB1⟩ := flight_duration_bound a b A ε ξ cap (-1) ha hb hA hε hξ hcap (Or.inr rfl) hne1
  obtain ⟨M2,hM2,hB2⟩ := flight_duration_bound a b A ε ξ cap 1 ha hb hA hε hξ hcap (Or.inl rfl) hne2
  let τ := fun n=>O.lo (n+1)-O.lo n
  have hτUp (n : ℕ) (hn : N≤n) : τ n≤M1+M2 := by
    have h1 := hB1 u (fun t=>(hu t).2.1) (-O.hi n) (-O.lo n)
      (neg_le_neg (le_of_lt (O.order1 n))) (fun t ht=>by
        have hh := hasc n hn (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
        simpa [v] using hh)
    have h2 := hB2 u (fun t=>(hu t).2.1) (-O.lo (n+1)) (-O.hi n)
      (neg_le_neg (le_of_lt (O.order2 n))) (fun t ht=>by
        have hh := hdesc n hn (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
        simpa [v] using hh)
    dsimp [τ]
    linarith
  obtain ⟨B,hF,he⟩ := endpoint_bounded_flow a b A ε ξ u hu
  let D := B.reverse
  have hv : v=D.flow (v 0) := by simpa [v,D] using reverse_flow_rep B u he
  have hC0 : 0≤D.C := (norm_nonneg _).trans (D.bounded (v 0))
  have hτDown (n : ℕ) : ξ/(D.C+1)≤τ n := by
    have hLo := (hu (-O.lo n)).1.2.2.2.2
    have hUlo : (u (-O.lo n)).2<Sy b := O.loBelow n
    rw [axis_focus_distance b (ha.trans hb) _ (reverse_axis _ (O.loAxis n)),abs_of_neg (sub_neg.mpr hUlo)] at hLo
    have hUp := (hu (-O.hi n)).1.2.2.2.2
    have hUhi : Sy b<(u (-O.hi n)).2 := O.hiAbove n
    rw [axis_focus_distance b (ha.trans hb) _ (reverse_axis _ (O.hiAxis n)),abs_of_pos (sub_pos.mpr hUhi)] at hUp
    have hd := flow_time_dist D (v 0) (O.hi n) (O.lo n)
    rw [←congrFun hv (O.hi n),←congrFun hv (O.lo n),abs_of_pos (sub_pos.mpr (O.order1 n))] at hd
    have hh : |(v (O.hi n)).2-(v (O.lo n)).2|≤dist (v (O.hi n)) (v (O.lo n)) := by
      rw [Prod.dist_eq,Real.dist_eq]
      exact le_max_right _ _
    rw [abs_of_pos (sub_pos.mpr (hUlo.trans hUhi))] at hh
    have hdt : O.hi n-O.lo n≤τ n := by dsimp [τ]; linarith [O.order2 n]
    have hm := mul_le_mul_of_nonneg_left hdt hC0
    apply (div_le_iff₀ (by linarith : 0<D.C+1)).mpr
    dsimp [v] at hd hh
    nlinarith [O.order1 n,O.order2 n]
  let lb := ξ/(D.C+1)
  have hlb : 0<lb := div_pos hξ (by linarith)
  have hIn (n : ℕ) : τ (n+N)∈Icc lb (M1+M2) :=
    ⟨hτDown _,hτUp _ (by omega)⟩
  obtain ⟨T,hT,φ,hφ,hτlim⟩ := isCompact_Icc.tendsto_subseq hIn
  let k := fun n=>φ n+N
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono (fun n=>Nat.le_add_right _ _) hφ.tendsto_atTop
  have hk1 : Tendsto (fun n=>k n+1) atTop atTop := tendsto_atTop_mono (fun n=>Nat.le_succ _) hk
  have hτlim' : Tendsto (fun n=>τ (k n)) atTop (𝓝 T) := hτlim
  obtain ⟨hloState,hhiState⟩ := reverse_extrema_state_limit O l r hL hU
  have hi0 := hloState.comp hk
  have hi1 := hloState.comp hk1
  let z : ℝ×ℝ := (1+l,l)
  have heReturn : D.flow z T=z := by
    apply flow_return_limit D v hv (fun n=>O.lo (k n)) (fun n=>τ (k n)) z z T hi0 hτlim'
    convert hi1 using 1
    funext n
    dsimp [Function.comp_def,τ]
    rw [show O.lo (k n)+(O.lo (k n+1)-O.lo (k n))=O.lo (k n+1) by ring]
  have htraj := flow_compact_shift_limit D v hv (fun n=>O.lo (k n)) z hi0 _
    (endpointK_compact a b ε ξ).isClosed (fun t=>(hu (-t)).1)
  have htr (t : ℝ) : B.flow z t∈endpointK a b ε ξ := by
    have hh := htraj (-t)
    simpa [D,flow_reverse] using hh
  exact hno (cycle_from_endpoint_flow_return a b A ε ξ hε B z hF htr T
    (hlb.trans_le hT.1) (reverse_return_period B z T heReturn) (min_axis_nonzero a b A l ha hb hA hl))

#print axioms reverse_max_limit_saddle
end
end SevenHomoclinic
