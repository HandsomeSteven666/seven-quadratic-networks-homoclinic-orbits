import ReverseMax
import HomoclinicGap
open scoped Topology
open Set Filter Metric
namespace SevenHomoclinic
noncomputable section

theorem reverse_oscillation_homoclinic (a b A ε ξ : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (hε : 0<ε) (hξ : 0<ξ) (u : ℝ→(ℝ×ℝ)) (hu : regularEndpoint a b A ε ξ u)
    (hinj : Function.Injective u) (hno : ¬cycleExists a b A)
    (O : Oscillation (reversedReflect u) (Sy b)) :
    Nonempty (PositiveHomoclinic (f a b A) g (Sx a) (Sy a)) := by
  obtain ⟨l,r,hl0,hl1,hr0,hr1,hL,hU⟩ := reverse_extrema_limits a b A ε ξ ha hb hA hε u hu hinj O
  have hl : l<Sy b := by linarith
  have hr := reverse_max_limit_saddle a b A ε ξ ha hb hA hε hξ u hu hno O l r hl hr1 hL hU
  subst r
  obtain ⟨hLo,hHi⟩ := reverse_extrema_state_limit O l (Sy a) hL hU
  rw [saddle_state_height a ha] at hHi
  let z : ℝ×ℝ := (1+l,l)
  let w : ℝ×ℝ := (Sx a,Sy a)
  have hneq : z≠w := by
    intro h
    have h2 := congrArg Prod.snd h
    change l=Sy a at h2
    have hh : Sy b<Sy a := one_div_lt_one_div_of_lt (sub_pos.mpr ha) (by linarith)
    linarith
  let v := fun t : ℝ=>u (-t)
  obtain ⟨B,hF,he⟩ := endpoint_bounded_flow a b A ε ξ u hu
  let D := B.reverse
  have hv : v=D.flow (v 0) := by simpa [v,D] using reverse_flow_rep B u he
  have htraj := flow_compact_shift_limit D v hv O.lo z hLo _
    (endpointK_compact a b ε ξ).isClosed (fun t=>(hu (-t)).1)
  have htrajw := flow_compact_shift_limit D v hv O.hi w hHi _
    (endpointK_compact a b ε ξ).isClosed (fun t=>(hu (-t)).1)
  have htrajB (t : ℝ) : B.flow z t∈endpointK a b ε ξ := by
    simpa [D,flow_reverse] using htraj (-t)
  have htrajwB (t : ℝ) : B.flow w t∈endpointK a b ε ξ := by
    simpa [D,flow_reverse] using htrajw (-t)
  have hzDeriv (t : ℝ) : HasDerivAt (B.flow z) (normalField a b A (B.flow z t)) t := by
    rw [←hF _ (htrajB t)]
    exact flow_deriv B z t
  have hwDeriv (t : ℝ) : HasDerivAt (B.flow w) (normalField a b A (B.flow w t)) t := by
    rw [←hF _ (htrajwB t)]
    exact flow_deriv B w t
  have hnotw (T : ℝ) (hT : 0≤T) : D.flow z T≠w := by
    intro h
    change B.reverse.flow z T=w at h
    rw [flow_reverse] at h
    have heq : normalField a b A (B.flow z (-T))=0 := by rw [h]; exact saddle_state_field_zero a b A ha
    have hh := normal_equilibrium_hit_const a b A (B.flow z) hzDeriv (-T) heq 0
    rw [flow_zero,h] at hh
    exact hneq hh
  have hnotz (T : ℝ) (hT : 0≤T) : D.flow w T≠z := by
    intro h
    change B.reverse.flow w T=z at h
    rw [flow_reverse] at h
    have heq : normalField a b A (B.flow w 0)=0 := by rw [flow_zero]; exact saddle_state_field_zero a b A ha
    have hh := normal_equilibrium_hit_const a b A (B.flow w) hwDeriv 0 heq (-T)
    rw [flow_zero,h] at hh
    exact hneq hh
  let τa := fun n=>O.hi n-O.lo n
  let τd := fun n=>O.lo (n+1)-O.hi n
  have haLim : Tendsto τa atTop atTop := by
    apply flight_time_diverges_of_distinct_limit D v hv O.lo τa z w
      (fun n=>sub_nonneg.mpr (le_of_lt (O.order1 n))) hLo _ hnotw
    convert hHi using 1
    funext n
    dsimp [τa,v]
    rw [show O.lo n+(O.hi n-O.lo n)=O.hi n by ring]
  have hsucc : Tendsto (fun n : ℕ=>n+1) atTop atTop :=
    tendsto_atTop_mono (fun n=>Nat.le_succ n) tendsto_id
  have hLo' := hLo.comp hsucc
  have hdLim : Tendsto τd atTop atTop := by
    apply flight_time_diverges_of_distinct_limit D v hv O.hi τd w z
      (fun n=>sub_nonneg.mpr (le_of_lt (O.order2 n))) hHi _ hnotz
    convert hLo' using 1
    funext n
    dsimp [τd,Function.comp_def,v]
    rw [show O.hi n+(O.lo (n+1)-O.hi n)=O.lo (n+1) by ring]
  have hHnegD (t : ℝ) (ht : 0≤t) : heightGap (D.flow z t)≤0 := by
    have hshift := flow_shift_limit D v hv (fun n=>O.lo (n+1)) z hLo' t
    have hc : Continuous (fun z : ℝ×ℝ=>heightGap z) := by unfold heightGap; fun_prop
    have hh := hc.continuousAt.tendsto.comp hshift
    have hev : ∀ᶠ n in atTop, heightGap (v (O.lo (n+1)+t))∈Iic 0 := by
      have hlim := haLim.comp hsucc
      filter_upwards [hlim.eventually (eventually_ge_atTop (t+1))] with n hn
      have hq : O.lo (n+1)+t<O.hi (n+1) := by dsimp [τa,Function.comp_def] at hn; linarith
      rcases lt_or_eq_of_le ht with ht|ht
      · have hp := O.asc (n+1) _ ⟨by linarith,hq⟩
        unfold reversedReflect at hp
        rw [reflect_gap] at hp
        exact le_of_lt (neg_pos.mp hp)
      · rw [←ht,add_zero]
        change heightGap (u (-O.lo (n+1)))≤0
        rw [reverse_axis _ (O.loAxis (n+1))]
    exact isClosed_Iic.mem_of_tendsto hh hev
  have hHposD (t : ℝ) (ht : t≤0) : 0≤heightGap (D.flow z t) := by
    have hshift := flow_shift_limit D v hv (fun n=>O.lo (n+1)) z hLo' t
    have hc : Continuous (fun z : ℝ×ℝ=>heightGap z) := by unfold heightGap; fun_prop
    have hh := hc.continuousAt.tendsto.comp hshift
    have hev : ∀ᶠ n in atTop, heightGap (v (O.lo (n+1)+t))∈Ici 0 := by
      filter_upwards [hdLim.eventually (eventually_ge_atTop (1-t))] with n hn
      have hq : O.hi n<O.lo (n+1)+t := by dsimp [τd] at hn; linarith
      rcases lt_or_eq_of_le ht with ht|ht
      · have hp := O.desc n _ ⟨hq,by linarith⟩
        unfold reversedReflect at hp
        rw [reflect_gap] at hp
        exact le_of_lt (neg_lt_zero.mp hp)
      · rw [ht,add_zero]
        change 0≤heightGap (u (-O.lo (n+1)))
        rw [reverse_axis _ (O.loAxis (n+1))]
    exact isClosed_Ici.mem_of_tendsto hh hev
  have hHpos (t : ℝ) (ht : 0≤t) : 0≤heightGap (B.flow z t) := by
    simpa [D,flow_reverse] using hHposD (-t) (neg_nonpos.mpr ht)
  have hHneg (t : ℝ) (ht : t≤0) : heightGap (B.flow z t)≤0 := by
    simpa [D,flow_reverse] using hHnegD (-t) (neg_nonneg.mpr ht)
  exact homoclinic_from_gap_tails a b A ε ξ ha hb hA hε hξ B z hF htrajB hneq hHpos hHneg

#print axioms reverse_oscillation_homoclinic
end
end SevenHomoclinic
