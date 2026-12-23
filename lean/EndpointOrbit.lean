import EndpointLimit
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem normal_equilibrium_hit_const (a b A : ℝ) (u : ℝ→(ℝ×ℝ))
    (hu : ∀ t,HasDerivAt u (normalField a b A (u t)) t)
    (t0 : ℝ) (h0 : normalField a b A (u t0)=0) :
    ∀ t,u t=u t0 := by
  have h := global_solution_unique (normalField a b A) (normalField_C1 a b A)
    u (fun _=>u t0) hu (fun t=>by rw [h0]; exact hasDerivAt_const t _) t0 rfl
  exact fun t=>congrFun h t

theorem normal_pair_return (a b A : ℝ) (u : ℝ→(ℝ×ℝ))
    (hu : ∀ t,HasDerivAt u (normalField a b A (u t)) t)
    (s t : ℝ) (he : u s=u t) : Function.Periodic u (t-s) := by
  have hdu (r : ℝ) : HasDerivAt (fun q=>u (q+(t-s))) (normalField a b A (u (r+(t-s)))) r := by
    have hh : HasDerivAt (fun q : ℝ=>q+(t-s)) 1 r := (hasDerivAt_id r).add_const _
    simpa [Function.comp_def] using (hu (r+(t-s))).scomp r hh
  have h0 : u s=(fun q=>u (q+(t-s))) s := by
    dsimp
    rw [show s+(t-s)=t by ring,←he]
  have h := global_solution_unique (normalField a b A) (normalField_C1 a b A)
    u (fun q=>u (q+(t-s))) hu hdu s h0
  exact fun r=>(congrFun h r).symm

theorem endpoint_limit_regular (a b Astar : ℝ) (ha : 1<a) (hb : a<b) (he : EndpointData a b Astar) :
    ∃ ε>0, ∃ ξ>0, ∃ u : ℝ→(ℝ×ℝ), (u 0).2=Sy b ∧ Function.Injective u ∧
      ∀ t, u t∈endpointK a b ε ξ ∧
        HasDerivAt u (normalField a b Astar (u t)) t ∧ normalField a b Astar (u t)≠0 := by
  classical
  obtain ⟨ε,hε,ξ,hξ,u,huY,hu⟩ := compact_endpoint_limit a b Astar ha hb he
  have hA : 0<Astar := (one_div_pos.mpr (sub_pos.mpr hb)).trans he.1
  have hYeYs : Sy b<Sy a := one_div_lt_one_div_of_lt (sub_pos.mpr ha) (by linarith)
  have hd (t : ℝ) := (hu t).2
  have hno0 : normalField a b Astar (u 0)≠0 := by
    intro h0
    have hF := congrArg Prod.fst h0
    have hG := congrArg Prod.snd h0
    change f a b Astar (u 0).1 (u 0).2=0 at hF
    change g (u 0).1 (u 0).2=0 at hG
    have hpos : 0<(u 0).2 := hε.trans_le (hu 0).1.2.2.1
    rcases (equilibria a b Astar _ _ ha hb hA hpos).mp ⟨hF,hG⟩ with h|h
    · linarith [h.2,huY]
    · have hξ0 := (hu 0).1.2.2.2.2
      unfold focusPair at hξ0
      rw [h.1,h.2,sub_self,sub_self,sub_zero] at hξ0
      change ξ≤‖(0:ℝ×ℝ)‖ at hξ0
      rw [norm_zero] at hξ0
      linarith
  have hnon (t : ℝ) : normalField a b Astar (u t)≠0 := by
    intro h
    have hh := normal_equilibrium_hit_const a b Astar u hd t h 0
    rw [hh] at hno0
    exact hno0 h
  have hnoper (P : ℝ) (hP : 0<P) : ¬Function.Periodic u P := by
    intro hp
    let p : PositivePeriodic a b Astar :=
      ⟨fun t=>(u t).1,fun t=>(u t).2,P,hP,
      fun t=>congrArg Prod.fst (hp t),fun t=>congrArg Prod.snd (hp t),
      fun t=>hε.trans_le (hu t).1.1,fun t=>hε.trans_le (hu t).1.2.2.1,
      fun t=>(hd t).fst,fun t=>(hd t).snd⟩
    apply he.2.2.2.1
    refine ⟨p,?_⟩
    classical
    by_contra! h
    unfold NonconstantPeriodic at h
    push_neg at h
    have hx : (fun t=>(u t).1) = fun _=>(u 0).1 := funext (fun t=>(h t).1)
    have hy : (fun t=>(u t).2) = fun _=>(u 0).2 := funext (fun t=>(h t).2)
    have hf : f a b Astar (u 0).1 (u 0).2=0 := by
      have hh := p.dX 0
      change HasDerivAt (fun t=>(u t).1) _ 0 at hh
      rw [hx] at hh
      exact hh.unique (hasDerivAt_const _ _)
    have hg : g (u 0).1 (u 0).2=0 := by
      have hh := p.dY 0
      change HasDerivAt (fun t=>(u t).2) _ 0 at hh
      rw [hy] at hh
      exact hh.unique (hasDerivAt_const _ _)
    exact hno0 (Prod.ext hf hg)
  have hinj : Function.Injective u := by
    intro s t he
    by_contra! hst
    rcases lt_or_gt_of_ne hst with h|h
    · exact hnoper (t-s) (sub_pos.mpr h) (normal_pair_return a b Astar u hd s t he)
    · exact hnoper (s-t) (sub_pos.mpr h) (normal_pair_return a b Astar u hd t s he.symm)
  exact ⟨ε,hε,ξ,hξ,u,huY,hinj,fun t=>⟨(hu t).1,(hu t).2,hnon t⟩⟩

#print axioms normal_equilibrium_hit_const
#print axioms normal_pair_return
#print axioms endpoint_limit_regular
end
end SevenHomoclinic
