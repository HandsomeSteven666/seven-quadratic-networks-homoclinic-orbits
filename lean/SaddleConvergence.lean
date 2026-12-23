import EndpointOrbit
open scoped Topology
open Set Filter Metric
namespace SevenHomoclinic
noncomputable section

theorem omega_singleton_tendsto (u : ℝ→(ℝ×ℝ)) (K : Set (ℝ×ℝ)) (hK : IsCompact K)
    (hu : ∀ t≥0,u t∈K) (z : ℝ×ℝ) (homega : ∀ x∈omegaSet u,x=z) :
    Tendsto u atTop (𝓝 z) := by
  classical
  rw [Metric.tendsto_atTop]
  by_contra! h
  obtain ⟨ε,hε,hbad⟩ := h
  choose t ht hdist using (fun n : ℕ=>hbad (n:ℝ))
  have htTop : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  obtain ⟨x,hx,φ,hφ,hlim⟩ := hK.tendsto_subseq (fun n=>hu (t n) ((Nat.cast_nonneg n).trans (ht n)))
  have htφ : Tendsto (t ∘ φ) atTop atTop := htTop.comp hφ.tendsto_atTop
  have hxo : x∈omegaSet u := omega_of_tendsto htφ hlim
  have he := homega x hxo
  subst x
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  exact (not_lt_of_ge (hdist (φ N))) (hN N le_rfl)

theorem saddle_limit_forward_signed (a b A ε ξ c : ℝ) (hc0 : c≠0) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (hε : 0<ε) (hξ : 0<ξ) (B : BoundedField) (z0 : ℝ×ℝ)
    (hF : ∀ z∈endpointK a b ε ξ,B.F z=c • normalField a b A z)
    (htraj : ∀ t≥0,B.flow z0 t∈endpointK a b ε ξ)
    (L : ℝ) (hL : Tendsto (fun t=>(B.flow z0 t).2) atTop (𝓝 L)) :
    Tendsto (B.flow z0) atTop (𝓝 (Sx a,Sy a)) := by
  let K := endpointK a b ε ξ
  have hK := endpointK_compact a b ε ξ
  obtain ⟨hc,hne,hsub⟩ := omega_compact_nonempty hK htraj
  have hY (x : ℝ×ℝ) (hx : x∈omegaSet (B.flow z0)) : x.2=L := by
    obtain ⟨t,ht,hxlim⟩ := omega_has_sequence hx
    have h1 := continuous_snd.continuousAt.tendsto.comp hxlim
    have h2 := hL.comp ht
    exact tendsto_nhds_unique h1 h2
  have hEq : ∀ x∈omegaSet (B.flow z0),x=(Sx a,Sy a) := by
    intro x hx
    have hInv (t : ℝ) := omega_flow_invariant B z0 x hx t
    have hYConst : (fun t=>(B.flow x t).2) = fun _=>L := funext (fun t=>hY _ (hInv t))
    have hg0 (t : ℝ) : g (B.flow x t).1 (B.flow x t).2=0 := by
      have hd := (flow_deriv B x t).snd
      change HasDerivAt (fun t=>(B.flow x t).2) (B.F (B.flow x t)).2 t at hd
      rw [hYConst,hF _ (hsub (hInv t))] at hd
      have hh := hd.unique (hasDerivAt_const _ _)
      exact (mul_eq_zero.mp hh).resolve_left hc0
    have hXConst : (fun t=>(B.flow x t).1) = fun _=>1+L := by
      funext t
      have hh := hg0 t
      unfold g at hh
      have hpos : 0<(B.flow x t).2 := hε.trans_le (hsub (hInv t)).2.2.1
      have he := (mul_eq_zero.mp hh).resolve_left (ne_of_gt hpos)
      rw [hY _ (hInv t)] at he
      linarith
    have hf0 (t : ℝ) : f a b A (B.flow x t).1 (B.flow x t).2=0 := by
      have hd := (flow_deriv B x t).fst
      change HasDerivAt (fun t=>(B.flow x t).1) (B.F (B.flow x t)).1 t at hd
      rw [hXConst,hF _ (hsub (hInv t))] at hd
      have hh := hd.unique (hasDerivAt_const _ _)
      exact (mul_eq_zero.mp hh).resolve_left hc0
    have hf := hf0 0
    have hg := hg0 0
    rw [flow_zero] at hf hg
    have hpos : 0<x.2 := hε.trans_le (hsub hx).2.2.1
    rcases (equilibria a b A _ _ ha hb hA hpos).mp ⟨hf,hg⟩ with h|h
    · exact Prod.ext h.1 h.2
    · have hh := (hsub hx).2.2.2.2
      unfold focusPair at hh
      rw [h.1,h.2,sub_self,sub_self,sub_zero] at hh
      change ξ≤‖(0:ℝ×ℝ)‖ at hh
      rw [norm_zero] at hh
      linarith
  exact omega_singleton_tendsto (B.flow z0) K hK htraj (Sx a,Sy a) hEq

#print axioms omega_singleton_tendsto
#print axioms saddle_limit_forward_signed
end
end SevenHomoclinic
