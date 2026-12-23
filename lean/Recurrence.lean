import OmegaFlow
import Mathlib.Order.Zorn
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

def invariantCompactFamily (B : BoundedField) (K : Set (ℝ×ℝ)) : Set (Set (ℝ×ℝ)) :=
  {S | S⊆K ∧ IsCompact S ∧ S.Nonempty ∧ ∀ x∈S, ∀ t, B.flow x t∈S}

theorem minimal_invariant_compact (B : BoundedField) (K : Set (ℝ×ℝ))
    (hK : IsCompact K) (hne : K.Nonempty) (hinv : ∀ x∈K,∀ t,B.flow x t∈K) :
    ∃ M, Minimal (·∈invariantCompactFamily B K) M := by
  have hKfam : K∈invariantCompactFamily B K := ⟨Subset.rfl,hK,hne,hinv⟩
  have hchainBound : ∀ c ⊆ invariantCompactFamily B K, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ lb∈invariantCompactFamily B K, ∀ s∈c,lb⊆s := by
    intro c hc hchain hcn
    haveI : Nonempty c := hcn.coe_sort
    let s := fun i : c => (i:Set (ℝ×ℝ))
    let lb := ⋂ i, s i
    have hdir : Directed (· ⊇ ·) s := by
      intro i j
      by_cases h : i=j
      · subst j
        exact ⟨i,Subset.rfl,Subset.rfl⟩
      · have h' : (i:Set (ℝ×ℝ))≠(j:Set (ℝ×ℝ)) := fun e=>h (Subtype.ext e)
        rcases hchain i.2 j.2 h' with hle|hle
        · exact ⟨i,Subset.rfl,hle⟩
        · exact ⟨j,hle,Subset.rfl⟩
    have hcompact : ∀ i : c, IsCompact (s i) := fun i=>(hc i.2).2.1
    have hnonempty : ∀ i : c, (s i).Nonempty := fun i=>(hc i.2).2.2.1
    have hclosed : ∀ i : c, IsClosed (s i) := fun i=>(hcompact i).isClosed
    have hLne : lb.Nonempty :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed s hdir hnonempty hcompact hclosed
    have hsK : lb⊆K := by
      obtain ⟨i,hi⟩ := hcn
      exact (iInter_subset s ⟨i,hi⟩).trans (hc hi).1
    have hcL : IsCompact lb := hK.of_isClosed_subset (isClosed_iInter hclosed) hsK
    have hinvL : ∀ x∈lb,∀ t,B.flow x t∈lb := by
      intro x hx t
      apply mem_iInter.mpr
      intro i
      exact (hc i.2).2.2.2 x (mem_iInter.mp hx i) t
    exact ⟨lb,⟨hsK,hcL,hLne,hinvL⟩,fun y hy=>iInter_subset s ⟨y,hy⟩⟩
  obtain ⟨M,-,hM⟩ := zorn_superset_nonempty (invariantCompactFamily B K) hchainBound K hKfam
  exact ⟨M,hM⟩

theorem minimal_orbit_recurrent (B : BoundedField) (K : Set (ℝ×ℝ))
    (hK : IsCompact K) (hne : K.Nonempty) (hinv : ∀ x∈K,∀ t,B.flow x t∈K) :
    ∃ x∈K, x∈omegaSet (B.flow x) := by
  obtain ⟨M,hM⟩ := minimal_invariant_compact B K hK hne hinv
  have hm := hM.1
  obtain ⟨x,hx⟩ := hm.2.2.1
  have htraj : ∀ t≥0,B.flow x t∈M := fun t _=>hm.2.2.2 x hx t
  obtain ⟨hc,hn,hs⟩ := omega_compact_nonempty hm.2.1 htraj
  have hsubK : omegaSet (B.flow x)⊆K := hs.trans hm.1
  have hfam : omegaSet (B.flow x)∈invariantCompactFamily B K :=
    ⟨hsubK,hc,hn,fun y hy t=>omega_flow_invariant B x y hy t⟩
  have he : M⊆omegaSet (B.flow x) := hM.2 hfam hs
  exact ⟨x,hm.1 hx,he hx⟩

theorem trap_recurrent_nonstationary {a b A : ℝ} (hb : 1<b) (T : CriticalTrap a b A) :
    ∃ u : ℝ→(ℝ×ℝ), u 0∈omegaSet u ∧
      ∀ t, u t∈T.region ∧ HasDerivAt u (criticalVectorField a b A (u t)) t ∧
        criticalVectorField a b A (u t)≠0 := by
  obtain ⟨B,K,hK,hne,hsub,hF,hinv⟩ := compact_invariant_equilibrium_free hb T
  obtain ⟨x,hx,hrec⟩ := minimal_orbit_recurrent B K hK hne hinv
  refine ⟨B.flow x,by rwa [flow_zero],?_⟩
  intro t
  have ht := hinv x hx t
  obtain ⟨he,hn⟩ := hF (B.flow x t) ht
  exact ⟨hsub ht,by rw [←he]; exact flow_deriv B x t,by rwa [←he]⟩

#print axioms minimal_invariant_compact
#print axioms minimal_orbit_recurrent
#print axioms trap_recurrent_nonstationary
end
end SevenHomoclinic
