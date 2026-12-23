import TrappedTrajectory
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

def tailClosure (u : ℝ→(ℝ×ℝ)) (n : ℕ) : Set (ℝ×ℝ) :=
  closure (u '' Ici (n:ℝ))

def omegaSet (u : ℝ→(ℝ×ℝ)) : Set (ℝ×ℝ) := ⋂ n : ℕ, tailClosure u n

theorem tails_subset {u : ℝ→(ℝ×ℝ)} {K : Set (ℝ×ℝ)}
    (hc : IsClosed K) (h : ∀ t≥0,u t∈K) (n : ℕ) : tailClosure u n ⊆ K := by
  apply closure_minimal _ hc
  rintro z ⟨t,ht,rfl⟩
  exact h t ((Nat.cast_nonneg n).trans ht)

theorem omega_compact_nonempty {u : ℝ→(ℝ×ℝ)} {K : Set (ℝ×ℝ)}
    (hK : IsCompact K) (h : ∀ t≥0,u t∈K) :
    IsCompact (omegaSet u) ∧ (omegaSet u).Nonempty ∧ omegaSet u⊆K := by
  have hclosed : ∀ n : ℕ, IsClosed (tailClosure u n) := fun n=>isClosed_closure
  have hs : omegaSet u⊆K := by
    intro z hz
    exact tails_subset hK.isClosed h 0 (mem_iInter.mp hz 0)
  refine ⟨hK.of_isClosed_subset (isClosed_iInter hclosed) hs,?_,hs⟩
  apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (tailClosure u) _ _ (hK.of_isClosed_subset (hclosed 0) (tails_subset hK.isClosed h 0)) hclosed
  · intro n
    apply closure_mono
    apply image_mono
    apply Ici_subset_Ici.mpr
    push_cast
    linarith
  · intro n
    exact ⟨u (n:ℝ),subset_closure ⟨(n:ℝ),mem_Ici.mpr le_rfl,rfl⟩⟩

theorem omega_of_tendsto {u : ℝ→(ℝ×ℝ)} {x : ℝ×ℝ} {t : ℕ→ℝ}
    (ht : Tendsto t atTop atTop) (hx : Tendsto (u ∘ t) atTop (𝓝 x)) :
    x∈omegaSet u := by
  apply mem_iInter.mpr
  intro n
  have hev : ∀ᶠ k in atTop, (u ∘ t) k ∈ tailClosure u n := by
    filter_upwards [ht.eventually (eventually_ge_atTop (n:ℝ))] with k hk
    exact subset_closure ⟨t k,hk,rfl⟩
  exact isClosed_closure.mem_of_tendsto hx hev

theorem omega_has_sequence {u : ℝ→(ℝ×ℝ)} {x : ℝ×ℝ} (hx : x∈omegaSet u) :
    ∃ t : ℕ→ℝ, Tendsto t atTop atTop ∧ Tendsto (u ∘ t) atTop (𝓝 x) := by
  classical
  have hex : ∀ n : ℕ, ∃ t : ℝ, (n:ℝ)≤t ∧ dist (u t) x < 1/((n:ℝ)+1) := by
    intro n
    have hcl : x∈closure (u '' Ici (n:ℝ)) := mem_iInter.mp hx n
    rw [Metric.mem_closure_iff] at hcl
    obtain ⟨z,hz,hd⟩ := hcl (1/((n:ℝ)+1)) (by positivity)
    obtain ⟨t,ht,rfl⟩ := hz
    exact ⟨t,ht,by rwa [dist_comm]⟩
  choose t ht hdist using hex
  refine ⟨t,tendsto_atTop_mono ht tendsto_natCast_atTop_atTop,?_⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  refine ⟨N,?_⟩
  intro n hn
  have hNn : (N:ℝ)≤n := Nat.cast_le.mpr hn
  have hpos : 0<(n:ℝ)+1 := by positivity
  have he : 1/((n:ℝ)+1)<ε := by
    apply (div_lt_iff₀ hpos).mpr
    have hh := (div_lt_iff₀ hε).mp hN
    nlinarith
  exact (hdist n).trans he

theorem trap_omega_nonempty {a b A : ℝ} (hb : 1<b) (T : CriticalTrap a b A) :
    ∃ u : ℝ→(ℝ×ℝ), (∀ t≥0,u t∈T.region ∧ HasDerivAt u (criticalVectorField a b A (u t)) t)
      ∧ IsCompact (omegaSet u) ∧ (omegaSet u).Nonempty
      ∧ ∀ z∈omegaSet u, criticalVectorField a b A z≠0 := by
  obtain ⟨z0,hz0⟩ := region_nonempty T
  obtain ⟨u,hu0,huc,hu⟩ := trapped_trajectory hb T z0 hz0
  obtain ⟨hc,hne,hs⟩ := omega_compact_nonempty (region_compact T) (fun t ht=>(hu t ht).1)
  exact ⟨u,hu,hc,hne,fun z hz=>criticalVectorField_nonzero hb T z (hs hz)⟩

#print axioms omega_compact_nonempty
#print axioms omega_of_tendsto
#print axioms omega_has_sequence
#print axioms trap_omega_nonempty
end
end SevenHomoclinic
