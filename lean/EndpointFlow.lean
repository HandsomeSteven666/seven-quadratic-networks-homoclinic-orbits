import ExtremaLimits
import Remaining
open scoped Topology
open Set Filter Metric
namespace SevenHomoclinic
noncomputable section

theorem endpoint_bounded_flow (a b A ε ξ : ℝ) (u : ℝ→(ℝ×ℝ))
    (hu : regularEndpoint a b A ε ξ u) :
    ∃ B : BoundedField, (∀ z∈endpointK a b ε ξ,B.F z=normalField a b A z) ∧
      u=B.flow (u 0) := by
  let K := endpointK a b ε ξ
  have hK := endpointK_compact a b ε ξ
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:ℝ×ℝ)
  let R' := max 1 R
  have hRp : 0<R' := (by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _)
  have hKR (z : ℝ×ℝ) (hz : z∈K) : ‖z‖≤R' := by
    have hh := hR hz
    rw [Metric.mem_closedBall,dist_zero_right] at hh
    exact hh.trans (le_max_right _ _)
  obtain ⟨G,L,C,hL,hC,hGF⟩ := bounded_cutoff_field (normalField a b A) (normalField_C1 a b A) R' hRp
  let B : BoundedField := ⟨G,L,C,hL,hC⟩
  have hF (z : ℝ×ℝ) (hz : z∈K) : B.F z=normalField a b A z := hGF _ (hKR _ hz)
  have he : u=B.flow (u 0) := by
    apply flow_unique B u (B.flow (u 0))
    · intro t
      rw [hF _ (hu t).1]
      exact (hu t).2.1
    · exact flow_deriv B _
    · simp [flow_zero]
  exact ⟨B,hF,he⟩

theorem flow_shift (B : BoundedField) (u : ℝ→(ℝ×ℝ)) (he : u=B.flow (u 0)) (s t : ℝ) :
    u (s+t)=B.flow (u s) t := by
  have hs := congrFun he s
  rw [hs,flow_add]
  exact congrFun he (s+t)

theorem flow_shift_limit (B : BoundedField) (u : ℝ→(ℝ×ℝ)) (he : u=B.flow (u 0))
    (s : ℕ→ℝ) (z : ℝ×ℝ) (hlim : Tendsto (fun n=>u (s n)) atTop (𝓝 z)) (t : ℝ) :
    Tendsto (fun n=>u (s n+t)) atTop (𝓝 (B.flow z t)) := by
  have hh := (flow_continuous_init_all B t).continuousAt.tendsto.comp hlim
  convert hh using 1
  funext n
  exact flow_shift B u he (s n) t

theorem flow_compact_shift_limit (B : BoundedField) (u : ℝ→(ℝ×ℝ)) (he : u=B.flow (u 0))
    (s : ℕ→ℝ) (z : ℝ×ℝ) (hlim : Tendsto (fun n=>u (s n)) atTop (𝓝 z))
    (K : Set (ℝ×ℝ)) (hK : IsClosed K) (hu : ∀ t,u t∈K) :
    ∀ t,B.flow z t∈K := fun t=>hK.mem_of_tendsto (flow_shift_limit B u he s z hlim t)
      (Eventually.of_forall fun n=>hu (s n+t))

theorem extrema_state_limit {u : ℝ→(ℝ×ℝ)} {m : ℝ} (O : Oscillation u m)
    (l r : ℝ) (hL : Tendsto (fun n=>(u (O.lo n)).2) atTop (𝓝 l))
    (hU : Tendsto (fun n=>(u (O.hi n)).2) atTop (𝓝 r)) :
    Tendsto (fun n=>u (O.lo n)) atTop (𝓝 (1+l,l)) ∧
      Tendsto (fun n=>u (O.hi n)) atTop (𝓝 (1+r,r)) := by
  have h1 (n : ℕ) : (u (O.lo n)).1=1+(u (O.lo n)).2 := by
    have hh := O.loAxis n
    unfold heightGap at hh
    linarith
  have h2 (n : ℕ) : (u (O.hi n)).1=1+(u (O.hi n)).2 := by
    have hh := O.hiAxis n
    unfold heightGap at hh
    linarith
  constructor
  · have hh := (hL.const_add 1).prodMk_nhds hL
    convert hh using 1
    funext n
    exact Prod.ext (h1 n) rfl
  · have hh := (hU.const_add 1).prodMk_nhds hU
    convert hh using 1
    funext n
    exact Prod.ext (h2 n) rfl

theorem flow_return_limit (B : BoundedField) (u : ℝ→(ℝ×ℝ)) (he : u=B.flow (u 0))
    (s : ℕ→ℝ) (τ : ℕ→ℝ) (z w : ℝ×ℝ) (T : ℝ)
    (hlim : Tendsto (fun n=>u (s n)) atTop (𝓝 z))
    (hτ : Tendsto τ atTop (𝓝 T))
    (hEnd : Tendsto (fun n=>u (s n+τ n)) atTop (𝓝 w)) :
    B.flow z T=w := by
  have h1 := (flow_continuous_init_all B T).continuousAt.tendsto.comp hlim
  have hdist (n : ℕ) : dist (B.flow (u (s n)) (τ n)) (B.flow (u (s n)) T) ≤ B.C*|τ n-T| :=
    flow_time_dist B (u (s n)) (τ n) T
  have hdlim : Tendsto (fun n=>B.C*|τ n-T|) atTop (𝓝 0) := by
    simpa using (hτ.sub_const T).abs.const_mul B.C
  have hClose : Tendsto (fun n=>dist (B.flow (u (s n)) (τ n)) (B.flow (u (s n)) T)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdlim (fun _=>dist_nonneg) hdist
  have htri (n : ℕ) := dist_triangle (B.flow (u (s n)) (τ n)) (B.flow (u (s n)) T) (B.flow z T)
  have hdist' : Tendsto (fun n=>dist (B.flow (u (s n)) T) (B.flow z T)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp h1
  have h2 : Tendsto (fun n=>B.flow (u (s n)) (τ n)) atTop (𝓝 (B.flow z T)) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hClose.add hdist')
        (fun _=>dist_nonneg) htri)
  have hh : Tendsto (fun n=>B.flow (u (s n)) (τ n)) atTop (𝓝 w) := by
    convert hEnd using 1
    funext n
    exact (flow_shift B u he (s n) (τ n)).symm
  exact tendsto_nhds_unique h2 hh

#print axioms endpoint_bounded_flow
#print axioms extrema_state_limit
#print axioms flow_return_limit
end
end SevenHomoclinic
