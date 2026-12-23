import Recurrence
open scoped Topology
open Set Filter Metric
namespace SevenHomoclinic
noncomputable section

theorem flow_time_dist (B : BoundedField) (x : ℝ×ℝ) (t s : ℝ) :
    dist (B.flow x t) (B.flow x s) ≤ B.C*|t-s| := by
  by_cases h : s≤t
  · have hh := norm_image_sub_le_of_norm_deriv_le_segment'
      (f:=B.flow x) (f':=fun q=> B.F (B.flow x q)) (a:=s) (b:=t)
      (fun q _=>(flow_deriv B x q).hasDerivWithinAt)
      (fun q _=>B.bounded (B.flow x q)) t ⟨h,le_rfl⟩
    simpa [dist_eq_norm,abs_of_nonneg (sub_nonneg.mpr h)] using hh
  · have h' : t≤s := le_of_not_ge h
    have hh := norm_image_sub_le_of_norm_deriv_le_segment'
      (f:=B.flow x) (f':=fun q=> B.F (B.flow x q)) (a:=t) (b:=s)
      (fun q _=>(flow_deriv B x q).hasDerivWithinAt)
      (fun q _=>B.bounded (B.flow x q)) s ⟨h',le_rfl⟩
    rw [dist_comm,dist_eq_norm,abs_of_nonpos (sub_nonpos.mpr h')]
    convert hh using 1
    ring

theorem positive_deriv_sides (f : ℝ→ℝ) (d : ℝ) (hd : HasDerivAt f d 0) (hp : 0<d) :
    ∃ ρ>0, ∀ δ, 0<δ → δ<ρ → f (-δ)<f 0 ∧ f 0<f δ := by
  have hev : {x | 0<slope f 0 x}∈𝓝[{(0:ℝ)}ᶜ] 0 :=
    (hasDerivAt_iff_tendsto_slope.mp hd).eventually (Ioi_mem_nhds hp)
  obtain ⟨ρ,hρ,hnear⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨ρ,hρ,?_⟩
  intro δ hδ hδρ
  have hneg : -δ∈Metric.ball (0:ℝ) ρ ∩ ({(0:ℝ)}:Set ℝ)ᶜ := by
    simp [Metric.mem_ball,Real.dist_eq,abs_of_pos hδ,hδρ,ne_of_gt hδ]
  have hpos : δ∈Metric.ball (0:ℝ) ρ ∩ ({(0:ℝ)}:Set ℝ)ᶜ := by
    simp [Metric.mem_ball,Real.dist_eq,abs_of_pos hδ,hδρ,ne_of_gt hδ]
  have h1 : 0<slope f 0 (-δ) := hnear hneg
  have h2 : 0<slope f 0 δ := hnear hpos
  rw [slope_def_field,sub_zero] at h1 h2
  constructor
  · have h := (div_pos_iff.mp h1).resolve_left (by intro h; linarith [h.2])
    linarith [h.1]
  · have h := (div_pos_iff.mp h2).resolve_right (by intro h; linarith [h.2])
    linarith [h.1]

/-- Every nonzero transverse coordinate of a recurrent orbit has arbitrarily late
exact returns to its initial level, arbitrarily close to the initial point. -/
theorem transverse_returns (B : BoundedField) (x : ℝ×ℝ)
    (hrec : x∈omegaSet (B.flow x)) (π : (ℝ×ℝ)→ℝ) (hπ : Continuous π)
    (d : ℝ) (hd : HasDerivAt (π ∘ B.flow x) d 0) (hp : 0<d) :
    ∀ ε>0, ∀ M : ℝ, ∃ t>M, π (B.flow x t)=π x ∧ dist (B.flow x t) x<ε := by
  intro ε hε M
  obtain ⟨ρ,hρ,hside⟩ := positive_deriv_sides _ d hd hp
  have hC0 : 0≤B.C := (norm_nonneg _).trans (B.bounded x)
  let δ := min (ρ/2) (ε/(4*(B.C+1)))
  have hδ : 0<δ := lt_min (by positivity) (by positivity)
  have hδρ : δ<ρ := (min_le_left _ _).trans_lt (by linarith)
  have hδC : B.C*δ<ε/2 := by
    have h := min_le_right (ρ/2) (ε/(4*(B.C+1)))
    have hC : 0<4*(B.C+1) := by positivity
    have hh := (le_div_iff₀ hC).mp h
    nlinarith
  obtain ⟨hl,hr⟩ := hside δ hδ hδρ
  rw [Function.comp_apply,Function.comp_apply,flow_zero] at hl
  rw [Function.comp_apply,Function.comp_apply,flow_zero] at hr
  have hcontL := hπ.comp (flow_continuous_init_all B (-δ))
  have hcontR := hπ.comp (flow_continuous_init_all B δ)
  obtain ⟨s,hs,hlim⟩ := omega_has_sequence hrec
  have htL : Tendsto (fun n=>π (B.flow x (s n-δ))) atTop (𝓝 (π (B.flow x (-δ)))) := by
    convert hcontL.continuousAt.tendsto.comp hlim using 1
    funext n
    dsimp
    rw [flow_add]
    congr 2
  have htR : Tendsto (fun n=>π (B.flow x (s n+δ))) atTop (𝓝 (π (B.flow x δ))) := by
    convert hcontR.continuousAt.tendsto.comp hlim using 1
    funext n
    exact congrArg π (flow_add B x (s n) δ).symm
  have hlate : ∀ᶠ n in atTop, M+δ+1≤s n := hs.eventually (eventually_ge_atTop _)
  have hclose : ∀ᶠ n in atTop, dist (B.flow x (s n)) x<ε/2 :=
    hlim.eventually (Metric.ball_mem_nhds x (by linarith))
  have all : ∀ᶠ n in atTop, M+δ+1≤s n ∧ dist (B.flow x (s n)) x<ε/2 ∧
      π (B.flow x (s n-δ))<π x ∧ π x<π (B.flow x (s n+δ)) := by
    filter_upwards [hlate,hclose,htL.eventually (Iio_mem_nhds hl),htR.eventually (Ioi_mem_nhds hr)] with n h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  obtain ⟨n,hn⟩ := all.exists
  have hi : π x∈Icc (π (B.flow x (s n-δ))) (π (B.flow x (s n+δ))) :=
    ⟨le_of_lt hn.2.2.1,le_of_lt hn.2.2.2⟩
  obtain ⟨t,ht,hte⟩ := intermediate_value_Icc (show s n-δ≤s n+δ by linarith)
      (hπ.comp (flow_continuous_time B x)).continuousOn hi
  have hdabs : |t-s n|≤δ := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hh := (flow_time_dist B x t (s n)).trans (mul_le_mul_of_nonneg_left hdabs hC0)
  refine ⟨t,by linarith [ht.1,hn.1],hte,?_⟩
  have htriangle := dist_triangle (B.flow x t) (B.flow x (s n)) x
  linarith [htriangle,hh,hδC,hn.2.1]

#print axioms flow_time_dist
#print axioms positive_deriv_sides
#print axioms transverse_returns
end
end SevenHomoclinic
