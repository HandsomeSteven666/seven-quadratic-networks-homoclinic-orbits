import DetError
open scoped Topology
open Set Filter Metric
namespace SevenHomoclinic
noncomputable section

theorem quadratic_error_div_tendsto (F G : ℝ→ℝ) (M : ℝ) (hM : 0≤M)
    (herr : ∀ᶠ h in 𝓝[≠] (0:ℝ),|F h-G h|≤M*h^2) :
    Tendsto (fun h=>(F h-G h)/h) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  have hne : ∀ᶠ h in 𝓝[≠] (0:ℝ),h≠0 := self_mem_nhdsWithin
  have h0 : Tendsto (fun h:ℝ=>h) (𝓝[≠] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun h=>M*|h|) (𝓝[≠] (0:ℝ)) (𝓝 0) := by simpa using h0.abs.const_mul M
  have hb : ∀ᶠ h in 𝓝[≠] (0:ℝ), |(F h-G h)/h|≤M*|h| := by
    filter_upwards [hne,herr] with h hn he
    rw [abs_div]
    apply (div_le_iff₀ (abs_pos.mpr hn)).mpr
    rw [mul_assoc,←sq,sq_abs]
    exact he
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hdist : ∀ᶠ h in 𝓝[≠] (0:ℝ),dist ((F h-G h)/h) 0≤M*|h| := by
    filter_upwards [hb] with h hh
    simpa only [Real.dist_eq,sub_zero] using hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _=>dist_nonneg) hdist

theorem linear_approx_tendsto (F : ℝ→ℝ) (c M : ℝ) (hM : 0≤M)
    (herr : ∀ᶠ h in 𝓝[≠] (0:ℝ),|F h-c*h|≤M*h^2) :
    Tendsto (fun h=>F h/h) (𝓝[≠] (0:ℝ)) (𝓝 c) := by
  have he := quadratic_error_div_tendsto F (fun h=>c*h) M hM herr
  have hne : ∀ᶠ h in 𝓝[≠] (0:ℝ),h≠0 := self_mem_nhdsWithin
  have hlim : Tendsto (fun h=>(F h-c*h)/h+c) (𝓝[≠] (0:ℝ)) (𝓝 c) := by simpa using he.add_const c
  apply hlim.congr'
  filter_upwards [hne] with h hn
  field_simp [hn]
  <;> ring

#print axioms quadratic_error_div_tendsto
#print axioms linear_approx_tendsto
end
end SevenHomoclinic
