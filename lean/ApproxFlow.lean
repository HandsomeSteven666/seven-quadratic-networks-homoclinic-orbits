import Flow
open scoped Topology
open Set Filter Metric
namespace SevenHomoclinic
noncomputable section

theorem approx_flow_bound (B : BoundedField) (u du : ℝ→(ℝ×ℝ)) (x : ℝ×ℝ)
    (hdu : ∀ t, HasDerivAt u (du t) t) (ε : ℝ)
    (herr : ∀ t, dist (du t) (B.F (u t))≤ε) (t : ℝ) (ht : 0≤t) :
    dist (u t) (B.flow x t) ≤ gronwallBound (dist (u 0) x) B.L ε t := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr (fun t=>(hdu t).continuousAt)
  have hh := dist_le_of_approx_trajectories_ODE (v:=fun _=>B.F) (K:=B.L)
    (a:=0) (b:=t) (δ:=dist (u 0) x) (εf:=ε) (εg:=0)
    (f:=u) (g:=B.flow x) (f':=du) (g':=fun t=>B.F (B.flow x t))
    (fun _=>B.lip) hc.continuousOn (fun s _=>(hdu s).hasDerivWithinAt)
    (fun s _=>herr s) (flow_continuous_time B x).continuousOn
    (fun s _=>(flow_deriv B x s).hasDerivWithinAt)
    (fun s _=>by simp) (by rw [flow_zero]) t ⟨ht,le_rfl⟩
  simpa using hh

theorem gronwall_error_tendsto (δ err : ℕ→ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hε : Tendsto err atTop (𝓝 0)) (K t : ℝ) :
    Tendsto (fun n=>gronwallBound (δ n) K (err n) t) atTop (𝓝 0) := by
  by_cases hK : K=0
  · subst K
    simp only [gronwallBound_K0]
    simpa using hδ.add (hε.mul_const t)
  · simp only [gronwallBound_of_K_ne_0 hK]
    simpa using (hδ.mul_const (Real.exp (K*t))).add ((hε.div_const K).mul_const (Real.exp (K*t)-1))

theorem approx_flow_tendsto_forward (B : BoundedField) (u du : ℕ→ℝ→(ℝ×ℝ))
    (x : ℝ×ℝ) (err : ℕ→ℝ)
    (hdu : ∀ n t,HasDerivAt (u n) (du n t) t)
    (herr : ∀ n t,dist (du n t) (B.F (u n t))≤err n)
    (hinit : Tendsto (fun n=>u n 0) atTop (𝓝 x))
    (hε : Tendsto err atTop (𝓝 0)) (t : ℝ) (ht : 0≤t) :
    Tendsto (fun n=>u n t) atTop (𝓝 (B.flow x t)) := by
  have hδ : Tendsto (fun n=>dist (u n 0) x) atTop (𝓝 0) := by
    simpa using hinit.dist (tendsto_const_nhds (x:=x) : Tendsto (fun _ : ℕ=>x) atTop (𝓝 x))
  have hlim := gronwall_error_tendsto _ _ hδ hε (B.L:ℝ) t
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hε))
  exact ⟨N,fun n hn=>(approx_flow_bound B (u n) (du n) x (hdu n) (err n) (herr n) t ht).trans_lt (hN n hn)⟩

#print axioms approx_flow_bound
#print axioms approx_flow_tendsto_forward
end
end SevenHomoclinic
