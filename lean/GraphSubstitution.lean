import NestedHGraphs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
open Set Filter MeasureTheory
open scoped Topology
namespace SevenHomoclinic
noncomputable section

theorem ratio_contAt_of_simple_zero (f g : ℝ→ℝ) (t d : ℝ)
    (hf0 : f t=0) (hg0 : g t=0)
    (hf : HasDerivAt f 0 t) (hg : HasDerivAt g d t) (hd : d≠0) :
    ContinuousAt (fun s=>f s/g s) t := by
  have hF := hasDerivAt_iff_tendsto_slope_zero.mp hf
  have hG := hasDerivAt_iff_tendsto_slope_zero.mp hg
  rw [hf0] at hF
  rw [hg0] at hG
  simp only [sub_zero,smul_eq_mul] at hF hG
  have hdiv := hF.div hG hd
  have hlim : Tendsto (fun h=>f (t+h)/g (t+h)) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    have hh : Tendsto (fun h=>(h⁻¹*f (t+h))/(h⁻¹*g (t+h))) (𝓝[≠] (0:ℝ)) (𝓝 0) := by simpa using hdiv
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with h hn
    have hne : h≠0 := hn
    rw [mul_div_mul_left _ _ (inv_ne_zero hne)]
  have hp : Tendsto (fun h=>f (t+h)/g (t+h)) (𝓝 (0:ℝ)) (𝓝 0) := by
    have hPure : Tendsto (fun h=>f (t+h)/g (t+h)) (pure (0:ℝ)) (𝓝 0) := by
      have hh := tendsto_pure_nhds (fun h=>f (t+h)/g (t+h)) (0:ℝ)
      simpa [hf0,hg0] using hh
    have hs := tendsto_sup.mpr ⟨hlim,hPure⟩
    simpa only [nhdsNE_sup_pure] using hs
  change Tendsto (fun s=>f s/g s) (𝓝 t) (𝓝 (f t/g t))
  rw [hf0,hg0,zero_div]
  have hsub : Tendsto (fun s:ℝ=>s-t) (𝓝 t) (𝓝 0) := by
    have hh : ContinuousAt (fun s : ℝ=>s-t) t := (continuous_id.sub continuous_const).continuousAt
    simpa using hh.tendsto
  convert hp.comp hsub using 1
  funext s
  simp [Function.comp_def,show t+(s-t)=s by ring]

theorem graph_substitution {x y : ℝ→ℝ} (G : IncreasingGraph x y)
    (l r : ℝ) (hl : l∈Icc G.low G.high) (hr : r∈Icc G.low G.high) (hlr : l≤r)
    (w P F : ℝ→ℝ)
    (hx : ∀ t,HasDerivAt x (w t*P t) t)
    (hc : Continuous (fun t=>w t*P t))
    (hQ : ContinuousOn (fun t=>F t/P t) (Icc (G.atTime l) (G.atTime r)))
    (hzero : ∀ t∈Icc (G.atTime l) (G.atTime r),P t=0→F t=0) :
    (∫ t in G.atTime l..G.atTime r,w t*F t) =
      ∫ z in l..r,F (G.atTime z)/P (G.atTime z) := by
  let s := G.atTime l
  let t := G.atTime r
  have hs := G.time_mem l
  have ht := G.time_mem r
  have hxs := G.time_value l hl
  have hxt := G.time_value r hr
  have hst : s≤t := by
    by_contra! h
    have hh := G.mono ht hs h
    rw [hxt,hxs] at hh
    exact (not_lt_of_ge hlr) hh
  let Q := fun z=>F (G.atTime z)/P (G.atTime z)
  have himage : x '' Icc s t ⊆ Icc l r := by
    intro z hz
    obtain ⟨u,hu,he⟩ := hz
    have hub := Icc_subset_Icc hs.1 ht.2 hu
    rw [←he,←hxs,←hxt]
    exact ⟨G.mono.monotoneOn hs hub hu.1,G.mono.monotoneOn hub ht hu.2⟩
  have hQc : ContinuousOn Q (Icc l r) := by
    apply hQ.comp G.time_cont.continuousOn
    intro z hz
    have hzm : z∈Icc G.low G.high := Icc_subset_Icc hl.1 hr.2 hz
    have hzv := G.time_value z hzm
    have hzt := G.time_mem z
    constructor
    · by_contra! h
      have hh := G.mono hzt hs h
      rw [hzv,hxs] at hh
      exact (not_lt_of_ge hz.1) hh
    · by_contra! h
      have hh := G.mono ht hzt h
      rw [hxt,hzv] at hh
      exact (not_lt_of_ge hz.2) hh
  have hi := intervalIntegral.integral_comp_mul_deriv'
      (a:=s) (b:=t) (f:=x) (f':=fun t=>w t*P t) (g:=Q)
      (fun t _=>hx t) hc.continuousOn
      (hQc.mono (by rwa [uIcc_of_le hst]))
  rw [hxs,hxt] at hi
  have he : EqOn (fun u=>(Q ∘ x) u*(w u*P u)) (fun u=>w u*F u) (Icc s t) := by
    intro u hu
    have hum := Icc_subset_Icc hs.1 ht.2 hu
    change (F (G.atTime (x u))/P (G.atTime (x u)))*(w u*P u)=w u*F u
    rw [G.time_inverse _ hum]
    by_cases h : P u=0
    · rw [h,hzero u hu h]
      ring
    · field_simp [h]
      ring
  have hh : (∫ u in s..t,(Q ∘ x) u*(w u*P u))=(∫ u in s..t,w u*F u) :=
    intervalIntegral.integral_congr (by rwa [uIcc_of_le hst])
  rw [hh] at hi
  exact hi

#print axioms ratio_contAt_of_simple_zero
#print axioms graph_substitution
end
end SevenHomoclinic
