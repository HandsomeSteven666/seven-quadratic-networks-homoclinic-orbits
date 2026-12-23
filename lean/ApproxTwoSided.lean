import ApproxFlow
import OmegaFlow
open scoped Topology
open Set Filter Metric
namespace SevenHomoclinic
noncomputable section

theorem approx_flow_tendsto (B : BoundedField) (u du : ℕ→ℝ→(ℝ×ℝ))
    (x : ℝ×ℝ) (err : ℕ→ℝ)
    (hdu : ∀ n t,HasDerivAt (u n) (du n t) t)
    (herr : ∀ n t,dist (du n t) (B.F (u n t))≤err n)
    (hinit : Tendsto (fun n=>u n 0) atTop (𝓝 x))
    (hε : Tendsto err atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n=>u n t) atTop (𝓝 (B.flow x t)) := by
  by_cases ht : 0≤t
  · exact approx_flow_tendsto_forward B u du x err hdu herr hinit hε t ht
  · let v := fun n s=>u n (-s)
    let dv := fun n s=>-du n (-s)
    have hdv (n : ℕ) (s : ℝ) : HasDerivAt (v n) (dv n s) s := by
      have hs : HasDerivAt (fun x : ℝ=>-x) (-1) s := (hasDerivAt_id s).neg
      simpa [v,dv,Function.comp_def] using (hdu n (-s)).scomp s hs
    have hev (n : ℕ) (s : ℝ) : dist (dv n s) (B.reverse.F (v n s))≤err n := by
      simpa [v,dv,BoundedField.reverse,dist_neg_neg] using herr n (-s)
    have hinit' : Tendsto (fun n=>v n 0) atTop (𝓝 x) := by simpa [v] using hinit
    have hh := approx_flow_tendsto_forward B.reverse v dv x err hdv hev hinit' hε (-t) (by linarith)
    simpa [v,flow_reverse] using hh

#print axioms approx_flow_tendsto
end
end SevenHomoclinic
