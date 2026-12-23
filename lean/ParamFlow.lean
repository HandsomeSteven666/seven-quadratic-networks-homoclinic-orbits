import ApproxTwoSided
import Transverse
import EndpointLimit
open scoped Topology
open Set Filter Metric
namespace SevenHomoclinic
noncomputable section

/-- Uniform field difference with respect to a real parameter. -/
structure ParamFamily where
  B : ℝ→BoundedField
  K : ℝ
  Knonneg : 0≤K
  error : ∀ A C z,dist ((B A).F z) ((B C).F z)≤K*|A-C|

theorem param_flow_seq (P : ParamFamily) (A : ℝ) (z : ℝ×ℝ) (t : ℝ)
    (An : ℕ→ℝ) (zn : ℕ→(ℝ×ℝ)) (tn : ℕ→ℝ)
    (hA : Tendsto An atTop (𝓝 A)) (hz : Tendsto zn atTop (𝓝 z))
    (ht : Tendsto tn atTop (𝓝 t)) :
    Tendsto (fun n=>(P.B (An n)).flow (zn n) (tn n)) atTop (𝓝 ((P.B A).flow z t)) := by
  let B := P.B A
  let u := fun n=> (P.B (An n)).flow (zn n)
  let d := fun n q=> (P.B (An n)).F (u n q)
  let err := fun n=> P.K*|An n-A|
  have hε : Tendsto err atTop (𝓝 0) := by simpa [err] using (hA.sub_const A).abs.const_mul P.K
  have h0 : Tendsto (fun n=>u n 0) atTop (𝓝 z) := by simpa [u,flow_zero] using hz
  have hlim := approx_flow_tendsto B u d z err
    (fun n q=>flow_deriv (P.B (An n)) (zn n) q)
    (fun n q=>P.error (An n) A (u n q)) h0 hε t
  have hbound (n : ℕ) (q : ℝ) : ‖d n q‖≤B.C+err n := by
    have hh := dist_triangle (d n q) (B.F (u n q)) 0
    rw [dist_zero_right,dist_zero_right] at hh
    have hh1 : dist (d n q) (B.F (u n q))≤err n := P.error (An n) A (u n q)
    exact hh.trans (add_le_add hh1 (B.bounded (u n q)) |>.trans_eq (add_comm _ _))
  have hdt (n : ℕ) : dist (u n (tn n)) (u n t)≤(B.C+err n)*|tn n-t| := by
    rcases le_total t (tn n) with h|h
    · have hh := norm_image_sub_le_of_norm_deriv_le_segment'
        (f:=u n) (f':=d n) (a:=t) (b:=tn n)
        (fun q _=>(flow_deriv (P.B (An n)) (zn n) q).hasDerivWithinAt)
        (fun q _=>hbound n q) (tn n) ⟨h,le_rfl⟩
      simpa [dist_eq_norm,abs_of_nonneg (sub_nonneg.mpr h)] using hh
    · have hh := norm_image_sub_le_of_norm_deriv_le_segment'
        (f:=u n) (f':=d n) (a:=tn n) (b:=t)
        (fun q _=>(flow_deriv (P.B (An n)) (zn n) q).hasDerivWithinAt)
        (fun q _=>hbound n q) t ⟨h,le_rfl⟩
      rw [dist_comm,dist_eq_norm,abs_of_nonpos (sub_nonpos.mpr h)]
      convert hh using 1
      ring
  have hdlim : Tendsto (fun n =>(B.C+err n)*|tn n-t|) atTop (𝓝 0) := by
    simpa using (hε.const_add B.C).mul (ht.sub_const t).abs
  have hClose : Tendsto (fun n=>dist (u n (tn n)) (u n t)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdlim (fun _=>dist_nonneg) hdt
  have hdist := tendsto_iff_dist_tendsto_zero.mp hlim
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hClose.add hdist)
    (fun _=>dist_nonneg) (fun n=>dist_triangle (u n (tn n)) (u n t) (B.flow z t))

theorem param_flow_continuous (P : ParamFamily) :
    Continuous (fun q : ℝ×((ℝ×ℝ)×ℝ)=>(P.B q.1).flow q.2.1 q.2.2) := by
  rw [continuous_iff_seqContinuous]
  intro s q hs
  exact param_flow_seq P q.1 q.2.1 q.2.2
    (fun n=>(s n).1) (fun n=>(s n).2.1) (fun n=>(s n).2.2)
    (continuous_fst.continuousAt.tendsto.comp hs)
    ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hs)
    ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hs)

#print axioms param_flow_seq
#print axioms param_flow_continuous
end
end SevenHomoclinic
