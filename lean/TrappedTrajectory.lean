import TrapCurve
import GlobalODE
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem criticalVectorField_nonzero {a b A : ℝ} (hb : 1<b)
    (T : CriticalTrap a b A) (z : ℝ×ℝ) (hz : z∈T.region) :
    criticalVectorField a b A z ≠ 0 := by
  intro he
  have hU := congrArg Prod.fst he
  have hV := congrArg Prod.snd he
  change criticalScaledU a b A z.1 z.2=0 at hU
  change criticalScaledV a b A z.1 z.2=0 at hV
  unfold criticalScaledU at hU
  unfold criticalScaledV at hV
  have hs : Real.sqrt (b-1) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (sub_pos.mpr hb))
  have hg := (mul_eq_zero.mp hU).resolve_left hs
  have hf : f a b A (criticalChartX b z.1 z.2) (criticalChartY b z.1) = 0 := by linarith
  rcases T.noEquilibrium z hz.1 hz.2.2 with hn|hn
  · exact hn hf
  · exact hn hg

/-- An actual global forward solution in the trap without hidden existence assumptions.
The cutoff changes only the exterior field; inside the trap the original field is exact. -/
theorem trapped_trajectory {a b A : ℝ} (hb : 1<b)
    (T : CriticalTrap a b A) (z0 : ℝ×ℝ) (hz0 : z0∈T.region) :
    ∃ u : ℝ→(ℝ×ℝ), u 0=z0 ∧ Continuous u ∧
      ∀ t≥0, u t∈T.region ∧ HasDerivAt u (criticalVectorField a b A (u t)) t := by
  obtain ⟨G,L,C,hL,hC,hGF⟩ := bounded_cutoff_field (criticalVectorField a b A)
    (criticalVectorField_C1 a b A) T.R T.posR
  obtain ⟨u,hu0,hdu⟩ := bounded_lipschitz_global_solution G L C hL hC z0
  have huc : Continuous u := continuous_iff_continuousAt.mpr (fun t=>(hdu t).continuousAt)
  let w : CriticalCurve := ⟨fun t=>(u t).1,fun t=>(u t).2,by simpa only [Prod.mk.eta] using huc⟩
  have hwu (t : ℝ) : w.z t=u t := Prod.mk.eta
  have h0 : w.z 0∈T.region := by rwa [hwu,hu0]
  have hwdu (t : ℝ) (ht : w.z t∈T.region) :
      HasDerivAt u (criticalVectorField a b A (u t)) t := by
    have h := ht.1
    rw [hwu] at h
    rw [←hGF (u t) h]
    exact hdu t
  have hF (t : ℝ) (ht : w.z t∈T.region) := (hwdu t ht).fst
  have hS (t : ℝ) (ht : w.z t∈T.region) := (hwdu t ht).snd
  refine ⟨u,hu0,huc,?_⟩
  intro t ht
  have h := critical_trap_curve_forward_invariant hb T w hF hS 0 t ht h0
  exact ⟨by rwa [←hwu t],hwdu t h⟩

#print axioms criticalVectorField_nonzero
#print axioms trapped_trajectory
end
end SevenHomoclinic
