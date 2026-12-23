import Flow
import Omega
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

def BoundedField.reverse (B : BoundedField) : BoundedField where
  F := fun z=>-B.F z
  L := B.L
  C := B.C
  lip := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_neg_neg] using B.lip.dist_le_mul x y
  bounded := fun z=>by simpa only [norm_neg] using B.bounded z

theorem flow_reverse (B : BoundedField) (z : ℝ×ℝ) (t : ℝ) :
    B.reverse.flow z t = B.flow z (-t) := by
  have he : B.reverse.flow z = fun q => B.flow z (-q) := by
    exact flow_unique B.reverse _ _ (flow_deriv B.reverse _) (by
      intro q
      have hq : HasDerivAt (fun x : ℝ=>-x) (-1) q := (hasDerivAt_id q).neg
      have h := (flow_deriv B z (-q)).scomp q hq
      simpa [Function.comp_def, BoundedField.reverse] using h) (by simp [flow_zero])
  exact congrFun he t

theorem flow_continuous_init_all (B : BoundedField) (t : ℝ) :
    Continuous (fun z=>B.flow z t) := by
  by_cases ht : 0≤t
  · exact flow_continuous_init B t ht
  · have h := flow_continuous_init B.reverse (-t) (by linarith)
    simpa only [flow_reverse, neg_neg] using h

theorem omega_flow_invariant (B : BoundedField) (z : ℝ×ℝ) (x : ℝ×ℝ)
    (hx : x∈omegaSet (B.flow z)) (s : ℝ) :
    B.flow x s∈omegaSet (B.flow z) := by
  obtain ⟨t,ht,hlim⟩ := omega_has_sequence hx
  let t' := fun n=>t n+s
  have ht' : Tendsto t' atTop atTop := by
    apply tendsto_atTop.mpr
    intro r
    filter_upwards [ht.eventually (eventually_ge_atTop (r-s))] with n hn
    dsimp [t']
    linarith
  have hcont := (flow_continuous_init_all B s).continuousAt.tendsto.comp hlim
  have hlim' : Tendsto (B.flow z ∘ t') atTop (𝓝 (B.flow x s)) := by
    convert hcont using 1
    funext n
    exact (flow_add B z (t n) s).symm
  exact omega_of_tendsto ht' hlim'

theorem compact_trap_flow {a b A : ℝ} (hb : 1<b) (T : CriticalTrap a b A) :
    ∃ B : BoundedField, ∃ z0∈T.region,
      ∀ t≥0, B.flow z0 t∈T.region ∧
        ∀ z∈T.region,B.F z=criticalVectorField a b A z := by
  obtain ⟨G,L,C,hL,hC,hGF⟩ := bounded_cutoff_field (criticalVectorField a b A)
    (criticalVectorField_C1 a b A) T.R T.posR
  let B : BoundedField := ⟨G,L,C,hL,hC⟩
  obtain ⟨z0,hz0⟩ := region_nonempty T
  let u := B.flow z0
  let w : CriticalCurve := ⟨fun t=>(u t).1,fun t=>(u t).2,
    by simpa only [Prod.mk.eta] using flow_continuous_time B z0⟩
  have hwu (t : ℝ) : w.z t=u t := Prod.mk.eta
  have h0 : w.z 0∈T.region := by rw [hwu]; change B.flow z0 0∈T.region; rwa [flow_zero]
  have hwdu (t : ℝ) (ht : w.z t∈T.region) :
      HasDerivAt u (criticalVectorField a b A (u t)) t := by
    have h := ht.1
    rw [hwu] at h
    rw [←hGF (u t) h]
    exact flow_deriv B z0 t
  have hF (t : ℝ) (ht : w.z t∈T.region) := (hwdu t ht).fst
  have hS (t : ℝ) (ht : w.z t∈T.region) := (hwdu t ht).snd
  refine ⟨B,z0,hz0,?_⟩
  intro t ht
  have h := critical_trap_curve_forward_invariant hb T w hF hS 0 t ht h0
  exact ⟨by change u t∈T.region; rwa [←hwu t],fun z hz=>hGF z hz.1⟩

theorem compact_invariant_equilibrium_free {a b A : ℝ} (hb : 1<b) (T : CriticalTrap a b A) :
    ∃ B : BoundedField, ∃ K : Set (ℝ×ℝ), IsCompact K ∧ K.Nonempty ∧ K⊆T.region ∧
      (∀ x∈K, B.F x=criticalVectorField a b A x ∧ B.F x≠0) ∧
      ∀ x∈K, ∀ t, B.flow x t∈K := by
  obtain ⟨B,z0,hz0,hflow⟩ := compact_trap_flow hb T
  obtain ⟨hcomp,hne,hsub⟩ := omega_compact_nonempty (region_compact T)
    (fun t ht=>(hflow t ht).1)
  refine ⟨B,omegaSet (B.flow z0),hcomp,hne,hsub,?_,?_⟩
  · intro x hx
    have h := (hflow 0 le_rfl).2 x (hsub hx)
    exact ⟨h,by rw [h]; exact criticalVectorField_nonzero hb T x (hsub hx)⟩
  · exact fun x hx t=>omega_flow_invariant B z0 x hx t

#print axioms flow_continuous_init_all
#print axioms omega_flow_invariant
#print axioms compact_invariant_equilibrium_free
end
end SevenHomoclinic
