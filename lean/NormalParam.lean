import ParamFlow
open scoped Topology
open Set Filter Metric
namespace SevenHomoclinic
noncomputable section

theorem normal_param_family (a b R : ℝ) (hR : 0<R) :
    ∃ P : ParamFamily, Continuous (fun p : ℝ×(ℝ×ℝ)=>(P.B p.1).F p.2) ∧
      ∀ A z, ‖z‖≤R → (P.B A).F z=normalField a b A z := by
  classical
  let bump : ContDiffBump (0:ℝ×ℝ) := ⟨R,R+1,hR,by linarith⟩
  let G := fun A z=>bump z • normalField a b A z
  have hGc (A : ℝ) : ContDiff ℝ 1 (G A) := bump.contDiff.smul (normalField_C1 a b A)
  have hGsup (A : ℝ) : HasCompactSupport (G A) := bump.hasCompactSupport.smul_right
  have hGlip (A : ℝ) := (hGc A).lipschitzWith_of_hasCompactSupport (hGsup A) le_rfl
  have hGbd (A : ℝ) := (hGsup A).exists_bound_of_continuous (hGc A).continuous
  choose L hL using hGlip
  choose C hC using hGbd
  let B : ℝ→BoundedField := fun A=>⟨G A,L A,C A,hL A,hC A⟩
  let Q := fun z : ℝ×ℝ=>bump z*((z.1-a*z.2)*(z.1-b*z.2))
  have hQsup : HasCompactSupport Q := bump.hasCompactSupport.mul_right
  have hQc : Continuous Q := bump.continuous.mul (by fun_prop)
  obtain ⟨K,hK⟩ := hQsup.exists_bound_of_continuous hQc
  have hK0 : 0≤K := (norm_nonneg _).trans (hK 0)
  have herr (A A' : ℝ) (z : ℝ×ℝ) : dist ((B A).F z) ((B A').F z)≤K*|A-A'| := by
    change dist (bump z • normalField a b A z) (bump z • normalField a b A' z)≤_
    rw [dist_smul₀,normalField_dist,Real.norm_eq_abs]
    have h := hK z
    rw [Real.norm_eq_abs] at h
    unfold Q at h
    rw [abs_mul] at h
    nlinarith [mul_le_mul_of_nonneg_right h (abs_nonneg (A-A'))]
  let P : ParamFamily := ⟨B,K,hK0,herr⟩
  refine ⟨P,?_,?_⟩
  · change Continuous (fun p : ℝ×(ℝ×ℝ)=>bump p.2 • normalField a b p.1 p.2)
    have hnorm : Continuous (fun p : ℝ×(ℝ×ℝ)=>normalField a b p.1 p.2) := by
      unfold normalField f g
      fun_prop
    exact (bump.continuous.comp continuous_snd).smul hnorm
  · intro A z hz
    change bump z • normalField a b A z=_
    have hb : bump z=1 := bump.one_of_mem_closedBall (by rwa [Metric.mem_closedBall,dist_zero_right])
    rw [hb,one_smul]

#print axioms normal_param_family
end
end SevenHomoclinic
