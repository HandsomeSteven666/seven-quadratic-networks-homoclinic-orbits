import Trap
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
open scoped Topology
open Set Filter Metric
namespace SevenHomoclinic
noncomputable section

theorem finite_window_solution (F : (ℝ×ℝ)→(ℝ×ℝ)) (L : NNReal) (C : ℝ)
    (hL : LipschitzWith L F) (hC : ∀ z, ‖F z‖≤C) (x0 : ℝ×ℝ) (T : ℝ) (hT : 0<T) :
    ∃ u : ℝ→(ℝ×ℝ), u 0=x0 ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt u (F (u t)) t := by
  have hC0 : 0≤C := (norm_nonneg _).trans (hC x0)
  have hpl : IsPicardLindelof (fun _=>F) (-T) 0 T x0 L (C*T) C := by
    refine ⟨⟨by linarith,le_of_lt hT⟩,mul_nonneg hC0 (le_of_lt hT),
      fun _ _=>hL.lipschitzOnWith,fun _ _=>continuousOn_const,fun _ _ z _=>hC z,?_⟩
    simp
  obtain ⟨u,hu,hdu⟩ := hpl.exists_forall_hasDerivWithinAt_Icc_eq x0
  exact ⟨u,hu,fun t ht=>(hdu t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

theorem bounded_lipschitz_global_solution (F : (ℝ×ℝ)→(ℝ×ℝ)) (L : NNReal) (C : ℝ)
    (hL : LipschitzWith L F) (hC : ∀ z, ‖F z‖≤C) (x0 : ℝ×ℝ) :
    ∃ u : ℝ→(ℝ×ℝ), u 0=x0 ∧ ∀ t, HasDerivAt u (F (u t)) t := by
  classical
  let R := fun n : ℕ => (n:ℝ)+1
  have hR (n : ℕ) : 0<R n := by unfold R; positivity
  choose v hv0 hvd using (fun n : ℕ=>finite_window_solution F L C hL hC x0 (R n) (hR n))
  have heq (n m : ℕ) (t : ℝ) (hn : |t|<R n) (hm : |t|<R m) : v n t=v m t := by
    let B := min (R n) (R m)
    have hB : 0<B := lt_min (hR n) (hR m)
    have hB1 : B≤R n := min_le_left _ _
    have hB2 : B≤R m := min_le_right _ _
    have ht : t∈Ioo (-B) B := abs_lt.mp (lt_min hn hm)
    have hnsub : Ioo (-B) B ⊆ Ioo (-R n) (R n) := by
      intro z hz; exact ⟨(neg_le_neg hB1).trans_lt hz.1,hz.2.trans_le hB1⟩
    have hmsub : Ioo (-B) B ⊆ Ioo (-R m) (R m) := by
      intro z hz; exact ⟨(neg_le_neg hB2).trans_lt hz.1,hz.2.trans_le hB2⟩
    exact ODE_solution_unique_of_mem_Ioo (v:=fun _=>F) (s:=fun _=>univ)
      (K:=L) (t₀:=0) (fun _ _=>hL.lipschitzOnWith) ⟨by linarith,hB⟩
      (fun z hz=>⟨hvd n z (hnsub hz),mem_univ _⟩)
      (fun z hz=>⟨hvd m z (hmsub hz),mem_univ _⟩) ((hv0 n).trans (hv0 m).symm) ht
  have hex (t : ℝ) : ∃ n : ℕ, |t|<R n := by
    obtain ⟨n,hn⟩ := exists_nat_gt |t|
    exact ⟨n,by unfold R; linarith⟩
  choose N hN using hex
  let u := fun t => v (N t) t
  have hlocal (n : ℕ) (t : ℝ) (ht : |t|<R n) : u t=v n t :=
    heq (N t) n t (hN t) ht
  refine ⟨u,hv0 (N 0),?_⟩
  intro t
  let n := N t
  have ht : |t|<R n := hN t
  have hEq : u =ᶠ[𝓝 t] v n := by
    have hmem : Ioo (-R n) (R n)∈𝓝 t := Ioo_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2
    exact Filter.Eventually.mono hmem (fun z hz=>hlocal n z (abs_lt.mpr hz))
  have hd := (hvd n t (abs_lt.mp ht)).congr_of_eventuallyEq hEq
  rw [hlocal n t ht]
  exact hd

def criticalVectorField (a b A : ℝ) (z : ℝ×ℝ) : ℝ×ℝ :=
  (criticalScaledU a b A z.1 z.2,criticalScaledV a b A z.1 z.2)

theorem criticalVectorField_C1 (a b A : ℝ) : ContDiff ℝ 1 (criticalVectorField a b A) := by
  unfold criticalVectorField criticalScaledU criticalScaledV criticalChartX criticalChartY f g
  fun_prop

/-- A globally bounded Lipschitz cutoff of the polynomial field agrees with it
on a closed ball containing all trapping data. This prevents any reliance on
global growth assumptions for the original quadratic field. -/
theorem bounded_cutoff_field (F : (ℝ×ℝ)→(ℝ×ℝ)) (hF : ContDiff ℝ 1 F)
    (R : ℝ) (hR : 0<R) :
    ∃ G : (ℝ×ℝ)→(ℝ×ℝ), ∃ L : NNReal, ∃ C : ℝ,
      LipschitzWith L G ∧ (∀ z, ‖G z‖≤C) ∧ ∀ z, ‖z‖≤R → G z=F z := by
  let bump : ContDiffBump (0:ℝ×ℝ) := ⟨R,R+1,hR,by linarith⟩
  let G : (ℝ×ℝ)→(ℝ×ℝ) := fun z=>bump z • F z
  have hGc : ContDiff ℝ 1 G := bump.contDiff.smul hF
  have hGsup : HasCompactSupport G := bump.hasCompactSupport.smul_right
  obtain ⟨L,hL⟩ := hGc.lipschitzWith_of_hasCompactSupport hGsup le_rfl
  obtain ⟨C,hC⟩ := hGsup.exists_bound_of_continuous hGc.continuous
  refine ⟨G,L,C,hL,hC,?_⟩
  intro z hz
  have hb : bump z=1 := bump.one_of_mem_closedBall (by rwa [Metric.mem_closedBall,dist_zero_right])
  unfold G
  rw [hb,one_smul]

#print axioms finite_window_solution
#print axioms bounded_lipschitz_global_solution
#print axioms bounded_cutoff_field
end
end SevenHomoclinic

