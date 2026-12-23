import IntegratingFactor
import JacobianAt
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem determinant_error_uniform (a b A : ℝ) (u : ℝ→(ℝ×ℝ)) (T : ℝ) (hT : 0<T)
    (huc : Continuous u) (hu : ∀ t∈Icc 0 T,HasDerivAt u (normalField a b A (u t)) t)
    (K V : ℝ) (hK : 0≤K) (hV : 0≤V) (hVb : ∀ t∈Icc 0 T,‖normalField a b A (u t)‖≤V) :
    ∃ C≥0, ∀ (v : ℝ→(ℝ×ℝ)) (h : ℝ),
      (∀ t∈Icc 0 T,HasDerivAt v (normalField a b A (v t)) t) →
      (∀ t∈Icc 0 T,‖v t-u t‖≤K*|h|) →
      ∀ t∈Icc 0 T,
      |intFactor (fun t=>nTrace a b A (u t)) t*det2 (normalField a b A (u t)) (v t-u t)-
        det2 (normalField a b A (u 0)) (v 0-u 0)| ≤ C*h^2 := by
  let α := fun t=>nTrace a b A (u t)
  have hα : Continuous α := by
    unfold α nTrace nJac11 nJac22
    exact (continuous_const.mul ((continuous_const.mul huc.fst).sub (continuous_const.mul huc.snd))).add ((huc.fst.sub (continuous_const.mul huc.snd)).sub continuous_const)
  obtain ⟨M,hM,hMb⟩ := intFactor_bound α hα T (le_of_lt hT)
  let R := max (|A| *(1+|a|)*(1+|b|)) 2
  have hR : 0≤R := (by norm_num : (0:ℝ)≤2).trans (le_max_right _ _)
  let C := M*(2*V*R*K^2)*T
  have hC : 0≤C := by
    exact mul_nonneg (mul_nonneg (le_of_lt hM) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hV) hR) (sq_nonneg K))) (le_of_lt hT)
  refine ⟨C,hC,?_⟩
  intro v h hv hclose t ht
  let D := fun t=>det2 (normalField a b A (u t)) (v t-u t)
  let E := fun t=>det2 (normalField a b A (u t)) (nRem a b A (v t-u t))
  have hD (s : ℝ) (hs : s∈Icc 0 t) : HasDerivAt D (α s*D s+E s) s := by
    have hsT := Icc_subset_Icc le_rfl ht.2 hs
    exact determinant_difference_derivative_at a b A u v s (hu s hsT) (hv s hsT)
  have hEb (s : ℝ) (hs : s∈Icc 0 T) : |E s|≤2*V*R*K^2*h^2 := by
    have h1 := det_bound (normalField a b A (u s)) (nRem a b A (v s-u s))
    have h2 := normal_remainder_bound a b A (v s-u s)
    have h3 : ‖v s-u s‖^2≤K^2*h^2 := by
      have hh := hclose s hs
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hh 2
      rw [mul_pow,sq_abs] at hsq
      exact hsq
    have h4 := mul_le_mul_of_nonneg_left h3 hR
    have h5 : ‖nRem a b A (v s-u s)‖≤R*K^2*h^2 := by
      calc
        _ ≤ R*‖v s-u s‖^2 := h2
        _ ≤ R*(K^2*h^2) := h4
        _ = _ := by ring
    have h6 := mul_le_mul (hVb s hs) h5 (norm_nonneg _) hV
    dsimp [E]
    calc
      _ ≤ 2*‖normalField a b A (u s)‖*‖nRem a b A (v s-u s)‖ := h1
      _ = 2*(‖normalField a b A (u s)‖*‖nRem a b A (v s-u s)‖) := by ring
      _ ≤ 2*(V*(R*K^2*h^2)) := mul_le_mul_of_nonneg_left h6 (by norm_num)
      _ = _ := by ring
  have hIE (s : ℝ) (hs : s∈Ico 0 t) : |intFactor α s*E s|≤M*(2*V*R*K^2*h^2) := by
    have hsT := Icc_subset_Icc le_rfl ht.2 (Ico_subset_Icc_self hs)
    rw [abs_mul]
    exact mul_le_mul (hMb s hsT) (hEb s hsT) (abs_nonneg _) (le_of_lt hM)
  have hh := det_integrating_factor_error α D E hα t ht.1 hD _ hIE
  have hmul := mul_le_mul_of_nonneg_left ht.2 (show 0≤M*(2*V*R*K^2*h^2) by positivity)
  calc
    _ ≤ (M*(2*V*R*K^2*h^2))*t := hh
    _ ≤ (M*(2*V*R*K^2*h^2))*T := hmul
    _ = C*h^2 := by unfold C; ring

#print axioms determinant_error_uniform
end
end SevenHomoclinic
