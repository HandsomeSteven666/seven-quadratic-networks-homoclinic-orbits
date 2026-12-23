import ParamDetError
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section
theorem par_det_section_error {a b : ℝ} (S : ReturnSetup a b) :
    ∃ M≥0,∀ᶠ h in 𝓝 (0:ℝ),
      |det2 (normalField a b S.A (S.u (S.parTime h))) (S.parV h (S.parTime h)-S.u (S.parTime h))-
        S.lam*((S.parV h (S.parTime h)).2-S.y)|≤M*h^2 := by
  obtain ⟨K,hK,hs⟩ := par_time_shift_bound S
  have hgood := par_good_eventually S
  let L := (S.B.L:ℝ)
  let C := S.B.C
  obtain ⟨E,hE,hFlow⟩ := par_flow_close S
  have hL : 0≤L := S.B.L.coe_nonneg
  have hC : 0≤C := (norm_nonneg _).trans (S.B.bounded S.z)
  let M := 2*(L*C*K)*E+2*‖S.vel‖*(L*C*K^2)
  have hM : 0≤M := by
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hL hC) (le_of_lt hK))) hE)
      (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (mul_nonneg (mul_nonneg hL hC) (sq_nonneg K)))
  refine ⟨M,hM,?_⟩
  filter_upwards [hs,hgood] with h hshift hgood
  let τ := S.parTime h
  let p := S.u τ
  let q := S.parV h τ
  let v := S.vel
  let w := normalField a b S.A p
  let e := q.2-S.y
  let d := τ-S.T
  have hgap := par_near_gap S h hgood
  have hq : q=S.z+e • ((1:ℝ),(1:ℝ)) := by
    unfold ReturnSetup.z sectionPoint e
    change heightGap q=0 at hgap
    unfold heightGap at hgap
    apply Prod.ext <;> dsimp <;> linarith
  have hτ := par_time_mem S h hgood
  have hτI : τ∈Icc 0 S.C.R.hi := ⟨le_of_lt (S.C.loPos.trans hτ.1),le_of_lt hτ.2⟩
  have hT := setup_T_mem S
  have hTI : S.T∈Icc 0 S.C.R.hi := ⟨le_of_lt (S.C.loPos.trans hT.1),le_of_lt hT.2⟩
  have hpF : S.B.F p=w := setup_base_original S τ hτI
  have hzF : S.B.F S.z=v := by
    have hh := setup_base_original S S.T hTI
    rw [setup_base_return] at hh
    exact hh
  have h1 : ‖w-v‖≤L*C*K*|h| := by
    rw [←hpF,←hzF,←dist_eq_norm]
    have h1 := S.B.lip.dist_le_mul p S.z
    have h2 := flow_time_dist S.B S.z τ S.T
    change dist p (S.u S.T)≤_ at h2
    rw [setup_base_return] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hL
    have h4 := mul_le_mul_of_nonneg_left hshift (mul_nonneg hL hC)
    dsimp [L,C] at *
    nlinarith
  have h2 : ‖q-p‖≤E*|h| := hFlow h τ hτI
  have h3 : ‖p-S.z-d • v‖≤L*C*K^2*h^2 := by
    have hh := flow_time_taylor S.B S.z S.T τ
    change ‖p-S.u S.T-d • S.B.F (S.u S.T)‖≤_ at hh
    rw [setup_base_return,hzF] at hh
    have h4 : |d|^2≤K^2*h^2 := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) hshift 2
      simpa [d,mul_pow,sq_abs] using hp
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hL hC)
    exact hh.trans (by convert h5 using 1 <;> ring)
  have hb := section_det_bound S.z p q v w d e hq
  have hB1 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity : 0≤L*C*K*|h|)
  have hB2 := mul_le_mul_of_nonneg_left h3 (norm_nonneg v)
  have hB3 := add_le_add (mul_le_mul_of_nonneg_left hB1 (by norm_num : (0:ℝ)≤2))
      (mul_le_mul_of_nonneg_left hB2 (by norm_num : (0:ℝ)≤2))
  change |det2 w (q-p)-(v.1-v.2)*e|≤M*h^2
  exact hb.trans (by
    have hh : 2*(L*C*K*|h| * (E*|h|))+2*(‖v‖*(L*C*K^2*h^2))=M*h^2 := by
      calc
        _ = (2*(L*C*K)*E)*|h|^2+2*(‖v‖*(L*C*K^2*h^2)) := by ring
        _ = _ := by rw [sq_abs]; unfold M v; ring
    rw [←hh]
    simpa only [mul_assoc] using hB3)


#print axioms par_det_section_error
end
end SevenHomoclinic
