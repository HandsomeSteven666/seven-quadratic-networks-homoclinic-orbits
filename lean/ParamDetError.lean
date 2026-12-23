import ParamDetDerivative
open Set Filter
open scoped Topology
namespace SevenHomoclinic
noncomputable section

def ReturnSetup.parDet {a b : ℝ} (S : ReturnSetup a b) (h : ℝ) :=
  det2 (normalField a b S.A (S.u (S.parTime h))) (S.parV h (S.parTime h)-S.u (S.parTime h))
def ReturnSetup.parIntegral {a b : ℝ} (S : ReturnSetup a b) (t : ℝ) :=
  traceInt (fun t=>intFactor S.traceFun t*S.paramForcing t) t

theorem setup_base_location_bound {a b : ℝ} (S : ReturnSetup a b) :
    ∃ R≥0,∀ t,‖S.u t‖≤R := by
  let R := max (b/(a-1)) (Sy a)
  have hR : 0≤R := le_of_lt ((one_div_pos.mpr (sub_pos.mpr S.aGt)).trans_le (le_max_right _ _))
  refine ⟨R,hR,?_⟩
  intro t
  have h := strict_periodic_rectangle a b S.A S.aGt S.bGt S.positiveA S.periodicOrbit (setup_periodic_nonconstant S) t
  have hp := setup_global_path S t
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp.1,abs_of_pos hp.2.1]
  exact max_le (h.1.le.trans (le_max_left _ _)) (h.2.le.trans (le_max_right _ _))

theorem setup_par_integral_cont {a b : ℝ} (S : ReturnSetup a b) : Continuous S.parIntegral :=
  continuous_iff_continuousAt.mpr (fun t=>(traceInt_deriv _ ((intFactor_cont S.traceFun (setup_trace_cont S)).mul (setup_forcing_cont S).1) t).continuousAt)

theorem setup_param_det_transport_error {a b : ℝ} (S : ReturnSetup a b) :
    ∃ M≥0,∀ᶠ h in 𝓝 (0:ℝ),|intFactor S.traceFun (S.parTime h)*S.parDet h-
      h*S.parIntegral (S.parTime h)|≤M*h^2 := by
  obtain ⟨K,hK,hclose⟩ := par_flow_close S
  obtain ⟨U,hU,hUb⟩ := setup_base_location_bound S
  have hhi : 0<S.C.R.hi := S.C.loPos.trans S.C.R.order
  obtain ⟨I,hI,hIb⟩ := intFactor_bound S.traceFun (setup_trace_cont S) S.C.R.hi hhi.le
  let V := S.B.C
  have hV : 0≤V := (norm_nonneg _).trans (S.B.bounded S.z)
  let R := max (|S.A| * (1+|a|)*(1+|b|)) 2
  have hR : 0≤R := (by norm_num : (0:ℝ)≤2).trans (le_max_right _ _)
  let Lp := 2*(1+|a|)*(1+|b|)*(U+K)
  have hLp : 0≤Lp := by positivity
  let E := R*K^2+Lp*K
  have hE : 0≤E := add_nonneg (mul_nonneg hR (sq_nonneg _)) (mul_nonneg hLp hK)
  let M := I*(2*V*E)*S.C.R.hi
  have hM : 0≤M := by positivity
  refine ⟨M,hM,?_⟩
  filter_upwards [par_good_eventually S,Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1)] with h hg hb
  have hsmall : |h|≤1 := le_of_lt (by simpa [Metric.mem_ball,Real.dist_eq] using hb)
  have hτ := par_time_mem S h hg
  have hτI : S.parTime h∈Icc 0 S.C.R.hi := ⟨(S.C.loPos.trans hτ.1).le,hτ.2.le⟩
  let D := fun t=>det2 (normalField a b S.A (S.u t)) (S.parV h t-S.u t)
  let Δ := fun t=>S.parV h t-S.u t
  let err := fun t=>nRem a b S.A (Δ t)+h • (parameterField a b (S.parV h t)-parameterField a b (S.u t))
  let G := fun t=>intFactor S.traceFun t*D t-h*S.parIntegral t
  have hD (t : ℝ) (ht : t∈Icc 0 S.C.R.hi) :
      HasDerivAt D (S.traceFun t*D t+h*S.paramForcing t+det2 (normalField a b S.A (S.u t)) (err t)) t :=
    parameter_det_derivative_at a b S.A h S.u (S.parV h) t (setup_u_original_deriv S t) (par_near_original S h hg t ht)
  have hG (t : ℝ) (ht : t∈Icc 0 S.C.R.hi) :
      HasDerivAt G (intFactor S.traceFun t*det2 (normalField a b S.A (S.u t)) (err t)) t := by
    have hh := ((intFactor_deriv S.traceFun (setup_trace_cont S) t).mul (hD t ht)).sub
      ((traceInt_deriv _ ((intFactor_cont S.traceFun (setup_trace_cont S)).mul (setup_forcing_cont S).1) t).const_mul h)
    convert hh using 1
    ring
  have herr (t : ℝ) (ht : t∈Icc 0 S.C.R.hi) :
      ‖err t‖≤E*h^2 := by
    have hΔ := hclose h t ht
    have hΔ2 : ‖Δ t‖^2≤K^2*h^2 := by
      have hh := pow_le_pow_left₀ (norm_nonneg _) hΔ 2
      simpa [Δ,mul_pow,sq_abs] using hh
    have hu := hUb t
    have hv : ‖S.parV h t‖≤U+K := by
      have hh := norm_add_le (Δ t) (S.u t)
      have he : Δ t+S.u t=S.parV h t := by unfold Δ; abel
      rw [he] at hh
      exact hh.trans (add_le_add (hΔ.trans (by simpa using mul_le_mul_of_nonneg_left hsmall hK)) hu |>.trans_eq (add_comm _ _))
    have hrem := (normal_remainder_bound a b S.A (Δ t)).trans (mul_le_mul_of_nonneg_left hΔ2 hR)
    have hp := parameter_lip_bounded a b (U+K) (add_nonneg hU hK) (S.u t) (S.parV h t)
      (hu.trans (by linarith)) hv
    have hpd : ‖parameterField a b (S.parV h t)-parameterField a b (S.u t)‖≤Lp*K*|h| := by
      refine hp.trans ?_
      calc
        _ ≤ Lp*(K*|h|) := mul_le_mul_of_nonneg_left hΔ hLp
        _ = _ := by ring
    unfold err
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    have hh := add_le_add hrem (mul_le_mul_of_nonneg_left hpd (abs_nonneg h))
    exact hh.trans_eq (by unfold E; rw [←sq_abs h]; ring)
  have hbound (t : ℝ) (ht : t∈Icc 0 S.C.R.hi) :
      ‖intFactor S.traceFun t*det2 (normalField a b S.A (S.u t)) (err t)‖≤I*(2*V*E)*h^2 := by
    have hF : ‖normalField a b S.A (S.u t)‖≤V := by rw [←setup_base_original S t ht]; exact S.B.bounded _
    have hh := (det_bound (normalField a b S.A (S.u t)) (err t)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hF (by norm_num)) (herr t ht)
        (norm_nonneg _) (by positivity))
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (hIb t ht) hh (abs_nonneg _) hI.le).trans_eq (by ring)
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' (f:=G)
    (f':=fun t=>intFactor S.traceFun t*det2 (normalField a b S.A (S.u t)) (err t))
    (a:=0) (b:=S.parTime h)
    (fun t ht=>(hG t (Icc_subset_Icc_right hτI.2 ht)).hasDerivWithinAt)
    (fun t ht=>hbound t (Icc_subset_Icc_right hτI.2 (Ico_subset_Icc_self ht)))
    (S.parTime h) ⟨hτI.1,le_rfl⟩
  have hG0 : G 0=0 := by
    unfold G D ReturnSetup.parIntegral traceInt ReturnSetup.parV ReturnSetup.u
    rw [flow_zero,flow_zero,sub_self]
    simp [det2]
  rw [hG0,sub_zero,Real.norm_eq_abs,sub_zero] at hh
  change |G (S.parTime h)|≤M*h^2
  exact hh.trans (calc
    _ ≤ I*(2*V*E)*h^2*S.C.R.hi := mul_le_mul_of_nonneg_left hτI.2 (by positivity)
    _ = _ := by unfold M; ring)

#print axioms setup_base_location_bound
#print axioms setup_param_det_transport_error
end
end SevenHomoclinic
