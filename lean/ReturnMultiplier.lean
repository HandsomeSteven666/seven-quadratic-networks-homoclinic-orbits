import SectionDet
import QuotientLimit
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

def ReturnSetup.traceFun {a b : ℝ} (S : ReturnSetup a b) := fun t=>nTrace a b S.A (S.u t)
def ReturnSetup.detFun {a b : ℝ} (S : ReturnSetup a b) := fun h=>
  det2 (normalField a b S.A (S.u (S.τ h))) (S.v h (S.τ h)-S.u (S.τ h))
def ReturnSetup.returnDelta {a b : ℝ} (S : ReturnSetup a b) := fun h=>(S.v h (S.τ h)).2-S.y

theorem setup_trace_cont {a b : ℝ} (S : ReturnSetup a b) : Continuous S.traceFun := by
  have hu : Continuous S.u := flow_continuous_time S.B S.z
  unfold ReturnSetup.traceFun nTrace nJac11 nJac22
  exact (continuous_const.mul ((continuous_const.mul hu.fst).sub (continuous_const.mul hu.snd))).add
    ((hu.fst.sub (continuous_const.mul hu.snd)).sub continuous_const)

theorem setup_det_transport_error {a b : ℝ} (S : ReturnSetup a b) :
    ∃ M≥0,∀ᶠ h in 𝓝 (0:ℝ),|intFactor S.traceFun (S.τ h)*S.detFun h-S.lam*h|≤M*h^2 := by
  let K := Real.exp ((S.B.L:ℝ)*S.C.R.hi)
  have hK : 0≤K := le_of_lt (Real.exp_pos _)
  have hC : 0≤S.B.C := (norm_nonneg _).trans (S.B.bounded S.z)
  have hhi : 0<S.C.R.hi := S.C.loPos.trans S.C.R.order
  have hu (t : ℝ) (ht : t∈Icc 0 S.C.R.hi) :
      HasDerivAt S.u (normalField a b S.A (S.u t)) t := by
    rw [←setup_base_original S t ht]
    exact flow_deriv S.B S.z t
  obtain ⟨M,hM,herr⟩ := determinant_error_uniform a b S.A S.u S.C.R.hi hhi
    (flow_continuous_time S.B S.z) hu K S.B.C hK hC
    (fun t ht=>by rw [←setup_base_original S t ht]; exact S.B.bounded _)
  refine ⟨M,hM,?_⟩
  filter_upwards [setup_good_eventually S] with h hgood
  have hτ := setup_τ_mem S h hgood
  have hτI : S.τ h∈Icc 0 S.C.R.hi := ⟨le_of_lt (S.C.loPos.trans hτ.1),le_of_lt hτ.2⟩
  have hv (t : ℝ) (ht : t∈Icc 0 S.C.R.hi) :
      HasDerivAt (S.v h) (normalField a b S.A (S.v h t)) t := by
    rw [←setup_near_original S h hgood t ht]
    exact flow_deriv S.B (sectionPoint (S.y+h)) t
  have hh := herr (S.v h) h hv (setup_flow_close S h) (S.τ h) hτI
  change |intFactor S.traceFun (S.τ h)*S.detFun h-det2 (normalField a b S.A (S.u 0)) (S.v h 0-S.u 0)|≤_ at hh
  have h0 : det2 (normalField a b S.A (S.u 0)) (S.v h 0-S.u 0)=S.lam*h := by
    unfold ReturnSetup.u ReturnSetup.v ReturnSetup.lam ReturnSetup.vel
    rw [flow_zero,flow_zero]
    unfold det2 ReturnSetup.z sectionPoint
    dsimp
    ring
  rwa [h0] at hh

theorem setup_return_multiplier (a b : ℝ) (S : ReturnSetup a b) :
    HasDerivAt (localDisp S.C S.A)
      (Real.exp (traceInt S.traceFun S.T)-1) S.y := by
  let α := S.traceFun
  let I := fun h=>intFactor α (S.τ h)
  let c := intFactor α S.T
  have hc : 0<c := Real.exp_pos _
  have hα := setup_trace_cont S
  have hτ : Tendsto S.τ (𝓝[≠] (0:ℝ)) (𝓝 S.T) := (setup_time_tendsto S).mono_left nhdsWithin_le_nhds
  have hI : Tendsto I (𝓝[≠] (0:ℝ)) (𝓝 c) :=
    (intFactor_cont α hα).continuousAt.tendsto.comp hτ
  obtain ⟨M,hM,herr⟩ := setup_det_transport_error S
  have hlim1 : Tendsto (fun h=>(I h*S.detFun h)/h) (𝓝[≠] (0:ℝ)) (𝓝 S.lam) :=
    linear_approx_tendsto _ _ _ hM (herr.filter_mono nhdsWithin_le_nhds)
  have hlim2 : Tendsto (fun h=>S.detFun h/h) (𝓝[≠] (0:ℝ)) (𝓝 (S.lam/c)) := by
    have hdiv := hlim1.div hI (ne_of_gt hc)
    apply hdiv.congr'
    filter_upwards [] with h
    have hIne : I h≠0 := ne_of_gt (Real.exp_pos _)
    change (I h*S.detFun h/h)/(I h)=_
    rw [div_div, mul_comm h (I h), ←div_div, mul_div_cancel_left₀ _ hIne]
  obtain ⟨M',hM',herr'⟩ := setup_det_section_error S
  have hlim3 : Tendsto (fun h=>(S.detFun h-S.lam*S.returnDelta h)/h) (𝓝[≠] (0:ℝ)) (𝓝 0) :=
    quadratic_error_div_tendsto _ _ _ hM' (herr'.filter_mono nhdsWithin_le_nhds)
  have hlim4 : Tendsto (fun h=>S.lam*S.returnDelta h/h) (𝓝[≠] (0:ℝ)) (𝓝 (S.lam/c)) := by
    have hh := hlim2.sub hlim3
    have hh' : Tendsto (fun h=>S.detFun h/h-(S.detFun h-S.lam*S.returnDelta h)/h) (𝓝[≠] (0:ℝ)) (𝓝 (S.lam/c)) := by
      simpa using hh
    apply hh'.congr'
    filter_upwards [] with h
    rw [sub_div]
    ring
  have hlam := ne_of_gt (setup_lam_pos S)
  have hlim5 : Tendsto (fun h=>S.returnDelta h/h) (𝓝[≠] (0:ℝ)) (𝓝 (1/c)) := by
    have hh := hlim4.div_const S.lam
    have he : S.lam/c/S.lam=1/c := by field_simp [hlam,ne_of_gt hc] <;> ring
    rw [he] at hh
    apply hh.congr'
    filter_upwards [] with h
    rw [div_div,mul_comm h S.lam,←div_div,mul_div_cancel_left₀ _ hlam]
  have hc' : 1/c=Real.exp (traceInt α S.T) := by
    unfold c intFactor
    rw [Real.exp_neg,one_div,inv_inv]
  rw [hc'] at hlim5
  have hlim6 := hlim5.sub_const 1
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have h0 : localDisp S.C S.A S.y=0 := (localDisp_eq S.C S.A S.y S.qmem).trans S.fixpoint
  rw [h0]
  simp only [sub_zero,smul_eq_mul]
  apply hlim6.congr'
  have hne : ∀ᶠ h in 𝓝[≠] (0:ℝ),h≠0 := self_mem_nhdsWithin
  filter_upwards [hne,(setup_good_eventually S).filter_mono nhdsWithin_le_nhds] with h hn hgood
  rw [localDisp_eq S.C S.A _ hgood]
  unfold ReturnSetup.returnDelta CycleBox.displacement ReturnSetup.v ReturnSetup.τ ReturnSetup.B
  rw [totalTime_eq S.C _ hgood]
  dsimp
  field_simp [hn]
  <;> ring

#print axioms setup_det_transport_error
#print axioms setup_return_multiplier
end
end SevenHomoclinic
