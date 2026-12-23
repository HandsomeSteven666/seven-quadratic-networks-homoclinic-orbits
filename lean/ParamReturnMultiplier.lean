import ParamSectionDet
open Set Filter
open scoped Topology
namespace SevenHomoclinic
noncomputable section

def ReturnSetup.parDelta {a b : ℝ} (S : ReturnSetup a b) (h : ℝ) :=
  (S.parV h (S.parTime h)).2-S.y

theorem setup_parameter_multiplier {a b : ℝ} (S : ReturnSetup a b) :
    HasDerivAt (fun A=>localDisp S.C A S.y)
      (S.parIntegral S.T/(intFactor S.traceFun S.T*S.lam)) S.A := by
  let I := fun h=>intFactor S.traceFun (S.parTime h)
  let c := intFactor S.traceFun S.T
  let J := S.parIntegral S.T
  have hc : 0<c := Real.exp_pos _
  have hτ : Tendsto S.parTime (𝓝[≠] (0:ℝ)) (𝓝 S.T) := (par_time_tendsto S).mono_left nhdsWithin_le_nhds
  have hI : Tendsto I (𝓝[≠] (0:ℝ)) (𝓝 c) :=
    (intFactor_cont S.traceFun (setup_trace_cont S)).continuousAt.tendsto.comp hτ
  have hJ : Tendsto (fun h=>S.parIntegral (S.parTime h)) (𝓝[≠] (0:ℝ)) (𝓝 J) :=
    (setup_par_integral_cont S).continuousAt.tendsto.comp hτ
  obtain ⟨M,hM,herr⟩ := setup_param_det_transport_error S
  have hlim0 : Tendsto (fun h=>(I h*S.parDet h-h*S.parIntegral (S.parTime h))/h) (𝓝[≠] (0:ℝ)) (𝓝 0) :=
    quadratic_error_div_tendsto _ _ _ hM (herr.filter_mono nhdsWithin_le_nhds)
  have hlim1 : Tendsto (fun h=>I h*S.parDet h/h) (𝓝[≠] (0:ℝ)) (𝓝 J) := by
    have hh := hlim0.add hJ
    rw [zero_add] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with h hn
    have hn' : h≠0 := hn
    field_simp [hn']
    <;> ring
  have hlim2 : Tendsto (fun h=>S.parDet h/h) (𝓝[≠] (0:ℝ)) (𝓝 (J/c)) := by
    have hdiv := hlim1.div hI (ne_of_gt hc)
    apply hdiv.congr'
    filter_upwards [] with h
    have hIne : I h≠0 := ne_of_gt (Real.exp_pos _)
    change (I h*S.parDet h/h)/(I h)=_
    rw [div_div,mul_comm h (I h),←div_div,mul_div_cancel_left₀ _ hIne]
  obtain ⟨M',hM',herr'⟩ := par_det_section_error S
  have hlim3 : Tendsto (fun h=>(S.parDet h-S.lam*S.parDelta h)/h) (𝓝[≠] (0:ℝ)) (𝓝 0) :=
    quadratic_error_div_tendsto _ _ _ hM' (herr'.filter_mono nhdsWithin_le_nhds)
  have hlim4 : Tendsto (fun h=>S.lam*S.parDelta h/h) (𝓝[≠] (0:ℝ)) (𝓝 (J/c)) := by
    have hh := hlim2.sub hlim3
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [] with h
    rw [sub_div]
    ring
  have hlam := ne_of_gt (setup_lam_pos S)
  have hlim5 : Tendsto (fun h=>S.parDelta h/h) (𝓝[≠] (0:ℝ)) (𝓝 (J/(c*S.lam))) := by
    have hh := hlim4.div_const S.lam
    rw [div_div] at hh
    apply hh.congr'
    filter_upwards [] with h
    rw [div_div,mul_comm h S.lam,←div_div,mul_div_cancel_left₀ _ hlam]
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have h0 : localDisp S.C S.A S.y=0 := (localDisp_eq S.C S.A S.y S.qmem).trans S.fixpoint
  simp only [h0,sub_zero,smul_eq_mul]
  apply hlim5.congr'
  filter_upwards [(par_good_eventually S).filter_mono nhdsWithin_le_nhds] with h hgood
  rw [localDisp_eq S.C _ S.y hgood]
  unfold ReturnSetup.parDelta CycleBox.displacement ReturnSetup.parV ReturnSetup.parTime
  rw [totalTime_eq S.C _ hgood]
  unfold ReturnSetup.z
  dsimp
  rw [div_eq_mul_inv,mul_comm]

theorem neutral_parameter_multiplier_negative {a b : ℝ} (S : ReturnSetup a b)
    (hneut : traceInt S.traceFun S.T=0) :
    ∃ d<0,HasDerivAt (fun A=>localDisp S.C A S.y) d S.A := by
  have hd := neutral_parameter_forcing_negative S hneut
  have hd' : S.parIntegral S.T<0 := hd
  exact ⟨_,div_neg_of_neg_of_pos hd' (mul_pos (Real.exp_pos _) (setup_lam_pos S)),setup_parameter_multiplier S⟩

#print axioms setup_parameter_multiplier
#print axioms neutral_parameter_multiplier_negative
end
end SevenHomoclinic
