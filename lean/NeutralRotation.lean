import ParamReturnSetup
open Set Filter
open scoped Topology
namespace SevenHomoclinic
noncomputable section

def ReturnSetup.shiftCoord {a b : ℝ} (S : ReturnSetup a b) (t : ℝ) :=
  projLogY (projQ a b) (projC a b) (S.u t).1
def ReturnSetup.shiftPath {a b : ℝ} (S : ReturnSetup a b) (t : ℝ) :=
  shiftVector S.A (kappa (S.shiftCoord t)) (S.u t)
def ReturnSetup.shiftPathD {a b : ℝ} (S : ReturnSetup a b) (t : ℝ) :=
  shiftDeriv a b S.A (kappa (S.shiftCoord t)) (kappaPrime (S.shiftCoord t)) (S.u t)
def ReturnSetup.paramForcing {a b : ℝ} (S : ReturnSetup a b) (t : ℝ) :=
  det2 (normalField a b S.A (S.u t)) (parameterField a b (S.u t))
def ReturnSetup.correctedForcing {a b : ℝ} (S : ReturnSetup a b) (t : ℝ) :=
  det2 (normalField a b S.A (S.u t))
    (parameterField a b (S.u t)+nJacApply a b S.A (S.u t) (S.shiftPath t)-S.shiftPathD t)

theorem setup_shiftcoord_deriv {a b : ℝ} (S : ReturnSetup a b) (t : ℝ) :
    HasDerivAt S.shiftCoord (-f a b S.A (S.u t).1 (S.u t).2/(S.u t).1) t := by
  let p := S.periodicOrbit
  have hh := (cycle_projective_derivatives a b S.A S.aGt S.bGt S.positiveA p (setup_periodic_nonconstant S) t).2.2
  have hs := periodic_strict_saddle_strip a b S.A S.aGt S.bGt S.positiveA p (setup_periodic_nonconstant S) t
  have hv := proj_vector_actual a b S.A (p.X t) (p.Y t) S.aGt S.bGt S.positiveA
    (p.positiveX t) (p.positiveY t) hs
  dsimp only at hv
  change HasDerivAt (cycleLogY p) (-f a b S.A (p.X t) (p.Y t)/p.X t) t
  rw [hv.2]
  exact hh

theorem setup_u_original_deriv {a b : ℝ} (S : ReturnSetup a b) (t : ℝ) :
    HasDerivAt S.u (normalField a b S.A (S.u t)) t := by
  rw [←(setup_global_path S t).2.2]
  exact flow_deriv _ _ _

theorem setup_shiftpath_deriv {a b : ℝ} (S : ReturnSetup a b) (t : ℝ) :
    HasDerivAt S.shiftPath (S.shiftPathD t) t := by
  have hc := ((kappa_deriv (S.shiftCoord t)).comp t (setup_shiftcoord_deriv S t)).neg.div_const S.A
  have hh := hc.smul (setup_u_original_deriv S t)
  convert hh using 1
  unfold ReturnSetup.shiftPathD shiftDeriv
  apply Prod.ext <;> dsimp <;> ring

theorem setup_corrected_forcing_sign {a b : ℝ} (S : ReturnSetup a b) (t : ℝ) :
    S.correctedForcing t≤0 ∧
      (projXi (projQ a b) (projEps a b) (S.u t).1 (S.u t).2≠1→S.correctedForcing t<0) := by
  have hpos := setup_global_path S t
  have hs := periodic_strict_saddle_strip a b S.A S.aGt S.bGt S.positiveA S.periodicOrbit
    (setup_periodic_nonconstant S) t
  have h := corrected_parameter_det_sign a b S.A (S.u t).1 (S.u t).2 S.aGt S.bGt S.positiveA hpos.1 hpos.2.1 hs
  simpa [ReturnSetup.correctedForcing,ReturnSetup.shiftPath,ReturnSetup.shiftPathD,ReturnSetup.shiftCoord] using h

theorem setup_corrected_forcing_strict_zero {a b : ℝ} (S : ReturnSetup a b) :
    S.correctedForcing 0<0 := by
  apply (setup_corrected_forcing_sign S 0).2
  intro h
  have hh := projective_f_identity a b S.A (S.u 0).1 (S.u 0).2 S.aGt S.bGt (setup_global_path S 0).1
  rw [h] at hh
  norm_num at hh
  have hf := hh.resolve_right (ne_of_gt (setup_global_path S 0).1)
  rw [show S.u 0=S.z from flow_zero _ _] at hf
  have hg : g S.z.1 S.z.2=0 := by unfold ReturnSetup.z sectionPoint g; dsimp; ring
  have h0 : S.lam=0 := by
    unfold ReturnSetup.lam ReturnSetup.vel normalField
    dsimp
    rw [hf,hg,sub_self]
  exact (ne_of_gt (setup_lam_pos S)) h0

theorem setup_forcing_cont {a b : ℝ} (S : ReturnSetup a b) :
    Continuous S.paramForcing ∧ Continuous S.correctedForcing := by
  have hu : Continuous S.u := flow_continuous_time S.B S.z
  have hF : Continuous (fun t=>normalField a b S.A (S.u t)) := by unfold normalField f g; fun_prop
  have hP : Continuous (fun t=>parameterField a b (S.u t)) := by unfold parameterField; fun_prop
  have hy : Continuous S.shiftCoord := continuous_iff_continuousAt.mpr
    (fun t=>(setup_shiftcoord_deriv S t).continuousAt)
  have hk : Continuous (fun t=>kappa (S.shiftCoord t)) :=
    (continuous_iff_continuousAt.mpr (fun y=>(kappa_deriv y).continuousAt)).comp hy
  have hkp : Continuous (fun t=>kappaPrime (S.shiftCoord t)) := kappaPrime_cont.comp hy
  have hK : Continuous S.shiftPath := by
    unfold ReturnSetup.shiftPath shiftVector
    exact (hk.neg.div_const _).smul hu
  have hKD : Continuous S.shiftPathD := by
    unfold ReturnSetup.shiftPathD shiftDeriv
    have hh : Continuous (fun t=>kappaPrime (S.shiftCoord t)*f a b S.A (S.u t).1 (S.u t).2/(S.A*(S.u t).1)) := by
      have hF1 : Continuous (fun t=>f a b S.A (S.u t).1 (S.u t).2) := hF.fst
      apply (hkp.mul hF1).div (continuous_const.mul hu.fst)
      intro t
      exact ne_of_gt (mul_pos S.positiveA (setup_global_path S t).1)
    exact ((hk.neg.div_const _).smul hF).add (hh.smul hu)
  have hJK : Continuous (fun t=>nJacApply a b S.A (S.u t) (S.shiftPath t)) := by
    unfold nJacApply nJac11 nJac12 nJac21 nJac22
    fun_prop
  constructor
  · unfold ReturnSetup.paramForcing det2
    exact (hF.fst.mul hP.snd).sub (hF.snd.mul hP.fst)
  · unfold ReturnSetup.correctedForcing det2
    have hh := (hP.add hJK).sub hKD
    exact (hF.fst.mul hh.snd).sub (hF.snd.mul hh.fst)

theorem setup_shifted_det_deriv {a b : ℝ} (S : ReturnSetup a b) (t : ℝ) :
    HasDerivAt (fun t=>intFactor S.traceFun t*det2 (normalField a b S.A (S.u t)) (S.shiftPath t))
      (intFactor S.traceFun t*(S.paramForcing t-S.correctedForcing t)) t := by
  let F := fun t=>normalField a b S.A (S.u t)
  have hdF := normal_tangent_derivative_at a b S.A S.u t (setup_u_original_deriv S t)
  have hdK := setup_shiftpath_deriv S t
  have hF1 : HasDerivAt (fun t=>(F t).1) (nJacApply a b S.A (S.u t) (F t)).1 t := hdF.fst
  have hF2 : HasDerivAt (fun t=>(F t).2) (nJacApply a b S.A (S.u t) (F t)).2 t := hdF.snd
  have hK1 : HasDerivAt (fun t=>(S.shiftPath t).1) (S.shiftPathD t).1 t := hdK.fst
  have hK2 : HasDerivAt (fun t=>(S.shiftPath t).2) (S.shiftPathD t).2 t := hdK.snd
  have hh := (hF1.mul hK2).sub (hF2.mul hK1)
  have hdet : HasDerivAt (fun t=>det2 (F t) (S.shiftPath t))
      (det2 (nJacApply a b S.A (S.u t) (F t)) (S.shiftPath t)+det2 (F t) (S.shiftPathD t)) t := by
    convert hh using 1
    unfold det2
    dsimp [F]
    ring
  have hI := intFactor_deriv S.traceFun (setup_trace_cont S) t
  convert hI.mul hdet using 1
  have he := det_transport a b S.A (S.u t) (F t) (S.shiftPath t)
  unfold ReturnSetup.paramForcing ReturnSetup.correctedForcing ReturnSetup.traceFun
  change _ = _
  unfold det2 at he ⊢
  dsimp [F] at he ⊢
  linear_combination (-intFactor (fun s=>nTrace a b S.A (S.u s)) t)*he

theorem neutral_parameter_forcing_negative {a b : ℝ} (S : ReturnSetup a b)
    (hneut : traceInt S.traceFun S.T=0) :
    (∫ t in (0:ℝ)..S.T,intFactor S.traceFun t*S.paramForcing t)<0 := by
  have hT := S.C.loPos.trans (setup_T_mem S).1
  obtain ⟨hp,hc⟩ := setup_forcing_cont S
  have hI := intFactor_cont S.traceFun (setup_trace_cont S)
  have hp' := hI.mul hp
  have hc' := hI.mul hc
  have hdiff := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _=>setup_shifted_det_deriv S t) ((hI.mul (hp.sub hc)).intervalIntegrable 0 S.T)
  have hIT : intFactor S.traceFun S.T=1 := by unfold intFactor; rw [hneut,neg_zero,Real.exp_zero]
  have hI0 := intFactor_zero S.traceFun
  have hreturn : S.u S.T=S.u 0 := (setup_base_return S).trans (flow_zero _ _).symm
  have hKreturn : S.shiftPath S.T=S.shiftPath 0 := by
    unfold ReturnSetup.shiftPath ReturnSetup.shiftCoord
    rw [hreturn]
  simp only [hIT,hI0,hreturn,hKreturn,one_mul,sub_self] at hdiff
  have he (t : ℝ) : intFactor S.traceFun t*(S.paramForcing t-S.correctedForcing t)=
      intFactor S.traceFun t*S.paramForcing t-intFactor S.traceFun t*S.correctedForcing t := by ring
  simp_rw [he] at hdiff
  rw [intervalIntegral.integral_sub (hp'.intervalIntegrable _ _) (hc'.intervalIntegrable _ _)] at hdiff
  have hneg := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hT hc'.continuousOn continuous_const.continuousOn
    (fun t _=>mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (setup_corrected_forcing_sign S t).1)
    ⟨0,⟨le_rfl,hT.le⟩,mul_neg_of_pos_of_neg (Real.exp_pos _) (setup_corrected_forcing_strict_zero S)⟩
  simp only [intervalIntegral.integral_zero] at hneg
  linarith

#print axioms setup_shiftpath_deriv
#print axioms setup_corrected_forcing_sign
#print axioms setup_shifted_det_deriv
#print axioms neutral_parameter_forcing_negative
end
end SevenHomoclinic
