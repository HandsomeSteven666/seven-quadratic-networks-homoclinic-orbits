import DivergenceReduction
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open scoped Topology
open Set Filter MeasureTheory
namespace SevenHomoclinic
noncomputable section

theorem setup_positive_path {a b : ℝ} (S : ReturnSetup a b) (t : ℝ) (ht : t∈Icc 0 S.T) :
    0<(S.u t).1 ∧ 0<(S.u t).2 :=
  S.C.positivePath _ S.qmem t (Icc_subset_Icc_right (le_of_lt (setup_T_mem S).2) ht)

theorem setup_logheight_integral_zero {a b : ℝ} (S : ReturnSetup a b) :
    (∫ t in (0:ℝ)..S.T, (S.u t).1-(S.u t).2-1)=0 := by
  have hT : 0<S.T := S.C.loPos.trans (setup_T_mem S).1
  have hd (t : ℝ) (ht : t∈Icc 0 S.T) :
      HasDerivAt (fun s=>Real.log (S.u s).2) ((S.u t).1-(S.u t).2-1) t := by
    have ht' : t∈Icc 0 S.C.R.hi := Icc_subset_Icc_right (le_of_lt (setup_T_mem S).2) ht
    have hy := (setup_positive_path S t ht).2
    have hh : HasDerivAt (fun s=>(S.u s).2) (S.B.F (S.u t)).2 t := (flow_deriv S.B S.z t).snd
    rw [setup_base_original S t ht'] at hh
    have hh' := (Real.hasDerivAt_log (ne_of_gt hy)).comp t hh
    convert hh' using 1
    unfold normalField g
    dsimp
    field_simp [ne_of_gt hy]
  have hu : Continuous S.u := flow_continuous_time S.B S.z
  have hc : Continuous (fun t=>(S.u t).1-(S.u t).2-1) := (hu.fst.sub hu.snd).sub continuous_const
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun t=>Real.log (S.u t).2) (f':=fun t=>(S.u t).1-(S.u t).2-1)
      (fun t ht=>hd t (by rwa [uIcc_of_le (le_of_lt hT)] at ht)) (hc.intervalIntegrable _ _)
  dsimp only at hh
  rw [setup_base_return,show S.u 0=S.z from flow_zero _ _] at hh
  simpa using hh

theorem setup_trace_mean {a b : ℝ} (S : ReturnSetup a b) :
    traceInt S.traceFun S.T =
      2*S.A*S.T-(S.A*(a+b-2)+1)*(∫ t in (0:ℝ)..S.T,(S.u t).2) := by
  have hu : Continuous S.u := flow_continuous_time S.B S.z
  have he (t : ℝ) :
      S.traceFun t = (2*S.A+1)*((S.u t).1-(S.u t).2-1)+
        (2*S.A-(S.A*(a+b-2)+1)*(S.u t).2) := by
    unfold ReturnSetup.traceFun nTrace nJac11 nJac22
    ring
  unfold traceInt
  simp_rw [he]
  have hc1 : Continuous (fun t=>(2*S.A+1)*((S.u t).1-(S.u t).2-1)) :=
    continuous_const.mul ((hu.fst.sub hu.snd).sub continuous_const)
  have hc2 : Continuous (fun t=>2*S.A-(S.A*(a+b-2)+1)*(S.u t).2) :=
    continuous_const.sub (continuous_const.mul hu.snd)
  have hc3 : Continuous (fun t=>(S.A*(a+b-2)+1)*(S.u t).2) :=
    continuous_const.mul hu.snd
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul,setup_logheight_integral_zero,mul_zero,zero_add]
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hc3.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const,intervalIntegral.integral_const_mul]
  simp
  ring

#print axioms setup_logheight_integral_zero
#print axioms setup_trace_mean
end
end SevenHomoclinic
