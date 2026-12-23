import ProjectiveTrajectory
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem setup_u_periodic {a b : ℝ} (S : ReturnSetup a b) :
    Function.Periodic S.u S.T := by
  intro t
  change S.B.flow S.z (t+S.T)=S.B.flow S.z t
  rw [add_comm,←flow_add]
  change S.B.flow (S.u S.T) t=S.u t
  rw [setup_base_return]
  rfl

theorem setup_global_path {a b : ℝ} (S : ReturnSetup a b) (t : ℝ) :
    0<(S.u t).1 ∧ 0<(S.u t).2 ∧ S.B.F (S.u t)=normalField a b S.A (S.u t) := by
  have hT : 0<S.T := S.C.loPos.trans (setup_T_mem S).1
  obtain ⟨s,hs,he⟩ := (setup_u_periodic S).exists_mem_Ico hT t 0
  rw [zero_add] at hs
  have hs' : s∈Icc 0 S.T := ⟨hs.1,le_of_lt hs.2⟩
  rw [he]
  exact ⟨(setup_positive_path S s hs').1,(setup_positive_path S s hs').2,
    setup_base_original S s (Icc_subset_Icc_right (le_of_lt (setup_T_mem S).2) hs')⟩

def ReturnSetup.periodicOrbit {a b : ℝ} (S : ReturnSetup a b) : PositivePeriodic a b S.A :=
  ⟨fun t=>(S.u t).1,fun t=>(S.u t).2,S.T,S.C.loPos.trans (setup_T_mem S).1,
    fun t=>congrArg Prod.fst (setup_u_periodic S t),
    fun t=>congrArg Prod.snd (setup_u_periodic S t),
    fun t=>(setup_global_path S t).1,fun t=>(setup_global_path S t).2.1,
    fun t=>by
      have hd : HasDerivAt (fun t=>(S.u t).1) (S.B.F (S.u t)).1 t := (flow_deriv S.B S.z t).fst
      rwa [(setup_global_path S t).2.2] at hd,
    fun t=>by
      have hd : HasDerivAt (fun t=>(S.u t).2) (S.B.F (S.u t)).2 t := (flow_deriv S.B S.z t).snd
      rwa [(setup_global_path S t).2.2] at hd⟩

theorem setup_periodic_nonconstant {a b : ℝ} (S : ReturnSetup a b) :
    NonconstantPeriodic S.periodicOrbit := by
  by_contra! h
  unfold NonconstantPeriodic at h
  push_neg at h
  have hconst (t : ℝ) : S.u t=S.u 0 := Prod.ext (h t).1 (h t).2
  have hd : HasDerivAt S.u (S.B.F (S.u 0)) 0 := flow_deriv S.B S.z 0
  have hh : HasDerivAt S.u 0 0 := by
    have he : S.u=(fun _=>S.u 0) := funext hconst
    rw [he]
    exact hasDerivAt_const _ _
  have he := hd.unique hh
  rw [(setup_global_path S 0).2.2,show S.u 0=S.z from flow_zero _ _] at he
  have hlam : S.lam=0 := by
    unfold ReturnSetup.lam ReturnSetup.vel
    rw [he]
    norm_num
  exact (ne_of_gt (setup_lam_pos S)) hlam

#print axioms setup_u_periodic
#print axioms setup_global_path
#print axioms setup_periodic_nonconstant
end
end SevenHomoclinic
