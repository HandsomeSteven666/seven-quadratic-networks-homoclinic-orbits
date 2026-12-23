import RightEndpoint
import ZhangComparison
import SectionNest
import PrimitiveTrace
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem shifted_setup_state {a b : ℝ} (S : ReturnSetup a b) (B : CycleArches a b S.A) (s : ℝ)
    (hB : B.p=cycleShift S.periodicOrbit s) :
    cycleVec B.p (-s)=sectionPoint S.y := by
  rw [hB]
  change S.u (s+(-s))=S.z
  rw [add_neg_cancel]
  exact flow_zero _ _

theorem no_bad_pair_unconditional (a b : ℝ) (ha : 1<a) (hb : a<b) : NoBadPair a b := by
  intro C A l r hAH hlr hrB hl hr hlf hrf hbad
  have hA : 0<A := (one_div_pos.mpr (sub_pos.mpr hb)).trans hAH
  let S : ReturnSetup a b := ⟨C,A,l,hl,hlf,hA,hlr.trans hrB,ha,hb⟩
  let Q : ReturnSetup a b := ⟨C,A,r,hr,hrf,hA,hrB,ha,hb⟩
  have hSl : 0≤traceInt S.traceFun S.T := by
    have hd := hbad.1
    change 0≤deriv (localDisp S.C S.A) S.y at hd
    rw [(setup_return_multiplier a b S).deriv] at hd
    by_contra! h
    have hh := Real.exp_lt_exp.mpr h
    rw [Real.exp_zero] at hh
    linarith
  have hQr : traceInt Q.traceFun Q.T≤0 := by
    have hd := hbad.2
    change deriv (localDisp Q.C Q.A) Q.y≤0 at hd
    rw [(setup_return_multiplier a b Q).deriv] at hd
    by_contra! h
    have hh := Real.exp_lt_exp.mpr h
    rw [Real.exp_zero] at hh
    linarith
  obtain ⟨s,B,hB⟩ := cycle_arches_from_orbit a b A ha hb hA S.periodicOrbit (setup_periodic_nonconstant S)
  obtain ⟨t,D,hD⟩ := cycle_arches_from_orbit a b A ha hb hA Q.periodicOrbit (setup_periodic_nonconstant Q)
  have hstateB := shifted_setup_state S B s hB
  have hstateD := shifted_setup_state Q D t hD
  have hdis : ∀ v w,cycleVec B.p v≠cycleVec D.p w := by
    intro v w he
    have hshift := cycle_intersection_shift B.p D.p v w he ((-t)-w)
    rw [show w+(-t-w)= -t by ring,hstateD] at hshift
    have hs0 : originalGap B.p (-s)=0 := by
      unfold originalGap
      rw [hstateB]
      unfold heightGap sectionPoint
      dsimp
      ring
    have ht0 : originalGap B.p (v+(-t-w))=0 := by
      unfold originalGap
      rw [hshift]
      unfold heightGap sectionPoint
      dsimp
      ring
    have hsY : B.p.Y (-s)=l := congrArg Prod.snd hstateB
    have htY : B.p.Y (v+(-t-w))=r := congrArg Prod.snd hshift
    have hsame := cycle_section_state_unique B ha hb hA _ _ hs0 ht0
      (by rw [hsY]; exact hlr.trans hrB) (by rw [htY]; exact hrB)
    rw [hstateB,hshift] at hsame
    exact (ne_of_lt hlr) (congrArg Prod.snd hsame)
  have hyB : B.p.Y (-s)=l := congrArg Prod.snd hstateB
  have hyD : D.p.Y (-t)=r := congrArg Prod.snd hstateD
  have hgB : originalGap B.p (-s)=0 := by unfold originalGap; rw [hstateB]; unfold sectionPoint heightGap; dsimp; ring
  have hgD : originalGap D.p (-t)=0 := by unfold originalGap; rw [hstateD]; unfold sectionPoint heightGap; dsimp; ring
  have hmin : cycleLogY B.p 0<cycleLogY D.p 0 := by
    rcases lt_trichotomy (cycleLogY B.p 0) (cycleLogY D.p 0) with h|h|h
    · exact h
    · have hξB : cycleXi B.p 0=1 := by have hh:=B.gap0; rw [cycle_turn_gap] at hh; linarith
      have hξD : cycleXi D.p 0=1 := by have hh:=D.gap0; rw [cycle_turn_gap] at hh; linarith
      exact False.elim (hdis 0 0 (coord_eq_of_pair_eq ha hb B.p D.p 0 0 (hξB.trans hξD.symm) h))
    · have h' := nested_section_order D B ha hb hA (fun v w=>Ne.symm (hdis w v)) h _ _ hgD hgB
        (by rw [hyD]; exact hrB) (by rw [hyB]; exact hlr.trans hrB)
      rw [hyD,hyB] at h'
      exact False.elim (lt_asymm hlr h')
  obtain ⟨n,hn,heB⟩ := setup_trace_multiple S B s hB
  obtain ⟨m,hm,heD⟩ := setup_trace_multiple Q D t hD
  rw [primitive_damping_divergence B ha hb hA] at heB
  rw [primitive_damping_divergence D ha hb hA] at heD
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have hBsign : (∫ t in (0:ℝ)..B.T,cycleSpeed B.p t*lienardDamping (projEps a b) (projTheta a b A) (cycleXi B.p t))≤0 := by
    by_contra! h
    have hh := mul_neg_of_pos_of_neg hn' (neg_neg_of_pos h)
    linarith only [hSl,heB,hh]
  have hDsign : 0≤(∫ t in (0:ℝ)..D.T,cycleSpeed D.p t*lienardDamping (projEps a b) (projTheta a b A) (cycleXi D.p t)) := by
    by_contra! h
    have hh := mul_pos hm' (neg_pos.mpr h)
    linarith only [hQr,heD,hh]
  have hh := nested_damping_strict B D ha hb hAH hdis hmin hDsign
  linarith

/-- Exact original normalized existence of a genuine positive nonconstant
homoclinic orbit for every pair of slopes 1<a<b. -/
theorem normalized_existence_unconditional : NormalizedExistence :=
  normalized_existence_of_no_bad_pair no_bad_pair_unconditional

/-- The original seven-network open problem: all seven physical systems have
positive finite rate constants and a genuine positive saddle homoclinic orbit. -/
theorem seven_networks_homoclinic_unconditional (n : Fin 7) :
    ∃ h : ℝ, 1<h ∧ h≤(Real.sqrt (3*nq n)+Real.sqrt (3*nq n-1))^2 ∧
      0<2*nr n*h/(3*nq n) ∧ 0<1/(3*ns n*h) ∧
      Nonempty (PositiveHomoclinic
        (physF (nc n) (2*nr n*h/(3*nq n)) 1 (1/(3*ns n*h)))
        (physG (nr n) (ns n) 1 1 (1/(3*ns n*h)))
        (Sx (3*nq n/2)/nr n) (3*h*Sy (3*nq n/2))) :=
  seven_networks_of_normalized normalized_existence_unconditional n

#print axioms no_bad_pair_unconditional
#print axioms normalized_existence_unconditional
#print axioms seven_networks_homoclinic_unconditional
end
end SevenHomoclinic
