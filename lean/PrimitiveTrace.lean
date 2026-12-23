import PlanarCycleArches
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem primitive_damping_divergence {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b)
    (hA : 0<A) :
    (∫ t in (0:ℝ)..B.T,nTrace a b A (cycleVec B.p t))=
      -(∫ t in (0:ℝ)..B.T,cycleSpeed B.p t*lienardDamping (projEps a b) (projTheta a b A) (cycleXi B.p t)) := by
  let p := B.p
  have hx : Continuous p.X := continuous_iff_continuousAt.mpr (fun t=>(p.dX t).continuousAt)
  have hy : Continuous p.Y := continuous_iff_continuousAt.mpr (fun t=>(p.dY t).continuousAt)
  have hf : Continuous (fun t=>f a b A (p.X t) (p.Y t)/p.X t) := (cycle_f_cont p).div hx (fun t=>ne_of_gt (p.positiveX t))
  have hg : Continuous (fun t=>g (p.X t) (p.Y t)/p.Y t) := (cycle_g_cont p).div hy (fun t=>ne_of_gt (p.positiveY t))
  have hf2 : Continuous (fun t=>(2:ℝ)*(f a b A (p.X t) (p.Y t)/p.X t)) := continuous_const.mul hf
  have hd := (cycle_damping_cont a b A ha hb p).neg
  have hfx : (∫ t in (0:ℝ)..B.T,f a b A (p.X t) (p.Y t)/p.X t)=0 :=
    periodic_log_integral_zero p.X _ B.T (fun t=>congrArg Prod.fst (B.periodic t)) p.positiveX p.dX (cycle_f_cont p)
  have hgy : (∫ t in (0:ℝ)..B.T,g (p.X t) (p.Y t)/p.Y t)=0 :=
    periodic_log_integral_zero p.Y _ B.T (fun t=>congrArg Prod.snd (B.periodic t)) p.positiveY p.dY (cycle_g_cont p)
  have he (t : ℝ) : nTrace a b A (cycleVec p t)=
      -(cycleSpeed p t*lienardDamping (projEps a b) (projTheta a b A) (cycleXi p t))+
        2*(f a b A (p.X t) (p.Y t)/p.X t)+g (p.X t) (p.Y t)/p.Y t := by
    change nTrace a b A (p.X t,p.Y t)=_
    rw [divergence_projective_identity a b A _ _ ha hb hA (p.positiveX t) (p.positiveY t)]
    unfold cycleSpeed cycleXi
    ring
  change (∫ t in (0:ℝ)..B.T,nTrace a b A (cycleVec p t))=_
  simp_rw [he]
  rw [intervalIntegral.integral_add ((hd.add hf2).intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_add (hd.intervalIntegrable _ _) (hf2.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul,hfx,hgy,intervalIntegral.integral_neg]
  ring

theorem setup_trace_multiple {a b : ℝ} (S : ReturnSetup a b) (B : CycleArches a b S.A) (s : ℝ)
    (hB : B.p=cycleShift S.periodicOrbit s) :
    ∃ n : ℤ,0<n ∧ traceInt S.traceFun S.T =
      (n:ℝ)*(∫ t in (0:ℝ)..B.T,nTrace a b S.A (cycleVec B.p t)) := by
  have hF : Continuous (nTrace a b S.A) := by unfold nTrace nJac11 nJac22; fun_prop
  have hp := B.periodic
  have hi := B.injective
  rw [hB] at hp hi
  obtain ⟨n,hn,he⟩ := shifted_cycle_integral_multiple S.periodicOrbit s B.T B.posT hp hi _ hF
  refine ⟨n,hn,?_⟩
  rw [hB]
  exact he

#print axioms primitive_damping_divergence
#print axioms setup_trace_multiple
end
end SevenHomoclinic
