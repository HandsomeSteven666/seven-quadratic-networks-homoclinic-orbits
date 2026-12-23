import SetupPeriodic
open Set Filter MeasureTheory
namespace SevenHomoclinic
noncomputable section

theorem periodic_integral_derivative_zero (F D : ℝ→ℝ) (T : ℝ)
    (hp : Function.Periodic F T) (hd : ∀ t,HasDerivAt F (D t) t)
    (hc : Continuous D) : (∫ t in (0:ℝ)..T,D t)=0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hd t) (hc.intervalIntegrable _ _)]
  have hh := hp 0
  rw [zero_add] at hh
  rw [hh,sub_self]

theorem periodic_log_integral_zero (X D : ℝ→ℝ) (T : ℝ)
    (hp : Function.Periodic X T) (hX : ∀ t,0<X t)
    (hd : ∀ t,HasDerivAt X (D t) t) (hc : Continuous D) :
    (∫ t in (0:ℝ)..T,D t/X t)=0 := by
  have hxc : Continuous X := continuous_iff_continuousAt.mpr (fun t=>(hd t).continuousAt)
  apply periodic_integral_derivative_zero (fun t=>Real.log (X t)) _ T
    (fun t=>congrArg Real.log (hp t))
    (fun t=>by
      convert (Real.hasDerivAt_log (ne_of_gt (hX t))).comp t (hd t) using 1
      ring)
  exact hc.div hxc (fun t=>ne_of_gt (hX t))

theorem cycle_f_cont {a b A : ℝ} (p : PositivePeriodic a b A) :
    Continuous (fun t=>f a b A (p.X t) (p.Y t)) := by
  have hx : Continuous p.X := continuous_iff_continuousAt.mpr (fun t=>(p.dX t).continuousAt)
  have hy : Continuous p.Y := continuous_iff_continuousAt.mpr (fun t=>(p.dY t).continuousAt)
  unfold f
  fun_prop

theorem cycle_g_cont {a b A : ℝ} (p : PositivePeriodic a b A) :
    Continuous (fun t=>g (p.X t) (p.Y t)) := by
  have hx : Continuous p.X := continuous_iff_continuousAt.mpr (fun t=>(p.dX t).continuousAt)
  have hy : Continuous p.Y := continuous_iff_continuousAt.mpr (fun t=>(p.dY t).continuousAt)
  unfold g
  fun_prop

theorem cycle_logX_zero {a b A : ℝ} (p : PositivePeriodic a b A) :
    (∫ t in (0:ℝ)..p.T,f a b A (p.X t) (p.Y t)/p.X t)=0 :=
  periodic_log_integral_zero p.X _ p.T p.periodicX p.positiveX p.dX (cycle_f_cont p)

theorem cycle_logY_zero {a b A : ℝ} (p : PositivePeriodic a b A) :
    (∫ t in (0:ℝ)..p.T,g (p.X t) (p.Y t)/p.Y t)=0 :=
  periodic_log_integral_zero p.Y _ p.T p.periodicY p.positiveY p.dY (cycle_g_cont p)

theorem cycle_gamma_integral_zero (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) :
    (∫ t in (0:ℝ)..p.T,cycleSpeed p t*projGamma (projEps a b) (cycleXi p t))=0 := by
  have h (t : ℝ) :
      cycleSpeed p t*projGamma (projEps a b) (cycleXi p t)=f a b A (p.X t) (p.Y t)/p.X t := by
    have hv := proj_vector_actual a b A (p.X t) (p.Y t) ha hb hA (p.positiveX t) (p.positiveY t)
      (periodic_strict_saddle_strip a b A ha hb hA p hn t)
    dsimp only at hv
    unfold cycleSpeed cycleXi
    have hv2 := hv.2
    rw [neg_div,mul_neg] at hv2
    exact (neg_inj.mp hv2).symm
  simp_rw [h]
  exact cycle_logX_zero p

theorem cycle_damping_cont (a b A : ℝ) (ha : 1<a) (hb : a<b) (p : PositivePeriodic a b A) :
    Continuous (fun t=>cycleSpeed p t*lienardDamping (projEps a b) (projTheta a b A) (cycleXi p t)) := by
  have hx : Continuous p.X := continuous_iff_continuousAt.mpr (fun t=>(p.dX t).continuousAt)
  have hy : Continuous p.Y := continuous_iff_continuousAt.mpr (fun t=>(p.dY t).continuousAt)
  have hxi : Continuous (cycleXi p) := by
    unfold cycleXi projXi
    exact (continuous_const.sub ((continuous_const.mul hy).div hx (fun t=>ne_of_gt (p.positiveX t)))).div_const _
  have hw : Continuous (cycleSpeed p) := by
    unfold cycleSpeed projSpeed
    exact (continuous_const.mul hy).div_const _
  exact hw.mul (continuous_const.mul (continuous_const.sub hxi))

theorem cycle_damping_divergence (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) :
    (∫ t in (0:ℝ)..p.T,nTrace a b A (p.X t,p.Y t)) =
      -(∫ t in (0:ℝ)..p.T,cycleSpeed p t*lienardDamping (projEps a b) (projTheta a b A) (cycleXi p t)) := by
  have hx : Continuous p.X := continuous_iff_continuousAt.mpr (fun t=>(p.dX t).continuousAt)
  have hy : Continuous p.Y := continuous_iff_continuousAt.mpr (fun t=>(p.dY t).continuousAt)
  have hf : Continuous (fun t=>f a b A (p.X t) (p.Y t)/p.X t) := (cycle_f_cont p).div hx (fun t=>ne_of_gt (p.positiveX t))
  have hg : Continuous (fun t=>g (p.X t) (p.Y t)/p.Y t) := (cycle_g_cont p).div hy (fun t=>ne_of_gt (p.positiveY t))
  have hf2 : Continuous (fun t=>(2:ℝ)*(f a b A (p.X t) (p.Y t)/p.X t)) := continuous_const.mul hf
  have hd := (cycle_damping_cont a b A ha hb p).neg
  have h (t : ℝ) :
      nTrace a b A (p.X t,p.Y t) =
        -(cycleSpeed p t*lienardDamping (projEps a b) (projTheta a b A) (cycleXi p t))+
          2*(f a b A (p.X t) (p.Y t)/p.X t)+g (p.X t) (p.Y t)/p.Y t := by
    rw [divergence_projective_identity a b A _ _ ha hb hA (p.positiveX t) (p.positiveY t)]
    unfold cycleSpeed cycleXi
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_add ((hd.add hf2).intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_add (hd.intervalIntegrable _ _) (hf2.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul,cycle_logX_zero,cycle_logY_zero,intervalIntegral.integral_neg]
  ring

theorem setup_damping_divergence {a b : ℝ} (S : ReturnSetup a b) :
    traceInt S.traceFun S.T =
      -(∫ t in (0:ℝ)..S.T,cycleSpeed S.periodicOrbit t*
        lienardDamping (projEps a b) (projTheta a b S.A) (cycleXi S.periodicOrbit t)) :=
  cycle_damping_divergence a b S.A S.aGt S.bGt S.positiveA S.periodicOrbit

#print axioms cycle_gamma_integral_zero
#print axioms cycle_damping_divergence
#print axioms setup_damping_divergence
end
end SevenHomoclinic
