import TrapSol
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

structure CriticalCurve where
  U : ℝ→ℝ
  V : ℝ→ℝ
  cont : Continuous (fun t => (U t,V t))

def CriticalCurve.z (s : CriticalCurve) (t : ℝ) : ℝ×ℝ := (s.U t,s.V t)

theorem outer_energy_curve_derivative {a b A : ℝ} (sol : CriticalCurve) (t : ℝ)
    (hu : HasDerivAt sol.U (criticalScaledU a b A (sol.U t) (sol.V t)) t)
    (hv : HasDerivAt sol.V (criticalScaledV a b A (sol.U t) (sol.V t)) t) :
    HasDerivAt (fun z=>criticalEnergy a b (sol.z z)) (criticalEnergySlope a b A (sol.z t)) t := by
  let p := hpCoef b
  let q := hqCoef a b
  let r := hrCoef a b
  let s := hsCoef a b
  let U := sol.U
  let V := sol.V
  have h2 := (hu.pow 2).add (hv.pow 2)
  have h3 := (((hu.pow 3).const_mul (c1 p q s)).add
      ((hu.mul (hv.pow 2)).const_mul (c3 s))).add
      ((hv.pow 3).const_mul (c4 r))
  have h4 := ((((hu.pow 4).const_mul (c0Q p q r s)).add
      (((hu.pow 3).mul hv).const_mul (c1Q q r s))).add
      (((hu.pow 2).mul (hv.pow 2)).const_mul (c2Q p r s))).add
      ((hu.mul (hv.pow 3)).const_mul (c3Q q r s))
  have hh := (h2.add h3).add h4
  convert hh using 1
  · funext z
    unfold criticalEnergy CriticalCurve.z hopfEnergy H2 H3 H4
    dsimp [p,q,r,s]
    ring
  · unfold criticalEnergySlope CriticalCurve.z H3u H3v H4u H4v
    dsimp [p,q,r,s]
    ring

theorem inner_energy_curve_derivative {a b A : ℝ} (hb : 1<b)
    (sol : CriticalCurve) (t : ℝ)
    (hu : HasDerivAt sol.U (criticalScaledU a b A (sol.U t) (sol.V t)) t)
    (hv : HasDerivAt sol.V (criticalScaledV a b A (sol.U t) (sol.V t)) t) :
    HasDerivAt (fun z=>innerEnergy a b A (sol.z z)) (innerSlope a b A (sol.z t)) t := by
  let H := A*(b-a)*(b-1)
  let D := A*(b-a)-1
  let e := sourceEps H D
  let W := fun z=> -Real.sqrt (b-1)*sol.V z
  let u := sol.U t
  let v := W t
  have hw := hv.const_mul (-Real.sqrt (b-1))
  have hh := (((hu.pow 2).const_mul H).add (hw.pow 2)).sub ((hu.mul hw).const_mul e)
  obtain ⟨h1,h2⟩ := focus_chart a b A u v hb
  have hx : Sx b+u+v=criticalChartX b (sol.U t) (sol.V t) := by unfold u v W criticalChartX; ring
  have hy : Sy b+u=criticalChartY b (sol.U t) := rfl
  rw [hx,hy] at h1 h2
  convert hh using 1
  · funext z
    unfold innerEnergy innerCoordinates CriticalCurve.z sourceForm
    dsimp [H,D,e,W]
    ring
  · unfold innerSlope scaledSource CriticalCurve.z innerCoordinates
    dsimp [H,D,e]
    unfold criticalScaledU criticalScaledV
    have hh2 : g (criticalChartX b (sol.U t) (sol.V t)) (criticalChartY b (sol.U t)) -
        f a b A (criticalChartX b (sol.U t) (sol.V t)) (criticalChartY b (sol.U t)) =
      -(Sy b*((A*(b-a)-1)*v-A*(b-a)*(b-1)*u) + A*(v+(1-a)*u)*(v+(1-b)*u)-u*v) := by rw [← neg_sub,h2]
    rw [hh2,h1]
    dsimp [u,v,W]
    ring

theorem critical_trap_curve_forward_invariant {a b A : ℝ} (hb : 1<b)
    (T : CriticalTrap a b A) (sol : CriticalCurve)
    (hdu : ∀ t, sol.z t∈T.region → HasDerivAt sol.U (criticalScaledU a b A (sol.U t) (sol.V t)) t)
    (hdv : ∀ t, sol.z t∈T.region → HasDerivAt sol.V (criticalScaledV a b A (sol.U t) (sol.V t)) t)
    (t0 t1 : ℝ) (h01 : t0≤t1) (h0 : sol.z t0∈T.region) :
    sol.z t1∈T.region := by
  apply closed_forward_invariant T.region (region_compact T).isClosed sol.z
    sol.cont _ t0 t1 h01 h0
  intro t ht
  have hR : ‖sol.z t‖<T.R := lt_of_le_of_ne ht.1
    (by intro hn; exact (not_lt_of_ge ht.2.1) (T.sphereOutside _ hn))
  have hRn : {z | ‖sol.z z‖<T.R}∈𝓝 t :=
    (continuous_norm.comp sol.cont).continuousAt (Iio_mem_nhds hR)
  obtain ⟨ε0,hε0,hRball⟩ := Metric.mem_nhds_iff.mp hRn
  obtain ⟨ε1,hε1,houter⟩ := derivative_inward_right
    (fun z=>criticalEnergy a b (sol.z z)) t T.c
    (criticalEnergySlope a b A (sol.z t)) (outer_energy_curve_derivative sol t (hdu t ht) (hdv t ht))
    ht.2.1 (fun he=>T.outerInward _ ht.1 he)
  obtain ⟨ε2,hε2,hinner⟩ := derivative_inward_right
    (fun z=> -innerEnergy a b A (sol.z z)) t (-T.d)
    (-innerSlope a b A (sol.z t)) (inner_energy_curve_derivative hb sol t (hdu t ht) (hdv t ht)).neg
    (neg_le_neg ht.2.2)
    (fun he=>neg_lt_zero.mpr (T.innerOutward _ (neg_inj.mp he)))
  let ε := min ε0 (min ε1 ε2)
  refine ⟨ε,lt_min hε0 (lt_min hε1 hε2),?_⟩
  intro z htz hzε
  have hh0 : ε≤ε0 := min_le_left _ _
  have hh1 : ε≤ε1 := (min_le_right _ _).trans (min_le_left _ _)
  have hh2 : ε≤ε2 := (min_le_right _ _).trans (min_le_right _ _)
  have hnball : z∈Metric.ball t ε0 := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr htz)]
    linarith
  have h0 : ‖sol.z z‖<T.R := hRball hnball
  exact ⟨le_of_lt h0,houter z htz (by linarith),neg_le_neg_iff.mp (hinner z htz (by linarith))⟩


#print axioms critical_trap_curve_forward_invariant
end
end SevenHomoclinic
