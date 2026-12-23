import Trap
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

structure CriticalSolution (a b A : ℝ) where
  U : ℝ→ℝ
  V : ℝ→ℝ
  dU : ∀ t, HasDerivAt U (criticalScaledU a b A (U t) (V t)) t
  dV : ∀ t, HasDerivAt V (criticalScaledV a b A (U t) (V t)) t

def CriticalSolution.z {a b A : ℝ} (s : CriticalSolution a b A) (t : ℝ) : ℝ×ℝ := (s.U t,s.V t)

theorem critical_solution_cont {a b A : ℝ} (s : CriticalSolution a b A) :
    Continuous s.z := by
  have hu : Continuous s.U := continuous_iff_continuousAt.mpr (fun t=>(s.dU t).continuousAt)
  have hv : Continuous s.V := continuous_iff_continuousAt.mpr (fun t=>(s.dV t).continuousAt)
  unfold CriticalSolution.z
  fun_prop

theorem outer_energy_actual_derivative {a b A : ℝ} (sol : CriticalSolution a b A) (t : ℝ) :
    HasDerivAt (fun z=>criticalEnergy a b (sol.z z)) (criticalEnergySlope a b A (sol.z t)) t := by
  let p := hpCoef b
  let q := hqCoef a b
  let r := hrCoef a b
  let s := hsCoef a b
  let U := sol.U
  let V := sol.V
  have hu := sol.dU t
  have hv := sol.dV t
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
    unfold criticalEnergy CriticalSolution.z hopfEnergy H2 H3 H4
    dsimp [p,q,r,s]
    ring
  · unfold criticalEnergySlope CriticalSolution.z H3u H3v H4u H4v
    dsimp [p,q,r,s]
    ring

theorem inner_energy_actual_derivative {a b A : ℝ} (hb : 1<b)
    (sol : CriticalSolution a b A) (t : ℝ) :
    HasDerivAt (fun z=>innerEnergy a b A (sol.z z)) (innerSlope a b A (sol.z t)) t := by
  let H := A*(b-a)*(b-1)
  let D := A*(b-a)-1
  let e := sourceEps H D
  let W := fun z=> -Real.sqrt (b-1)*sol.V z
  let u := sol.U t
  let v := W t
  have hu := sol.dU t
  have hw := (sol.dV t).const_mul (-Real.sqrt (b-1))
  have hh := (((hu.pow 2).const_mul H).add (hw.pow 2)).sub ((hu.mul hw).const_mul e)
  obtain ⟨h1,h2⟩ := focus_chart a b A u v hb
  have hx : Sx b+u+v=criticalChartX b (sol.U t) (sol.V t) := by unfold u v W criticalChartX; ring
  have hy : Sy b+u=criticalChartY b (sol.U t) := rfl
  rw [hx,hy] at h1 h2
  convert hh using 1
  · funext z
    unfold innerEnergy innerCoordinates CriticalSolution.z sourceForm
    dsimp [H,D,e,W]
    ring
  · unfold innerSlope scaledSource CriticalSolution.z innerCoordinates
    dsimp [H,D,e]
    unfold criticalScaledU criticalScaledV
    have hh2 : g (criticalChartX b (sol.U t) (sol.V t)) (criticalChartY b (sol.U t)) -
        f a b A (criticalChartX b (sol.U t) (sol.V t)) (criticalChartY b (sol.U t)) =
      -(Sy b*((A*(b-a)-1)*v-A*(b-a)*(b-1)*u) + A*(v+(1-a)*u)*(v+(1-b)*u)-u*v) := by rw [← neg_sub,h2]
    rw [hh2,h1]
    dsimp [u,v,W]
    ring

def CriticalTrap.region {a b A : ℝ} (T : CriticalTrap a b A) : Set (ℝ×ℝ) :=
  { z | ‖z‖≤T.R ∧ criticalEnergy a b z≤T.c ∧ T.d ≤ innerEnergy a b A z }

theorem region_nonempty {a b A : ℝ} (T : CriticalTrap a b A) : T.region.Nonempty := T.nonempty

theorem region_compact {a b A : ℝ} (T : CriticalTrap a b A) : IsCompact T.region := by
  have hc1 : IsClosed {z : ℝ×ℝ | criticalEnergy a b z≤T.c} :=
    isClosed_le (critical_energy_cont a b) continuous_const
  have hc2 : IsClosed {z : ℝ×ℝ | T.d ≤ innerEnergy a b A z} :=
    isClosed_le continuous_const (inner_energy_cont a b A)
  have he : T.region = Metric.closedBall (0:ℝ×ℝ) T.R ∩
      ({z : ℝ×ℝ | criticalEnergy a b z≤T.c} ∩ {z : ℝ×ℝ | T.d ≤ innerEnergy a b A z}) := by
    ext z
    simp only [CriticalTrap.region,mem_setOf_eq,mem_inter_iff,Metric.mem_closedBall,dist_zero_right]
  rw [he]
  exact (isCompact_closedBall (0:ℝ×ℝ) T.R).inter_right (hc1.inter hc2)

theorem derivative_inward_right (F : ℝ→ℝ) (t c d : ℝ)
    (hd : HasDerivAt F d t) (h0 : F t≤c) (hin : F t=c → d<0) :
    ∃ ε>0, ∀ z, t≤z → z<t+ε → F z≤c := by
  rcases lt_or_eq_of_le h0 with h | h
  · have hv : {z | F z<c}∈𝓝 t := hd.continuousAt (Iio_mem_nhds h)
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hv
    refine ⟨ε,hε,?_⟩
    intro z hz hh
    apply le_of_lt
    apply he
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz)]
    linarith
  · have hv : {z | slope F t z < 0}∈𝓝[{t}ᶜ] t :=
      (hasDerivAt_iff_tendsto_slope.mp hd).eventually (Iio_mem_nhds (hin h))
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhdsWithin_iff.mp hv
    refine ⟨ε,hε,?_⟩
    intro z hz hh
    rcases eq_or_lt_of_le hz with heq | hlt
    · simpa [← heq] using h0
    · have hmem : z∈Metric.ball t ε ∩ ({t}:Set ℝ)ᶜ := by
        constructor
        · rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hlt)]
          linarith
        · simpa using ne_of_gt hlt
      have hneg : slope F t z<0 := he hmem
      rw [slope_def_field] at hneg
      have h1 := (div_neg_iff.mp hneg).resolve_left (by intro hh; linarith [hh.2,hlt])
      linarith [h1.1]

theorem closed_forward_invariant {Z : Type*} [TopologicalSpace Z] (K : Set Z) (hK : IsClosed K)
    (z : ℝ→Z) (hz : Continuous z)
    (hlocal : ∀ t, z t∈K → ∃ ε>0, ∀ s, t≤s → s<t+ε → z s∈K)
    (t0 t1 : ℝ) (h01 : t0≤t1) (h0 : z t0∈K) : z t1∈K := by
  let good := {t : ℝ | t0≤t ∧ t≤t1 ∧ ∀ s ∈ Icc t0 t, z s∈K}
  have hne : good.Nonempty := ⟨t0,le_rfl,h01,fun s hs=>by
    rw [le_antisymm hs.2 hs.1]; exact h0⟩
  have hb : BddAbove good := ⟨t1,fun _ hx=>hx.2.1⟩
  let τ := sSup good
  have ht0 : t0≤τ := le_csSup hb (by
    refine ⟨le_rfl,h01,fun s hs=>?_⟩
    rw [le_antisymm hs.2 hs.1]; exact h0)
  have ht1 : τ≤t1 := csSup_le hne (fun _ h=>h.2.1)
  have hsK : z τ∈K := by
    have hs : τ∈closure good := csSup_mem_closure hne hb
    have hsub : good⊆z ⁻¹' K := fun s hs=>hs.2.2 s ⟨hs.1,le_rfl⟩
    exact closure_minimal hsub (hK.preimage hz) hs
  have hbelow : ∀ s∈Icc t0 τ,z s∈K := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hl|he
    · obtain ⟨b,hb,hsb⟩ := exists_lt_of_lt_csSup hne hl
      exact hb.2.2 s ⟨hs.1,le_of_lt hsb⟩
    · rwa [he]
  have he : τ=t1 := by
    apply le_antisymm ht1
    by_contra! h
    obtain ⟨ε,hε,hnear⟩ := hlocal τ hsK
    let B := min t1 (τ+ε/2)
    have hB : τ<B := lt_min h (by linarith)
    have hBg : B∈good := by
      refine ⟨ht0.trans (le_of_lt hB),min_le_left _ _,?_⟩
      intro q hq
      by_cases h : q≤τ
      · exact hbelow q ⟨hq.1,h⟩
      · apply hnear q (le_of_not_ge h)
        have hb' := min_le_right t1 (τ+ε/2)
        dsimp [B] at hq
        linarith [hq.2]
    exact (not_lt_of_ge (le_csSup hb hBg)) hB
  rwa [←he]

theorem critical_trap_forward_invariant {a b A : ℝ} (hb : 1<b)
    (T : CriticalTrap a b A) (sol : CriticalSolution a b A)
    (t0 t1 : ℝ) (h01 : t0≤t1) (h0 : sol.z t0∈T.region) :
    sol.z t1∈T.region := by
  apply closed_forward_invariant T.region (region_compact T).isClosed sol.z
    (critical_solution_cont sol) _ t0 t1 h01 h0
  intro t ht
  have hR : ‖sol.z t‖<T.R := lt_of_le_of_ne ht.1
    (by intro hn; exact (not_lt_of_ge ht.2.1) (T.sphereOutside _ hn))
  have hRn : {z | ‖sol.z z‖<T.R}∈𝓝 t :=
    (continuous_norm.comp (critical_solution_cont sol)).continuousAt (Iio_mem_nhds hR)
  obtain ⟨ε0,hε0,hRball⟩ := Metric.mem_nhds_iff.mp hRn
  obtain ⟨ε1,hε1,houter⟩ := derivative_inward_right
    (fun z=>criticalEnergy a b (sol.z z)) t T.c
    (criticalEnergySlope a b A (sol.z t)) (outer_energy_actual_derivative sol t)
    ht.2.1 (fun he=>T.outerInward _ ht.1 he)
  obtain ⟨ε2,hε2,hinner⟩ := derivative_inward_right
    (fun z=> -innerEnergy a b A (sol.z z)) t (-T.d)
    (-innerSlope a b A (sol.z t)) (inner_energy_actual_derivative hb sol t).neg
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

#print axioms outer_energy_actual_derivative
#print axioms inner_energy_actual_derivative
#print axioms region_compact
#print axioms critical_trap_forward_invariant
end
end SevenHomoclinic

