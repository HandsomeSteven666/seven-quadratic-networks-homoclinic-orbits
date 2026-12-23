import Recurrence
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem chart_cycle_to_normalized (a b A : ℝ) (hb : 1<b) (T : CriticalTrap a b A)
    (u : ℝ→(ℝ×ℝ)) (P : ℝ) (hP : 0<P) (hperiod : Function.Periodic u P)
    (hu : ∀ t,u t∈T.region ∧ HasDerivAt u (criticalVectorField a b A (u t)) t) :
    cycleExists a b A := by
  classical
  let k := Real.sqrt (b-1)
  have hk : 0<k := Real.sqrt_pos.mpr (sub_pos.mpr hb)
  let X := fun t => criticalChartX b (u (t/k)).1 (u (t/k)).2
  let Y := fun t => criticalChartY b (u (t/k)).1
  have hper (t : ℝ) : u ((t+P*k)/k)=u (t/k) := by
    rw [show (t+P*k)/k=t/k+P by field_simp [ne_of_gt hk]]
    exact hperiod _
  have hdx (t : ℝ) : HasDerivAt X (f a b A (X t) (Y t)) t := by
    have hdt : HasDerivAt (fun t : ℝ=>t/k) (1/k) t := (hasDerivAt_id t).div_const k
    have hU := (hu (t/k)).2.fst
    have hV := (hu (t/k)).2.snd
    change HasDerivAt (fun t=>(u t).1) (criticalScaledU a b A (u (t/k)).1 (u (t/k)).2) (t/k) at hU
    change HasDerivAt (fun t=>(u t).2) (criticalScaledV a b A (u (t/k)).1 (u (t/k)).2) (t/k) at hV
    have h1 := hU.comp t hdt
    have h2 := hV.comp t hdt
    have hh := (h1.const_add (Sx b)).sub (h2.const_mul k)
    convert hh using 1
    unfold X Y
    unfold criticalScaledU criticalScaledV
    change _ = k * g _ _ * (1/k) - k * ((g _ _ - f a b A _ _) * (1/k))
    field_simp [ne_of_gt hk]
    <;> ring
  have hdy (t : ℝ) : HasDerivAt Y (g (X t) (Y t)) t := by
    have hdt : HasDerivAt (fun t : ℝ=>t/k) (1/k) t := (hasDerivAt_id t).div_const k
    have hU := (hu (t/k)).2.fst
    change HasDerivAt (fun t=>(u t).1) (criticalScaledU a b A (u (t/k)).1 (u (t/k)).2) (t/k) at hU
    have hh := (hU.comp t hdt).const_add (Sy b)
    convert hh using 1
    unfold X Y criticalScaledU
    change _ = k * g _ _ * (1/k)
    field_simp [ne_of_gt hk]
  let p : PositivePeriodic a b A := ⟨X,Y,P*k,mul_pos hP hk,
    fun t=>by unfold X; rw [hper],fun t=>by unfold Y; rw [hper],
    fun t=>(T.physPositive _ (hu (t/k)).1.1).1,
    fun t=>(T.physPositive _ (hu (t/k)).1.1).2,hdx,hdy⟩
  refine ⟨p,?_⟩
  by_contra! h
  unfold NonconstantPeriodic at h
  push_neg at h
  have hx : X=fun _=>X 0 := funext (fun t=> (h t).1)
  have hy : Y=fun _=>Y 0 := funext (fun t=> (h t).2)
  have h1 := hdx 0
  have h2 := hdy 0
  rw [hx] at h1
  rw [hy] at h2
  have hf : f a b A (X 0) (Y 0)=0 := h1.unique (hasDerivAt_const 0 (X 0))
  have hg : g (X 0) (Y 0)=0 := h2.unique (hasDerivAt_const 0 (Y 0))
  have he := T.noEquilibrium (u 0) (hu 0).1.1 (hu 0).1.2.2
  unfold X Y at hf hg
  simp only [zero_div] at hf hg
  exact he.elim (fun h=>h hf) (fun h=>h hg)

#print axioms chart_cycle_to_normalized
end
end SevenHomoclinic
